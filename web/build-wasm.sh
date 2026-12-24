#!/bin/sh
# Builds web/dist/ (site + evmopt.wasm) from the C that `lake build` left in .lake. Usage: [JOBS=n] web/build-wasm.sh
set -eu
cd "$(dirname "$0")/.."
B=$PWD/web/.build
OUT=$PWD/web/dist
LEAN_VERSION=$(sed 's/.*://' lean-toolchain)
EMSDK_VERSION=7.0.4
LIBUV_VERSION=v1.48.0
J=${JOBS:-$(nproc)}
# Lean modules defining specialisations that our C reuses; linked, but never initialised
EXTRA="Lean.Util.Profiler Lean.Server.Test.Runner Lean.Parser.Types Lean.Linter.List
  Lean.Elab.BuiltinCommand Lean.Data.Lsp.Communication Lean.PrettyPrinter.Delaborator.TopDownAnalyze
  Lean.Server.Watchdog Lean.Widget.Diff Lean.Elab.Import Std.Http.Protocol.H1.Parser"

mkdir -p "$B" "$OUT"
if [ ! -d "$B/lean4" ]; then
  git -c advice.detachedHead=false clone -q --depth 1 --filter=blob:none --sparse --branch "$LEAN_VERSION" https://github.com/leanprover/lean4 "$B/lean4"
  git -C "$B/lean4" sparse-checkout set src/runtime src/include src/util
fi
[ -d "$B/libuv" ] || git -c advice.detachedHead=false clone -q --depth 1 --branch "$LIBUV_VERSION" https://github.com/libuv/libuv "$B/libuv"
if ! command -v emcc >/dev/null; then
  [ -d "$B/emsdk" ] || git clone -q --depth 1 https://github.com/emscripten-core/emsdk "$B/emsdk"
  "$B/emsdk/emsdk" install "$EMSDK_VERSION" >/dev/null
  "$B/emsdk/emsdk" activate "$EMSDK_VERSION" >/dev/null
  # emsdk_env.sh finds its directory only in bash/zsh/ksh; elsewhere (dash) it uses the cwd
  here=$PWD; cd "$B/emsdk" && . ./emsdk_env.sh >/dev/null 2>&1; cd "$here"
  command -v em++ >/dev/null || { echo "build-wasm.sh: emsdk activation failed" >&2; exit 1; }
fi
PREFIX=$(lean --print-prefix)

# Lean's generated C assumes a 64-bit target, hence wasm64; it must not see LEAN_EMSCRIPTEN,
# which makes lean.h assume 32-bit pointers. The runtime needs it. Objects under $B/rt and
# $B/core are cached: delete them after changing the flags.
INC="-I$B/rt/include -I$B/lean4/src/include"
CFLAGS="-O2 -sMEMORY64=1 -ffp-contract=off -fdata-sections -ffunction-sections -fvisibility=hidden $INC"

RT=$B/rt/$LEAN_VERSION
if [ ! -f "$RT/libleanrt.a" ]; then
  mkdir -p "$B/rt/include/lean" "$RT"
  printf '#pragma once\n#include <lean/version.h>\n#define LEAN_IS_STAGE0 0\n' > "$B/rt/include/lean/config.h"
  sed 's/x86_64-unknown-linux-gnu/wasm64-unknown-emscripten/' "$PREFIX/include/lean/version.h" > "$B/rt/include/lean/version.h"
  printf '#define LEAN_GITHASH "%s"\n' "$(lean --githash)" > "$B/rt/include/githash.h"
  # stubs of the single-threaded Emscripten build that no longer match their headers
  sed -i 's/lean_obj_res lean_uv_os_get_group() {/lean_obj_res lean_uv_os_get_group(uint64_t gid) {/' \
    "$B/lean4/src/runtime/uv/system.cpp"
  sed -i -e 's/LEAN_EXPORT lean_obj_res lean_uv_event_loop_alive() {/LEAN_EXPORT uint8_t lean_uv_event_loop_alive() {/' \
    -e 's/return io_result_mk_error("lean_uv_event_loop_alive is not supported");/return 0;/' \
    "$B/lean4/src/runtime/uv/event_loop.cpp"
  sed -n '/set(/,/)/p' "$B/lean4/src/runtime/CMakeLists.txt" | grep -o '[a-z0-9_/]*\.cpp' |
    (cd "$B/lean4/src/runtime" && xargs -P "$J" -I{} sh -c \
      "em++ -c -std=c++20 -O2 -sMEMORY64=1 -fwasm-exceptions -ffp-contract=off -include mutex \
        -DNDEBUG -DLEAN_EMSCRIPTEN $INC -I$B/lean4/src -I$B/libuv/include {} -o $RT/\$(echo {} | tr / _).o")
  emar rcs "$RT/libleanrt.a" "$RT"/*.o
fi

python3 web/modules.py "$B/mods" EvmOpt.Web
CORE=$B/core/$LEAN_VERSION
mkdir -p "$CORE" "$B/obj"
{ cat "$B/mods/core.txt"; printf '%s\n' $EXTRA; } | while read -r m; do
  [ -f "$CORE/$m.o" ] || echo "$m"
done | xargs -P "$J" -I{} sh -c "f=\$(echo {} | tr . /).lean
  (cd $PREFIX/src/lean && $PREFIX/bin/lean -R . -c $CORE/{}.c \$f >/dev/null) && emcc -c $CFLAGS $CORE/{}.c -o $CORE/{}.o"

rm -f "$B/obj"/*.o
cp "$B/mods/stubs.c" "$B/obj/stubs.c"
{ cat "$B/mods/project.txt"; echo "$B/obj/stubs.c"; echo "$PWD/web/shim.c"; } |
  xargs -P "$J" -I{} sh -c "emcc -c $CFLAGS {} -o $B/obj/\$(echo {} | md5sum | cut -c1-8)_\$(basename {} .c).o"

OBJS=$( (sed "s|.*|$CORE/&.o|" "$B/mods/core.txt"; for m in $EXTRA; do echo "$CORE/$m.o"; done) | tr '\n' ' ')
# libuv is cut off: its functions are only reached by file and network IO, which we never do
em++ -O2 -sMEMORY64=1 -fwasm-exceptions -Wl,--gc-sections -sERROR_ON_UNDEFINED_SYMBOLS=0 \
  -sMODULARIZE=1 -sEXPORT_ES6=1 -sENVIRONMENT=web,worker,node \
  -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=128MB -sSTACK_SIZE=64MB -sMAXIMUM_MEMORY=4GB \
  -sEXPORTED_FUNCTIONS=_web_init,_web_blocks,_web_optimize_block,_web_rebuild,_web_retsize,_free \
  -sEXPORTED_RUNTIME_METHODS=stringToNewUTF8,UTF8ToString \
  $OBJS "$B/obj"/*.o "$RT/libleanrt.a" -o "$OUT/evmopt.js" 2> "$B/link.log" || { cat "$B/link.log"; exit 1; }
if grep 'undefined symbol' "$B/link.log" | grep -v 'undefined symbol: uv_'; then
  echo "build-wasm.sh: undefined symbols above; add the defining modules to EXTRA" >&2
  exit 1
fi
for f in index.html app.js worker.js; do [ ! -f "web/$f" ] || cp "web/$f" "$OUT/"; done
ls -l "$OUT"

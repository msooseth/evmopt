#!/bin/bash
# Optimise the Fe SPHINCS-160 verifiers with evmopt. usage: optimize-fe-sphincs.sh <pq-contracts> <outdir>
set -euo pipefail

if [ $# -ne 2 ]; then
  echo "usage: $0 <pq-contracts> <outdir>" >&2
  exit 2
fi

contracts=$(realpath "$1")/verifiers
mkdir -p "$2/calldata"
out=$(realpath "$2")
cores=$(lscpu -p=core | grep -v '^#' | sort -u | wc -l)

# ABI encoding of verify(bytes,bytes,bytes), arguments in hex
verify_calldata() {
  local arg size padded offset=$((3 * 32)) head="" tail=""
  for arg in "$@"; do
    size=$((${#arg} / 2))
    padded=$(((size + 31) / 32 * 32))
    head+=$(printf '%064x' "$offset")
    tail+=$(printf '%064x' "$size")$arg$(printf '%*s' $((2 * (padded - size))) "" | tr ' ' 0)
    offset=$((offset + 32 + padded))
  done
  echo "de8f50a1$head$tail"
}

cd "$(dirname "$0")/.."
evmopt=.lake/build/bin/evmopt

echo "Building evmopt"
LEAN_NUM_THREADS=$cores lake build evmopt

echo "Writing the reference signatures as calldata"
rm -f "$out"/calldata/*.hex
count=0
while read -r key && read -r message && read -r signature; do
  verify_calldata "$key" "$message" "$signature" > "$out/calldata/$(printf %02d $count).hex"
  count=$((count + 1))
done < <(grep -oP 'decode_hex\("\K[0-9a-f]*(?="\))' "$contracts/fe/src/sphincs_160_vectors.fe")
echo "$count calldata files"

for build in os o2 o2-max; do
  original=$contracts/fe-sphincs-160/build/lean_sphincs_160.sonatina-$build.runtime.hex
  optimized=$out/lean_sphincs_160.sonatina-$build.evmopt.runtime.hex

  echo
  echo "== $build"
  rm -f "$optimized"
  "$evmopt" -j "$cores" retsize "$original" "$optimized" "$out"/calldata/*.hex
  "$evmopt" verify-retsize "$original" "$optimized"
  echo "wrote $optimized"
done

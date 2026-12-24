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

cd "$(dirname "$0")/.."
evmopt=.lake/build/bin/evmopt

echo "Building evmopt"
LEAN_NUM_THREADS=$cores lake build evmopt

echo "Writing the reference signatures as calldata"
python3 scripts/sphincs_calldata.py "$contracts/fe/src/sphincs_160_vectors.fe" "$out/calldata"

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

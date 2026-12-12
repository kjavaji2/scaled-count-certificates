#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d ./audit.XXXXXXXX)
trap 'rm -r -- "$d"' EXIT
cp SignedDescent.lean ScaledDescent.lean WriterBound.lean Restriction.lean "$d/"
export LC_ALL=C
unset PYTHONOPTIMIZE
(
  cd "$d"
  export LEAN_PATH="$PWD"
  echo 'efe66a44eab60ec2cbab99de0612da129c47fb16e1f13821d4a261beb6b427c2  SignedDescent.lean' | shasum -a 256 -c -
  echo 'd501ae3f2bd13fc2ee5b8a3e349f51c44e46aab4a9871e0fc707c61801d15c33  ScaledDescent.lean' | shasum -a 256 -c -
  lean --version | grep 'version 4.35.0'
  for m in SignedDescent ScaledDescent WriterBound Restriction; do
    lean -o "$m.olean" "$m.lean" 2>&1 | tee -a report
  done
  if grep -Eq 'sorryAx|warning:|error:' report; then exit 1; fi
  leanexport Restriction -- WriterBound.step WriterBound.useOnce WriterBound.writer WriterBound.scale WriterBound.polynomialWidth Restriction.normalize Restriction.back Restriction.atLeaf Restriction.right Restriction.left Restriction.successor Restriction.valid Restriction.restrict ScaledDescent.refute ScaledDescent.recover ScaledDescent.pin > rebuilt.ndjson
  con-ron --verified --jobs=2 rebuilt.ndjson
  shasum -a 256 rebuilt.ndjson
  python3 -B ../probe.py > actual.json
  cmp actual.json ../results.json
  echo 'Four-wire checks match results.json'
  python3 -B ../traces.py traces
  python3 -B ../packet_trace.py traces
  lean --run ../CheckTrace.lean traces/*.cnf
  python3 -B - <<'PY'
from pathlib import Path
from hashlib import sha256
xs=sorted(Path('traces').glob('*.lrat'))
assert len(xs)==13
print(sum(len(x.read_bytes().splitlines()) for x in xs),'additions')
print('Sorted trace bytes SHA256',sha256(b''.join(f.read_bytes() for f in sorted(Path('traces').iterdir()))).hexdigest())
PY
)

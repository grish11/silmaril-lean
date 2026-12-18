#!/usr/bin/env bash
# Run at the Silmaril root. All dependencies must already be installed.
set -euo pipefail
t=tests/ssa/cumulative
targets=$(python3 -B "$t/split_edition.py" --targets)
make check CHECK_TARGETS="$targets +Silmaril.SSA.Krishnaswami7f394f5c.Thms +Silmaril.SSA.RunSoundness.Thms +Silmaril.SSA.StageBatch.Thms +Silmaril.SSA.StageDemand.Heap.Thms +Silmaril.SSA.StageForward.Thms +Silmaril.SSA.StageLink.Thms"
node tests/ssa/krishnaswami/check_docs.cjs
python3 -B tests/ssa/krishnaswami/check_current.py --indices
python3 -u -B "$t/rank_edition.py"
for edition in 76b54c82 7f394f5c Current; do
  lake env leanchecker --fresh "Silmaril.SSA.Krishnaswami${edition}.Thms"
done
lake env leanchecker --fresh Silmaril.SSA.RunSoundness.Thms
if (( $# )); then
  python3 -u -B "$t/rank_edition.py" "$@"
fi

# Shared by the optional Sail proof replays. The generator still writes its
# original output; build only staged module-system copies in the temp tree.
sail_module_stage=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../native-x86" && pwd)/stage-modules.py

stage_sail_support() {
    python3 -B "$sail_module_stage" "$1" "$2" --library Sail
}

build_sail_lift() (
    python3 -B "$sail_module_stage" "$1" "$2" --library Lift
    cd "$2"
    lake update --keep-toolchain
    lake build --wfail +Lift.Model
)

stage_sail_proofs() {
    python3 -B "$sail_module_stage" "$1" "$2"
}

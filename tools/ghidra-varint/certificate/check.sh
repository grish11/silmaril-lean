#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."

target=Silmaril.Machine.X86.SqliteVarint.Certificate.Thms
lake build --wfail "+$target"
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Lean
import Silmaril.Machine.X86.SqliteVarint.Certificate.Thms

open Lean Silmaril.X86.SqliteVarint Certificate in
#eval show MetaM Unit from do
  let names := (← getEnv).header.moduleNames
  let mut localCount := 0
  for mod in names do
    let m := mod.toString.toLower
    if m.contains "oracle" || m.contains "sail" || m.contains "acl2" then
      throwError "unexpected reference dependency {mod}"
    if m.startsWith "silmaril." then localCount := localCount + 1
  IO.println s!"Checked {localCount} project modules in {names.size} audit imports."
  for n in [``length_bytes, ``codec_bytes, ``stack_linked, ``common_inhabited, ``representable,
      ``Length.check, ``CodecIR.check, ``length_planned, ``codec_planned,
      ``length_pinned, ``codec_pinned, ``length_variant, ``codec_variant,
      ``length_execution, ``codec_execution, ``length_sound, ``put_sound, ``get_sound,
      ``equivalent, ``threaded_iff, ``progress, ``order_iff, ``converted] do
    let axs ← collectAxioms n
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} uses {ax}"
    IO.println s!"{n} uses {axs.toList}"
LEAN
lake env leanchecker --fresh "$target"
lake env lean -DwarningAsError=true --run tools/ghidra-varint/certificate/Check.lean

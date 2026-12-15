module

import Silmaril.Logic.PwTInstitution.Sparc.Thms
import Silmaril.Semantics.SparcTso.Quotation.Defs

/-! # From a quoted While command to a PwT institution sentence -/

namespace Silmaril.Proofs.Logic.PwTInstitution.Sparc.Examples

open Silmaril.Semantics Silmaril.Logic.PwTInstitution Silmaril.Logic.PwTInstitution.Sparc
open scoped Silmaril.Semantics.While

private def x : PwT.Loc := ⟨1, by decide⟩
private def y : PwT.Loc := ⟨2, by decide⟩
private def r : PwT.Reg := ⟨3, by decide⟩

private def quoted : Program := while%[loc(x) := 7; loc(y) := loc(x)]

private def labels (b : UInt8) : PwT.Copy := ⟨PwT.initThread, r, x, y, b.toNat, b.toNat⟩

private def decoded : Option (Deep.Sentence concrete) :=
  (decode (fun _ => r) quoted).map (query PwT.initThread)

private theorem parsed (b : UInt8) :
    decoded = some (query PwT.initThread (initialized (labels b) 7)) := rfl

private theorem quoted_agrees (b : UInt8) (σ : PwT.Loc → Option Int) :
    tsoAllows quoted σ (copies x y (integer b) (integer b)) ↔
      ∃ φ, decoded = some φ ∧
        (Deep.commandInstitution.I.obj concrete).Sat (copyModels (labels b) false) φ := by
  rw [parsed b]
  have test := initialized_agrees (labels b) 7 (show x ≠ y by decide) σ
  refine ⟨fun h => ⟨_, rfl, test.mp h⟩, ?_⟩
  rintro ⟨φ, eq, sat⟩
  obtain rfl := Option.some.inj eq
  exact test.mpr sat

-- Initialization at 7 does not force the value 7 in the PwT query with a dependency.
private theorem extra_result (σ : PwT.Loc → Option Int) :
    (∃ φ, decoded = some φ ∧
      (Deep.commandInstitution.I.obj concrete).Sat (copyModels (labels 9) true) φ) ∧
      ¬ tsoAllows quoted σ (copies x y 9 9) := by
  obtain ⟨sat, excluded⟩ :=
    (initialized_gap (labels 9) 7 true (by decide) σ).mpr ⟨rfl, rfl, by decide⟩
  exact ⟨⟨_, parsed 9, sat⟩, excluded⟩

private theorem quoted_exec (u v : Int) :
    (memory (labels 7) u v, memory (labels 7) 7 7) ∈ quoted.exec :=
  initialized_exec (labels 7) 7 (by decide) u v

-- Do not silently wrap integer literals or discard expression reads.
private theorem reject_negative : decode (fun _ => r) while%[loc(x) := -1] = none := rfl
private theorem reject_large : decode (fun _ => r) while%[loc(x) := 256] = none := rfl
private theorem reject_sum : decode (fun _ => r) while%[loc(y) := loc(x) + 1] = none := rfl
private theorem accept_max : decode (fun _ => r) while%[loc(x) := 255] = some (.put ⟨x⟩ 255) := rfl

-- Even at a single snapshot, integer addition and byte addition can disagree.
open scoped Silmaril.Semantics.SparcTso in
private theorem overflow (w : PwT.World) (h : w.reg r = 255) :
    let e : SparcTso.VExp PwT.Loc Int := sparcv%[x + 1]
    (e.evalPo (e.snapshot fun _ => 255)).2 ≠
      Int.ofNat (((PwT.Frontend.Term.var r).byteAdd 1 (.byte 0)).eval w) := by
  exact fun eq => (by decide : ¬ (255 : UInt8).toNat + (1 : UInt8).toNat < 256)
    ((snapshot_add_iff x r (fun _ => 255) w 255 1 (.byte 0) rfl h).mp eq)

end Silmaril.Proofs.Logic.PwTInstitution.Sparc.Examples

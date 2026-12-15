module

import Silmaril.Logic.WhileInstitution.PwT.Bytes.Thms

namespace Silmaril.Proofs.Logic.WhileInstitution.PwT.Comparisons

open Silmaril.Logic.WhileInstitution.PwT
open Silmaril.Logic.PwTInstitution
open Silmaril.Logic.Institution.Observational (Sentence)
open Silmaril.Semantics.PwT (Reg Loc Copy initThread)

private def x : Loc := ⟨1, by decide⟩
private def y : Loc := ⟨2, by decide⟩
private def r : Reg := ⟨3, by decide⟩

private def loop := ofProgram initThread (.whileDo (.byte 0) .skip) false

example : checkComparison (.eq loop loop) = none := rfl

-- Requiring completeness can only remove admitted results.
example {S : Signature} (M : Model S) (φ : Deep.Sentence S) :
    Sentence.Holds (observations M)
      (.le (embed { φ with complete := true }) (embed { φ with complete := false })) := by
  apply (holds_embed_iff M (.le { φ with complete := true } { φ with complete := false })).2
  exact fun _ h => ⟨h.1, h.2.1, Bool.false_ne_true.elim⟩

private def program : ByteProgram :=
  .seq (.atom (.assign x (.val 7))) (.atom (.assign y (.var x)))

private def labels (v : UInt8) : Copy := ⟨initThread, r, x, y, v.toNat, v.toNat⟩

-- The nested sequence contains an actual load and store, even though the
-- shared source represents a copy as one assignment.
example : (decodeBytes (fun _ => r) program).map (fun s => encode s.command) =
    some (.seq (.atom (.store ⟨x⟩ .relaxed (.byte 7)))
      (.seq (.atom (.load r ⟨x⟩ .relaxed)) (.atom (.store ⟨y⟩ .relaxed (.var r))))) := rfl

example (σ : Loc → Option Int) :
    byteAdmits (Sparc.copyModels (labels 9) true) initThread (fun _ => r) program ∧
      ¬ Sparc.tsoAllows (Sparc.program (Sparc.initialized (labels 9) 7)) σ
        (Sparc.copies x y 9 9) :=
  (byte_initialized_gap (fun _ => r) (labels 9) 7 true (by decide) rfl σ).2
    ⟨rfl, rfl, by decide⟩

example (M : Model concrete) :
    ¬ byteAdmits M initThread (fun _ => r) (.atom (.assign x (.bin (· + ·) (.var y) (.val 1)))) :=
  byteAdmits_reject M initThread _ rfl

end Silmaril.Proofs.Logic.WhileInstitution.PwT.Comparisons

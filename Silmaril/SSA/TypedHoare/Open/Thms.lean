module

public import Silmaril.SSA.TypedHoare.Open.Defs

/-! # Exact open CSL preconditions and their scheduled consequences -/

public section

namespace Silmaril.SSA.TypedHoare

open _root_.SSA SSA.Nom SSA.Ref
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : Ref.Model A S W} {Γ : Ctx S} {l : S.LTy}

theorem interior_le (U : I.env Γ → Set W) : (interior I U).sat ≤ U := by
  intro γ w h
  simpa only [one_smul] using h 1

/-- No raw state satisfying a nominal assertion is lost by passing
from validity at all its states to entailment of the interior. -/
theorem entails_interior (P : Assn I Γ) (U : I.env Γ → Set W) :
    P.Entails (interior I U) ↔ P.sat ≤ U :=
  ⟨fun h γ _ hw => interior_le U γ (h γ hw),
    fun h γ w hw π => h _ (P.smul_mem π γ w hw)⟩

namespace Open

variable {T : ThrModel I} {r : Concurrent.Region T Γ l} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

theorem partial_iff : CValidReg L r P ↔ P.Entails (wlp r L) :=
  by rw [wlp, entails_interior]; rfl

theorem total_iff : CValidRegT L r P ↔ P.Entails (wp r L) :=
  by rw [wp, entails_interior]; rfl

theorem wp_entails_wlp : (wp r L).Entails (wlp r L) :=
  partial_iff.mp (total_iff.mpr (fun _ _ h => h)).forget

variable [Nonempty T.Fml] (F : Frontend (Concurrent.Region T))
  (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
  {i : F.program.Input} {o : F.program.Output}
  (t : F.program.Code i o) (K : LTyR T.parts (F.context i) (F.exits o))

include he hw

/-- Initialization projects an open WLP to a sufficient condition for
the closed scheduler. Reflection is not assumed. -/
theorem close_wlp :
    Concurrent.entry (wlp (F.lower t) K) ≤
      Logic.Hoare.Typed.wlp (Concurrent.logic F) t (Concurrent.exit K) :=
  Logic.Hoare.Typed.partial_iff_le_wlp.mp
    (Concurrent.of_valid F he hw (partial_iff.mpr fun _ _ h => h) le_rfl)

theorem close_wp (hd : Concurrent.Discharged K) :
    Concurrent.entry (wp (F.lower t) K) ≤
      Logic.Hoare.Typed.wp (Concurrent.logic F) t (Concurrent.exit K) :=
  Logic.Hoare.Typed.total_iff_le_wp.mp
    (Concurrent.of_valid_total F he hw (total_iff.mpr fun _ _ h => h) le_rfl hd)

end Open
end Silmaril.SSA.TypedHoare

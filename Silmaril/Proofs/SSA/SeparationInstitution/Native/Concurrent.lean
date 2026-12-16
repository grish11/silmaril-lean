module

public import Silmaril.SSA.SeparationInstitution.Concurrent.Correspondence

public section

namespace Silmaril.Proofs.SSA.SeparationInstitution.Native

open _root_.SSA _root_.SSA.Ref
open Silmaril.SSA.SeparationInstitution Silmaril.SSA.SeparationInstitution.Concurrent
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {E : CEffAlg T}

theorem valid_iff (Es : EffSem I) (j : CJudg T E) : Concurrent.Valid Es j ↔ j.Valid Es := by
  cases j with
  | reg m =>
    cases m
    · exact and_congr region_part region_effects
    · exact and_congr region_tot region_effects
  | lab m =>
    cases m
    · exact and_congr label_part label_effects
    · exact and_congr label_tot label_effects
  | eqReg => exact (and_congr region_part region_part).trans (iff_of_eq (and_true _).symm)
  | eqLab => exact (and_congr label_part label_part).trans (iff_of_eq (and_true _).symm)

theorem frame_formula_iff (m : Mode) (L : LTyR T.parts Γ l) (r : CTm T Γ l .reg)
    (P F : CAssn T Γ) :
    Native.Valid (regions (.safety m)) (Native.framed P.sat r L.at F.sat) ↔
      Region m (L.star F) r (P.star F) := by
  rw [Native.framed_iff, Region, Native.contract_iff]
  have e : (L.star F).at = fun γ x => SepAlg.star (L.at γ x) (F.sat γ) :=
    funext fun γ => funext fun x => L.at_star F γ x
  rw [e]
  rfl

end Silmaril.Proofs.SSA.SeparationInstitution.Native

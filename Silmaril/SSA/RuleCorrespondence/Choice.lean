module

public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms
import Silmaril.Proofs.SSA.RuleCorrespondence.Choice

/-!
# Refinement by binary choice in the base calculus

New proof for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions.md`
§4.11, building on his `Ref.AgreeReg.det`. See `NOTICES/KrishnaswamiSSA`.
This result concerns fixed-frame observations and semantic equality.
-/

public section

namespace SSA.RuleCorrespondence

open Ref Nom SepAlg
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)

include hE hW

/-- The ghost choice takes a union for each observation separately, even
before applying the convention giving faults priority. -/
theorem choice_runs (r s : RTm I Γ l .reg) (γ : I.env Γ) (w : W) :
    let t := (RTm.choice r s).den γ
    (I.M.Faults t w ↔ I.M.Faults (r.den γ) w ∨ I.M.Faults (s.den γ) w) ∧
    (∀ o, I.M.ExitsTo t w o ↔ I.M.ExitsTo (r.den γ) w o ∨ I.M.ExitsTo (s.den γ) w o) ∧
    (I.M.Diverges t w ↔ I.M.Diverges (r.den γ) w ∨ I.M.Diverges (s.den γ) w) :=
  Proofs.choice_runs hE hW r s γ w

/-- The implementation is on the left. The test detects exactly safety
and inclusion of outcomes, including divergence, on every framed input. -/
theorem choice_iff {r s : RTm I Γ l .reg} {L : LTyR I Γ l} {P : Assn I Γ} :
    EqReg L (RTm.choice r s) s P ↔ TypReg L r P ∧ TypReg L s P ∧
      ∀ γ h, h ∈ P.sat γ → ∀ g w, Join h g w →
        (∀ o, I.M.ExitsTo (r.den γ) w o → I.M.ExitsTo (s.den γ) w o) ∧
        (I.M.Diverges (r.den γ) w → I.M.Diverges (s.den γ) w) :=
  Proofs.choice_iff hE hW

end SSA.RuleCorrespondence

module

public import Silmaril.SSA.RuleCorrespondence.Defs
import Silmaril.Proofs.SSA.RuleCorrespondence.Continuation

/-!
# The continuation test for base validity

New proofs of Neel Krishnaswami's *ssa-v2*, theory §6.6(d).
See `NOTICES/KrishnaswamiSSA`. The ordinary triple remains a premise
of the converse. The test can inspect an exit grade but cannot check
an arbitrary postcondition on the owned part.
-/

public section

namespace SSA.RuleCorrespondence

open Ref Nom
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {D s sQ sd : Finset 𝔸} {e : X → Fx} {p : Pred} {P : Set W} {Q : Set (X × W)} {c : I.T X}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)

include hE hI hW

/-- No condition on the continuation at exits lacking the predicate.
For nonblocking its known names include the support of the exit. -/
theorem continuation {κ : X → I.T Y} (hc : Supports (↑s : Set 𝔸) c)
    (hQ : Supports (↑sQ : Set 𝔸) Q) (he : ∀ (π : FinPerm 𝔸) x, e (π • x) = e x)
    (h : I.M.Psi p D c P ∧ I.M.Triple c P (Fx.restr Q e p))
    (hk : FunSupports (↑sd : Set 𝔸) κ)
    (hk' : ∀ x, (e x).has p → I.M.Psi p (D ∪ supp x) (κ x) {w | (x, w) ∈ Q}) :
    I.M.Psi p D (Tree.bind c κ) P :=
  Proofs.continuation hE hI hW hc hQ he h hk hk'

/-- Given the ordinary triple, one equivariant continuation detects exactly
the extra clause of `HoldsL` for the specified predicate. -/
theorem clause_iff_probe (hc : Supports (↑s : Set 𝔸) c)
    (hQ : Supports (↑sQ : Set 𝔸) Q) (he : ∀ (π : FinPerm 𝔸) x, e (π • x) = e x)
    (ht : I.M.Triple c P Q) :
    (I.M.Psi p D c P ∧ I.M.Triple c P (Fx.restr Q e p)) ↔
      I.M.Psi p D (Tree.bind c (probe I e p)) P :=
  Proofs.clause_iff_probe hE hI hW hc hQ he ht

/-- Only the ordinary triple changes with the mode. -/
theorem holdsL_iff_probes {m : Mode} {φ : Fx} (hc : Supports (↑s : Set 𝔸) c)
    (hQ : Supports (↑sQ : Set 𝔸) Q) (he : ∀ (π : FinPerm 𝔸) x, e (π • x) = e x) :
    I.M.HoldsL m φ D c P Q e ↔
      I.M.TripleM m c P Q ∧ ∀ p, φ.has p → I.M.Psi p D (Tree.bind c (probe I e p)) P :=
  Proofs.holdsL_iff_probes hE hI hW hc hQ he

variable {Γ : Ctx S} {l k : S.LTy} {m : Mode} {L : LTyR I Γ l}

/-- Theory §6.6(d), for the actual denotation at each environment. -/
theorem validReg_iff_probes {r : RTm I Γ l .reg} {A : Assn I Γ} {φ : Fx} :
    ValidReg m L r A φ ↔ ∀ γ,
      I.M.TripleM m (r.den γ) (A.sat γ) (L.post γ) ∧
        ∀ p, φ.has p → I.M.Psi p (supp γ) (Tree.bind (r.den γ) (probe I L.fx p)) (A.sat γ) :=
  Proofs.validReg_iff_probes hE hI hW

/-- The same test for every entry of a label term, including a recursive record. -/
theorem validLab_iff_probes {t : RTm I Γ l (.lab k)} {K : LTyR I Γ k} :
    ValidLab m L t K ↔ ∀ γ x,
      I.M.TripleM m (t.den γ x) (K.at γ x) (L.post γ) ∧
        ∀ p, (K.fx x).has p → I.M.Psi p (supp γ ∪ supp x)
          (Tree.bind (t.den γ x) (probe I L.fx p)) (K.at γ x) :=
  Proofs.validLab_iff_probes hE hI hW

end SSA.RuleCorrespondence

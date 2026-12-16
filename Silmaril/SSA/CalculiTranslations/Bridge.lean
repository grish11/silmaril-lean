module

public import Silmaril.SSA.Krishnaswami.Trans.CPS.Thms
public import Silmaril.SSA.Krishnaswami.Trans.LabTheory.Thms
public import Silmaril.SSA.Krishnaswami.EEC.DualInvol.Thms
public import Silmaril.SSA.Krishnaswami.Trans.CEqv.Thms

import Silmaril.Proofs.SSA.CalculiTranslations.Bridge

/-! # Comparing the two embeddings inside EEC†
New proofs for Neel Krishnaswami’s *ssa-v2* sequential calculi. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.CalculiTranslations

variable {S : Sig} {ε : Eff} {Γ : Ctx S} {A : S.Ty}

open EEC (CEq Side)

/-- At the identity jump the supplied continuation cancels by arrow η. -/
theorem identity_cps (U : Side S) (a : Tm S ε Γ A) :
    CEq U (a.C (.app (.stoup (L := .arr A)) (.var .z))).toCmp a.Ec :=
  Proofs.identity_cps U a

/-- In the pure-uniformity theory, direct EEC equations are exactly CPS equations at the identity jump in EEC. -/
theorem embedding_iff_cps {δ : Eff} (a : Tm S ε Γ A) (b : Tm S δ Γ A) :
    CEq Side.pure a.E b.E ↔ CEq Side.pure
      (a.C (.app (.stoup (L := .arr A)) (.var .z))).toCmp
      (b.C (.app (.stoup (L := .arr A)) (.var .z))).toCmp :=
  Proofs.embedding_iff_cps a b

/-- Every λ_iter equation induces a direct EEC† equation via duality. -/
theorem embedding_congr {a b : Tm S .imp Γ A} (eq : Eqv a b) : CEq Side.pure a.E b.E :=
  Proofs.embedding_congr eq

/-- The direct embedding of a pure term returns its embedded value, up to EEC† equations. -/
theorem embedding_return (v : Tm S .pure Γ A) :
    CEq Side.pure v.E (.ret v.toVal) :=
  Proofs.embedding_return v

/-- With a stoup, double duality can commute a projection past a let. See proofs §§0.3 and 7.6. -/
theorem double_dual_not_literal (S : Sig) (U : Side S) :
    ∃ t : EEC.Cmp S [] (some (.with_ .one .one)) .one,
      t.dc.dc ≠ t ∧ CEq U t.dc.dc t :=
  Proofs.double_dual_not_literal S U

end SSA.CalculiTranslations

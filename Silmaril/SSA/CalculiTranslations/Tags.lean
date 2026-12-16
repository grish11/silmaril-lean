module

public import Silmaril.SSA.CalculiTranslations.Defs
public import Silmaril.SSA.Krishnaswami.EEC.DualEqv.Thms

import Silmaril.Proofs.SSA.CalculiTranslations.Tags

/-! # Linear isomorphisms for tagged sums
New proofs for Neel Krishnaswami’s *ssa-v2* sequential calculi. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.CalculiTranslations

open EEC (CEq Side Cmp)
variable {S : Sig}

/-- Combining the two labels and separating them gives back the original record. -/
theorem separate_combine (U : Side S) (A B : EEC.VTy S.Base) (P : EEC.CTy S.Base) :
    CEq U ((separate A B P).ssubst (combine A B P)) .stoup :=
  Proofs.separate_combine U A B P

/-- Separating a label and combining its branches gives back the original label. -/
theorem combine_separate (U : Side S) (A B : EEC.VTy S.Base) (P : EEC.CTy S.Base) :
    CEq U ((combine A B P).ssubst (separate A B P)) .stoup :=
  Proofs.combine_separate U A B P

/-- Duality gives inverse linear maps for tensors. At the unit this gives F(A+B) ≅ F A ⊕ F B. -/
theorem tensor_sum (U : Side S) (A B : EEC.VTy S.Base) (P : EEC.CTy S.Base) :
    ∃ (f : Cmp S [] (some (.tensor (.sum A B) P)) (.oplus (.tensor A P) (.tensor B P)))
      (g : Cmp S [] (some (.oplus (.tensor A P) (.tensor B P))) (.tensor (.sum A B) P)),
      CEq U (g.ssubst f) .stoup ∧ CEq U (f.ssubst g) .stoup :=
  Proofs.tensor_sum U A B P

end SSA.CalculiTranslations

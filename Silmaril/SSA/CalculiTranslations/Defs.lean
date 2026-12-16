module

public import Silmaril.SSA.Krishnaswami.Trans.Embed.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Defs.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Derived.Thms

/-!
# Syntax tests for Neel Krishnaswami's sequential calculi

New comparisons for *ssa-v2*, `notes/lambda-iter-and-eec.md` §§1–3, 6 and
`notes/proofs.md` §§0, 6, 7 at `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.CalculiTranslations

variable {S : Sig}

/-- A structural test independent of the effect index. Inspect both branches of a case. -/
def effectFree {ε : Eff} {Γ : Ctx S} {A : S.Ty} : Tm S ε Γ A → Bool
  | .var _ | .unit => true
  | .eop .. | .iter .. => false
  | .pop _ a | .inl a | .inr a | .abort a => effectFree a
  | .let_ a b | .pair a b | .letpair a b => effectFree a && effectFree b
  | .case a b c => effectFree a && (effectFree b && effectFree c)

/-- The first-order data grammar. `U` is itself a linear function type. -/
def isData {B : Type} : EEC.VTy B → Bool
  | .base _ | .unit | .zero => true
  | .prod a b | .sum a b => isData a && isData b
  | .lolli .. => false

/-- The variable at the head of the value context is bound and then ignored. -/
def ignoreMap (S : Sig) (P : EEC.CTy S.Base) :
    EEC.Cmp S [.lolli P P, .lolli P P] (some P) P :=
  .let_ (.var .z) .stoup

/-- η-expansion of the remaining free linear map contains a linear application. -/
def expandMap (S : Sig) (P : EEC.CTy S.Base) : EEC.Val S [.lolli P P] (.lolli P P) :=
  .llam (.lapp (.var .z) .stoup)

end SSA.CalculiTranslations

module

import Silmaril.SSA.CalculiTranslations.Thms
import Silmaril.SSA.Krishnaswami.Iter.Sound.Thms

/-! Public clients for Neel Krishnaswami's *ssa-v2*, sequential calculi.
See `NOTICES/KrishnaswamiSSA`. -/

open SSA SSA.CalculiTranslations CategoryTheory
universe u v w

variable {S : Sig} {Γ Δ : Ctx S} {ε : Eff} {A B C D : S.Ty} {L M N : S.LTy}
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {K : IndexedElgotFreyd.{w} V}

-- Both components are fresh for the tail. The input and tail may be effectful.
example (I : Interp S K) (a : Tm S .imp Γ (.prod A B))
    (c : Tm S .imp (B :: A :: Γ) C) (d : Tm S .imp (C :: Γ) D) :
    I.interp (.let_ (.letpair a c) d) = I.interp (.letpair a (.let_ c d.wk₁₂)) :=
  I.sound (.let_pair_assoc a c d)

example (a : Tm S ε Γ A) :
    a.E.isPure = true ↔ ∃ v : Tm S .pure Γ A, a = v.up := by
  rw [embedding_purity, effectFree_iff]

example (a : Tm S ε Γ A) (r : Reg S (A :: Γ) L) :
    uses (a.C r) ≤ uses r ∧ Sharing.labSize (a.C r) ≤ Sharing.labSize r + 15 * Sharing.tmSize a :=
  ⟨(Cren_affine a (Ren.id Γ)).uses_le r, Cren_size a (Ren.id Γ) r⟩

-- Replacing the stoup commutes literally. Data substitution gives a region equation.
example (a : Tm S ε Γ A) (r : Reg S (A :: Γ) L) (t : Lbl S Γ M L) (σ : Subst Γ Δ) :
    LEqv (((a.C r).ssubst t).subst σ) ((a.subst σ).C ((r.ssubst t.wk).subst σ.lift)) := by
  rw [Tm.C, Tm.Cren_ssubst]
  exact a.C_subst σ _

example (s : Lbl S Γ M N) (t : Lbl S Γ L M) :
    Eqv (s.ssubst t).D (.let_ s.D t.D.wk₁) :=
  Eqv.D_ssubst_lbl s t

-- The substituted value need not pass the syntactic purity test.
example {G H : EEC.Ctx S} {T : EEC.Stoup S} {P : EEC.CTy S.Base}
    (σ : EEC.Subst G H) {x y : EEC.Cmp S G T P} (e : EEC.CEq EEC.Side.pure x y) :
    EEC.CEq EEC.Side.pure (x.subst σ).dc (y.subst σ).dc :=
  (EEC.CEq.subst EEC.Side.pure_stable σ e).dc_pure

example (I : Interp Factorial.signature K) : I.interpL Factorial.labels = I.interp Factorial.direct :=
  factorial_denotation I

example : EEC.CEq EEC.Side.pure Factorial.labels.toCmp Factorial.direct.Ec :=
  factorial_cps.symm.toCEq_pure.trans (identity_cps _ _)

-- A mutually recursive record and the calling region use different binders.
example (r : Reg S Γ (.prod L M)) (blocks : Lbl S Γ (.prod L M) M) : Reg S Γ L :=
  .slet (.pair .stoup (.fix .stoup blocks)) r

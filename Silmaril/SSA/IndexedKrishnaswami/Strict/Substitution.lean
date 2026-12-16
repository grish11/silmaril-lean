module

public import Silmaril.SSA.IndexedKrishnaswami.Strict.Subst
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict.Subst

/-! # Atom substitution and reconstruction by a complete case analysis -/

@[expose] public section

namespace SSA.Indexed

variable {S : Sig} {d : Dialect} {Γ Ξ L : Ctx S} {n : Nat}

theorem AnfTree.subst_rgn (σ : AtomSubst d Γ Ξ) (t : AnfTree d S Γ L) :
    (t.subst σ).rgn = t.rgn.subst σ.toSubst :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict.anf_subst σ t

theorem StrictTree.subst_rgn (σ : AtomSubst d Γ Ξ) (t : StrictTree d S Γ L) :
    (t.subst σ).rgn = t.rgn.subst σ.toSubst :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict.strict_subst σ t

variable (f : Form d n) (X : Fin n → S.Ty)

def AnfTree.arm (k : AnfTree d S (sum.fold X :: Γ) L) (i : Fin n) : AnfTree d S (X i :: Γ) L :=
  k.subst (AtomSubst.tag f X i)

theorem AnfTree.cases_eta (v : Atom d S Γ (sum.fold X)) (k : AnfTree d S (sum.fold X :: Γ) L) :
    Rgn.Eqv (cases f X v (arm f X k)).rgn (k.rgn.subst₁ v.expand.tm) := by
  rw [cases_rgn]
  simp only [arm, subst_rgn, AtomSubst.tag_toSubst]
  exact (Lex.cases_eta X v.expand.tm k.rgn).trans (Rgn.let_beta _ _)

theorem StrictTree.cases_eta (v : Atom d S Γ (sum.fold X)) (N : Ctx S)
    (k : Exit d S (sum.fold X :: Γ) (N ++ L))
    (W : ∀ ⦃A : S.Ty⦄, Var N A → StrictTree d S (A :: Γ) (N ++ L)) :
    Rgn.Eqv (tmr N (.cases f X v (Exit.arm f X k)) W).rgn
      (.wh N (k.expand.rgn.subst₁ v.expand.tm) (fun _ x => (W x).rgn)) :=
  Rgn.Eqv.wh_congr (Exit.cases_eta f X v k) (fun _ _ => .refl _)

end SSA.Indexed

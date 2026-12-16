module

public import Silmaril.SSA.IndexedKrishnaswami.Strict.Patterns
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict.Interpretation

/-! # Interpretation of indexed tree eliminators in the native region calculus -/

public section

namespace SSA.Indexed

open SSA.Ord (ARgn SRgn)

variable {S : Sig} {d : Dialect} {Γ L : Ctx S} {n : Nat}
  (f : Form d n) (X : Fin n → S.Ty)

theorem Region.unpack_expand (v : Expr d S .pure Γ (product.fold X))
    (t : Region d S (SSA.Ord.ext Γ (bindings X)) L) :
    (unpack X v t).expand = NormalTree.pattern X v.expand t.expand :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict.pattern_expand X v t

theorem AnfTree.unpack_rgn (v : Atom d S Γ (product.fold X))
    (t : AnfTree d S (SSA.Ord.ext Γ (bindings X)) L) :
    (unpack f X v t).rgn = NormalTree.pattern X v.expand.tm t.rgn :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict.unpack_rgn ARgn.let_ ARgn.letpair
    ARgn.rgn (fun _ _ => rfl) (fun _ _ => rfl) X v.expand t.expand

theorem StrictTree.unpack_rgn (v : Atom d S Γ (product.fold X))
    (t : StrictTree d S (SSA.Ord.ext Γ (bindings X)) L) :
    (unpack f X v t).rgn = NormalTree.pattern X v.expand.tm t.rgn :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict.unpack_rgn SRgn.let_ SRgn.letpair
    SRgn.rgn (fun _ _ => rfl) (fun _ _ => rfl) X v.expand t.expand

theorem AnfTree.cases_rgn (v : Atom d S Γ (sum.fold X)) (k : ∀ i, AnfTree d S (X i :: Γ) L) :
    (cases f X v k).rgn = Lex.cases X v.expand.tm (fun i => (k i).rgn) :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict.cases_rgn X v.expand (fun i => (k i).expand)

/-- The tag and switch may use different spellings. Only the selected
arm executes, with its newest variable bound to the payload. -/
theorem AnfTree.cases_tag (g : Form d n) (i : Fin n) (v : Atom d S Γ (X i))
    (k : ∀ j, AnfTree d S (X j :: Γ) L) :
    Rgn.Eqv (cases f X (.tag g X i v) k).rgn ((k i).rgn.subst₁ v.expand.tm) := by
  rw [cases_rgn, Atom.expand, Ord.inj_tm]
  exact (Lex.cases_inj X i v.expand.tm _).trans (Rgn.let_beta _ _)

theorem AnfTree.strict_cases_tag (g : Form d n) (i : Fin n) (v : Atom d S Γ (X i))
    (k : ∀ j, AnfTree d S (X j :: Γ) L) :
    Rgn.Eqv (cases f X (.tag g X i v) k).strict.rgn ((k i).rgn.subst₁ v.expand.tm) :=
  (strict_eqv _).trans (cases_tag f X g i v k)

theorem StrictTree.finish_eqv (e : Exit d S Γ L) : Rgn.Eqv (finish e).rgn e.expand.rgn :=
  Rgn.wh_nil _ _

/-- Feedback and all declared blocks remain in scope after tag selection. -/
theorem StrictTree.cases_tag (g : Form d n) (i : Fin n) (v : Atom d S Γ (X i)) (N : Ctx S)
    (k : ∀ j, Exit d S (X j :: Γ) (N ++ L))
    (W : ∀ ⦃A : S.Ty⦄, Var N A → StrictTree d S (A :: Γ) (N ++ L)) :
    Rgn.Eqv (tmr N (.cases f X (.tag g X i v) k) W).rgn
      (.wh N ((k i).expand.rgn.subst₁ v.expand.tm) (fun _ x => (W x).rgn)) :=
  Rgn.Eqv.wh_congr (Ord.cases_inj X i v.expand (fun j => (k j).expand)) (fun _ _ => .refl _)

end SSA.Indexed

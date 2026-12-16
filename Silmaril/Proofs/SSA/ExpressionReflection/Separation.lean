module

public import Silmaril.SSA.ExpressionReflection.Separation.Defs
import Silmaril.SSA.ExpressionReflection.Consistency.Thms

/-! Compare two focused terms, answering pure calls consistently
and descending through pairs of matching effectful calls. -/

public section

namespace SSA.ExpressionReflection.Proofs

open LexEquations Tm Observer

variable {S : Sig} {Γ Δ Θ Ξ : Ctx S} {A B C : S.Ty} {F : Fragment}
  {a : Tm S .imp Γ C} {b : Tm S .imp Δ C} {O : Observer F Θ C} {P : Observer F Ξ C}
  {t : Table Θ} {s : Table Ξ} {i : Inputs Γ Θ} {j : Inputs Δ Θ} {ρ : Ren Θ Ξ}

private theorem flip (h : Separates F a b) : Separates F b a :=
  fun O t j i v d m => h O t i j v ⟨d.snd,d.fst,Ne.symm d.ne⟩ fun M r => (m M r).symm

private theorem change_left {x y z : Tm S .imp Θ C}
    (d : O.Distinct x z) (h : ExprEq F x y) : O.Distinct y z :=
  ⟨h.endpoints.2, d.snd, fun k => d.ne ((O.respects h).trans k)⟩

private theorem push_same (h : Same t i j a b) (e : P.Extends O ρ) (u : s.Includes t ρ) :
    Same s (i.push ρ) (j.push ρ) a b := by
  intro M r
  obtain ⟨n, k⟩ := restrict_names e u r
  erw [eval_push, eval_push, ← k]
  exact h M n

private theorem build_step {v : Tm S .pure Γ A} (f : Simple v)
    {k : Tm S .imp (A :: Γ) C} (h : Separates F k b) : Separates F (.let_ v.up k) b := by
  intro Θ O t i j valid d m
  obtain ⟨u, e, g⟩ := simple_data f i
  have q : ExprEq F ((Tm.let_ v.up k).subst i.val) (k.subst (i.cons u).val) := by
    have hk := ((F.fits_subst _ _).1 d.fst).2
    rw [subst, ← up_subst, e, val_cons, ← subst_lift_subst₁]
    exact ExprEq.beta _ ((F.fits_subst _ _).2 hk)
  apply h O t (i.cons u) j valid (change_left d q)
  exact fun M n => (eval_pure n.name i v u (g M n.name) k).symm.trans (m M n)

private theorem split_step (x : Var Γ (.prod A B)) {k : Tm S .imp (B :: A :: Γ) C}
    (h : Separates F k b) : Separates F (.letpair (.var x) k) b := by
  intro Θ O t i j valid d m
  let u := (i x).1
  let w := (i x).2
  have eq : ExprEq F ((Tm.letpair (.var x) k).subst i.val)
      (k.subst ((i.cons u).cons w).val) := by
    have hk := ((F.fits_subst _ _).1 d.fst).2
    have e := beta_pair (reify _ u) (reify _ w) (k.subst i.val.lift.lift) ((F.fits_subst _ _).2 hk)
    simp only [subst₂, subst_subst, Subst.lift_comp_cons, Subst.comp_id] at e
    simpa only [subst, val_cons, Inputs.val, reify, up] using e
  apply h O t ((i.cons u).cons w) j valid (change_left d eq)
  exact fun M n => (eval_split n.name i x k).symm.trans (m M n)

private theorem branch_step (x : Var Γ (.sum A B)) {k : Tm S .imp (A :: Γ) C}
    {l : Tm S .imp (B :: Γ) C} (h : Separates F k b) (g : Separates F l b) :
    Separates F (.case (.var x) k l) b := by
  intro Θ O t i j valid d m
  have hk := (F.fits_subst k i.val.lift).2 ((F.fits_subst _ _).1 d.fst).2.1
  have hl := (F.fits_subst l i.val.lift).2 ((F.fits_subst _ _).1 d.fst).2.2
  cases eq : i x with
  | inl u =>
    have q : ExprEq F ((Tm.case (.var x) k l).subst i.val) (k.subst (i.cons u).val) := by
      have e := beta_left (reify _ u) _ _ hk hl
      simpa only [subst, val_cons, Inputs.val, eq, reify, Sum.elim_inl, up, subst_lift_subst₁] using e
    apply h O t (i.cons u) j valid (change_left d q)
    intro M n
    have e := m M n
    erw [eval_case, eq] at e
    exact e
  | inr u =>
    have q : ExprEq F ((Tm.case (.var x) k l).subst i.val) (l.subst (i.cons u).val) := by
      have e := beta_right (reify _ u) _ _ hk hl
      simpa only [subst, val_cons, Inputs.val, eq, reify, Sum.elim_inr, up, subst_lift_subst₁] using e
    apply g O t (i.cons u) j valid (change_left d q)
    intro M n
    have e := m M n
    erw [eval_case, eq] at e
    exact e

private theorem read_step (p : S.POp) (x : Var Γ (S.psrc p)) {k : Tm S .imp (S.ptrg p :: Γ) C}
    (h : Separates F k b) : Separates F (.let_ (.pop p (.var x)) k) b := by
  intro Θ O t i j valid d m
  have hk := ((F.fits_subst _ _).1 d.fst).2
  obtain ⟨Ξ, ρ, P, s, y, e, d', u, v, hy⟩ := answer d valid p (i x)
  have m' := push_same m e u
  let i' := i.push ρ
  let j' := j.push ρ
  simp only [ren_subst, ← val_push] at d'
  have dif : P.Distinct (k.subst (i'.cons y).val) (b.subst j'.val) := by
    refine ⟨(F.fits_subst _ _).2 hk, d'.snd, fun f => d'.ne ?_⟩
    have l := (F.fits_subst k i'.val.lift).2 hk
    have z := (P.respects (ExprEq.beta (.pop p (reify _ (i' x))) l)).trans (v.2 _ _ _ hy _ l)
    rw [subst_lift_subst₁, ← val_cons] at z
    simpa only [subst, Inputs.val, up] using z.trans f
  apply h P s (i'.cons y) j' v dif
  exact fun M n => (eval_read n.name i' p x y (n.calls _ _ _ hy) k).symm.trans (m' M n)

private theorem returns (x : Var Γ C) (y : Var Δ C) : Separates F (.var x) (.var y) := by
  intro Θ O t i j valid d m
  obtain ⟨M, ⟨n⟩⟩ := realize (distinct_possible d) t valid.1
  have e := m M n
  erw [eval_var, eval_var] at e
  have same := map_inj n.name n.inj C (Tree.ret_inj e)
  exact d.ne (by simp only [subst, Inputs.val, same])

private theorem different (x : Var Γ C) (f : S.EOp) (y : Var Δ (S.esrc f))
    (l : Tm S .imp (S.etrg f :: Δ) C) : Separates F (.var x) (.let_ (.eop f (.var y)) l) := by
  intro Θ O t i j valid d m
  obtain ⟨M, ⟨n⟩⟩ := realize (distinct_possible d) t valid.1
  have e := m M n
  erw [eval_var, eval_call] at e
  exact Tree.ret_ne_node _ _ _ e

private theorem move_reply (k : Tm S .imp (A :: Γ) C) (i : Inputs Γ Θ)
    (ρ : Ren Θ Ξ) (y : Data Ξ A) :
    (k.subst i.val.lift).subst ((Subst.ofRen ρ).cons (reify _ y)) =
      k.subst ((i.push ρ).cons y).val := by
  rw [subst_subst, Subst.lift_comp_cons, val_cons, val_push]
  congr 2
  funext A x
  exact subst_ofRen _ _

private theorem calls (f g : S.EOp) (x : Var Γ (S.esrc f)) (y : Var Δ (S.esrc g))
    {k : Tm S .imp (S.etrg f :: Γ) C} {l : Tm S .imp (S.etrg g :: Δ) C}
    (h : Separates F k l) : Separates F (.let_ (.eop f (.var x)) k) (.let_ (.eop g (.var y)) l) := by
  intro Θ O t i j valid d m
  obtain ⟨M, ⟨n⟩⟩ := realize (distinct_possible d) t valid.1
  have eq := m M n
  erw [eval_call, eval_call] at eq
  have head := Tree.node_act_inj eq
  have fg : f = g := congrArg Sigma.fst head
  subst g
  have arg : i x = j y := map_inj n.name n.inj _ (eq_of_heq (Sigma.mk.inj head).2)
  simp only [subst, Inputs.val, arg] at d
  obtain ⟨Ξ, ρ, P, z, e, diff⟩ := reply _ _ _ d
  rw [move_reply, move_reply] at diff
  let i' := i.push ρ
  let j' := j.push ρ
  have arg' : i' x = j' y := congrArg (move ρ _) arg
  apply h P (t.push ρ) (i'.cons z) (j'.cons z) (push_valid valid e) diff
  intro N r
  have agreement := push_same m e (push_includes t ρ) N r
  erw [eval_call, eval_call] at agreement
  change Tree.node (R := N.Reply) ⟨f, mapData r.name _ (i' x)⟩
      (fun a => N.interp.interp k (point r.name i', a)) =
    Tree.node ⟨f, mapData r.name _ (j' y)⟩ (fun a => N.interp.interp l (point r.name j', a)) at agreement
  erw [arg'] at agreement
  exact congrFun (Tree.node_inj agreement) (mapData r.name _ z)

private theorem empty_step (x : Var Γ .zero) : Separates F (.abort (.var x)) b := by
  intro Θ O t i
  exact PEmpty.elim (i x)

private theorem against_return (u : Focus a) (x : Var Δ C) : Separates F a (.var x) := by
  induction u with
  | ret y => exact returns y x
  | build f _ ih => exact build_step f (ih x)
  | pop p y _ ih => exact read_step p y (ih x)
  | eop f y _ _ => exact flip (different x f y _)
  | split y _ ih => exact split_step y (ih x)
  | branch y _ _ il ir => exact branch_step y (il x) (ir x)
  | empty y => exact empty_step y

private theorem against_call (u : Focus a) (f : S.EOp) (x : Var Δ (S.esrc f))
    (k : Tm S .imp (S.etrg f :: Δ) C)
    (h : ∀ {Ξ} {l : Tm S .imp Ξ C}, Focus l → Separates F k l) :
    Separates F a (.let_ (.eop f (.var x)) k) := by
  induction u with
  | ret y => exact different y f x k
  | build v _ ih => exact build_step v (ih k h)
  | pop p y _ ih => exact read_step p y (ih k h)
  | eop g y z _ => exact calls g f y x (flip (h z))
  | split y _ ih => exact split_step y (ih k h)
  | branch y _ _ il ir => exact branch_step y (il k h) (ir k h)
  | empty y => exact empty_step y

/-- Every distinction between focused computations survives in a
total model. The two input contexts may be different. -/
theorem focus_separates (u : Focus a) (v : Focus b) : Separates F a b := by
  induction u generalizing Δ with
  | ret x => exact flip (against_return v x)
  | build f _ ih => exact build_step f (ih v)
  | pop p x _ ih => exact read_step p x (ih v)
  | eop f x _ ih => exact flip (against_call v f x _ (fun w => ih w))
  | split x _ ih => exact split_step x (ih v)
  | branch x _ _ il ir => exact branch_step x (il v) (ir v)
  | empty x => exact empty_step x

/-- Equality in all action-tree models entails a derivation at the
original bound. Only the two endpoints need to be loop-free. -/
theorem complete {a b : Tm S .imp Γ C} (hn : F ≠ .iter) (ha : F.fits a) (hb : F.fits b)
    (h : ∀ M : Model S, M.interp.interp a = M.interp.interp b) : ExprEq F a b := by
  obtain ⟨u, fu, eu⟩ := focus a ha hn
  obtain ⟨v, fv, ev⟩ := focus b hb hn
  refine eu.trans (ExprEq.trans ?_ ev.symm)
  by_contra ne
  obtain ⟨Θ, O, i, d⟩ := select_inputs eu.endpoints.2 ev.endpoints.2 ne
  let t : Table Θ := fun _ _ _ => False
  have valid : t.Valid O := ⟨fun _ _ _ _ e => e.elim, fun _ _ _ e => e.elim⟩
  apply focus_separates fu fv O t i i valid d
  intro M n
  exact congrFun ((M.interp.sound eu.sound).symm.trans ((h M).trans (M.interp.sound ev.sound)))
    (point n.name i)

/-- Every failure of loop-free equality is witnessed at an actual input
by unequal trees in a total interpretation of the same signature. -/
theorem separate {a b : Tm S .imp Γ C} (hn : F ≠ .iter) (ha : F.fits a) (hb : F.fits b)
    (h : ¬ ExprEq F a b) :
    ∃ (M : Model S) (γ : M.interp.ctx Γ), M.interp.interp a γ ≠ M.interp.interp b γ := by
  by_contra! e
  exact h (complete hn ha hb (fun M => funext (e M)))

/-- In a possible context, distinct effectful call symbols can never
be identified, regardless of how their continuations behave. -/
theorem first_call {f g : S.EOp} {x : Var Γ (S.esrc f)} {y : Var Γ (S.esrc g)}
    {k : Tm S .imp (S.etrg f :: Γ) C} {l : Tm S .imp (S.etrg g :: Γ) C}
    (h : Possible Γ) (e : Eqv (.let_ (.eop f (.var x)) k) (.let_ (.eop g (.var y)) l)) :
    f = g := by
  obtain ⟨M, ⟨γ⟩⟩ := (possible_iff_model Γ).mp h
  have q := congrFun (M.interp.sound e) γ
  erw [interp_call, interp_call] at q
  exact congrArg Sigma.fst (Tree.node_act_inj q)

end SSA.ExpressionReflection.Proofs

module

public import Silmaril.SSA.ExpressionReflection.Evaluation.Defs

public section

namespace SSA.ExpressionReflection.Proofs

open Tm LexEquations

variable {S : Sig} {Γ Δ Θ : Ctx S} {A B C : S.Ty} {M : Model S}

theorem eval_push (n : Naming M Θ) (i : Inputs Γ Δ) (ρ : Ren Δ Θ) (a : Tm S .imp Γ A) :
    eval n (i.push ρ) a = eval (n.pre ρ) i a := by
  erw [eval, eval, point_push]

theorem eval_var (n : Naming M Δ) (i : Inputs Γ Δ) (x : Var Γ A) :
    eval n i (.var x) = Tree.ret (mapData n A (i x)) := by
  change Tree.ret (M.interp.var x (point n i)) = _
  erw [point_var]
  rfl

private theorem point_cons (n : Naming M Δ) (i : Inputs Γ Δ) (v : Data Δ A) :
    point n (i.cons v) = (point n i, mapData n A v) := rfl

private theorem eval_let (n : Naming M Δ) (i : Inputs Γ Δ)
    (a : Tm S .imp Γ A) (k : Tm S .imp (A :: Γ) B) :
    eval n i (.let_ a k) = Tree.bind (eval n i a) (fun y => M.interp.interp k (point n i, y)) := rfl

theorem eval_pure (n : Naming M Δ) (i : Inputs Γ Δ) (v : Tm S .pure Γ A)
    (u : Data Δ A) (h : M.interp.interpP v (point n i) = mapData n A u)
    (k : Tm S .imp (A :: Γ) B) :
    eval n i (.let_ v.up k) = eval n (i.cons u) k := by
  have h' : eval n i v.up = Tree.ret (mapData n A u) := by
    rw [eval, Interp.interp_up, ← h]
    rfl
  erw [eval_let, h', Tree.ret_bind, eval, point_cons]
  rfl

/-- At any actual input a call exposes its symbol and argument,
even when its continuation has no possible replies. -/
theorem interp_call (M : Model S) (γ : M.interp.ctx Γ) (f : S.EOp) (x : Var Γ (S.esrc f))
    (k : Tm S .imp (S.etrg f :: Γ) C) :
    M.interp.interp (.let_ (.eop f (.var x)) k) γ =
      Tree.node (R := M.Reply) ⟨f, M.interp.var x γ⟩ (fun y => M.interp.interp k (γ, y)) := by
  change Tree.bind
    (Tree.bind (Tree.ret (M.interp.var x γ))
      (fun z => Tree.node (R := M.Reply) (X := (S.etrg f).interp M.base) ⟨f, z⟩ Tree.ret))
    (fun y => M.interp.interp k (γ, y)) = _
  erw [Tree.ret_bind, Tree.bind_node]
  congr 1
  funext y
  exact Tree.ret_bind _ _

theorem eval_call (n : Naming M Δ) (i : Inputs Γ Δ) (f : S.EOp) (x : Var Γ (S.esrc f))
    (k : Tm S .imp (S.etrg f :: Γ) C) :
    eval n i (.let_ (.eop f (.var x)) k) =
      Tree.node (R := M.Reply) ⟨f, mapData n _ (i x)⟩ (fun y => M.interp.interp k (point n i, y)) := by
  erw [eval, interp_call, point_var]

theorem eval_read (n : Naming M Δ) (i : Inputs Γ Δ) (p : S.POp) (x : Var Γ (S.psrc p))
    (u : Data Δ (S.ptrg p)) (h : M.op p (mapData n _ (i x)) = mapData n _ u)
    (k : Tm S .imp (S.ptrg p :: Γ) C) :
    eval n i (.let_ (.pop p (.var x)) k) = eval n (i.cons u) k := by
  have h' : eval n i (.pop p (.var x)) = Tree.ret (mapData n _ u) := by
    change Tree.bind (eval n i (.var x)) (fun z => Tree.ret (M.op p z)) = _
    erw [eval_var, Tree.ret_bind, h]
  erw [eval_let, h', Tree.ret_bind, eval, point_cons]
  rfl

theorem eval_split (n : Naming M Δ) (i : Inputs Γ Δ) (x : Var Γ (.prod A B))
    (k : Tm S .imp (B :: A :: Γ) C) :
    eval n i (.letpair (.var x) k) = eval n ((i.cons (i x).1).cons (i x).2) k := by
  change Tree.bind (eval n i (.var x))
    (fun z => M.interp.interp k ((point n i, z.1), z.2)) = _
  erw [eval_var, Tree.ret_bind, eval, point_cons, point_cons]
  rfl

theorem eval_case (n : Naming M Δ) (i : Inputs Γ Δ) (x : Var Γ (.sum A B))
    (k : Tm S .imp (A :: Γ) C) (l : Tm S .imp (B :: Γ) C) :
    eval n i (.case (.var x) k l) =
      Sum.elim (fun y => eval n (i.cons y) k) (fun z => eval n (i.cons z) l) (i x) := by
  change Tree.bind (eval n i (.var x)) _ = _
  erw [eval_var, Tree.ret_bind]
  cases i x <;> rfl

/-- Constructor evaluation commutes with reification and interpretation. -/
theorem simple_data {v : Tm S .pure Γ A} (h : Simple v) (i : Inputs Γ Δ) :
    ∃ d : Data Δ A, v.subst i.val = reify A d ∧
      ∀ (M : Model S) (n : Naming M Δ), M.interp.interpP v (point n i) = mapData n A d := by
  cases h with
  | var x =>
    refine ⟨i x, by simp only [subst, up_pure, Inputs.val], ?_⟩
    intro M n
    rw [Interp.interpP]
    exact point_var n i x
  | unit =>
    refine ⟨(), rfl, ?_⟩
    intro M n
    rfl
  | pair x y =>
    refine ⟨(i x, i y), by simp only [subst, up_pure, Inputs.val, reify], ?_⟩
    intro M n
    simp only [Interp.interpP]
    exact congrArg₂ Prod.mk (point_var n i x) (point_var n i y)
  | inl x =>
    refine ⟨.inl (i x), by simp only [subst, up_pure, Inputs.val, reify, Sum.elim_inl], ?_⟩
    intro M n
    simp only [Interp.interpP]
    exact congrArg Sum.inl (point_var n i x)
  | inr x =>
    refine ⟨.inr (i x), by simp only [subst, up_pure, Inputs.val, reify, Sum.elim_inr], ?_⟩
    intro M n
    simp only [Interp.interpP]
    exact congrArg Sum.inr (point_var n i x)

end SSA.ExpressionReflection.Proofs

module

public import Silmaril.SSA.ExpressionReflection.Evaluation.Defs
import Silmaril.Proofs.SSA.ExpressionReflection.Evaluation

/-! Evaluation of focused expressions in the action-tree model. -/

public section

namespace SSA.ExpressionReflection

open Tm LexEquations

variable {S : Sig} {Γ Δ Θ : Ctx S} {A B C : S.Ty} {M : Model S}

theorem eval_push (n : Naming M Θ) (i : Inputs Γ Δ) (ρ : Ren Δ Θ) (a : Tm S .imp Γ A) :
    eval n (i.push ρ) a = eval (n.pre ρ) i a :=
  Proofs.eval_push n i ρ a

theorem eval_var (n : Naming M Δ) (i : Inputs Γ Δ) (x : Var Γ A) :
    eval n i (.var x) = Tree.ret (mapData n A (i x)) :=
  Proofs.eval_var n i x

theorem eval_pure (n : Naming M Δ) (i : Inputs Γ Δ) (v : Tm S .pure Γ A)
    (u : Data Δ A) (h : M.interp.interpP v (point n i) = mapData n A u)
    (k : Tm S .imp (A :: Γ) B) :
    eval n i (.let_ v.up k) = eval n (i.cons u) k :=
  Proofs.eval_pure n i v u h k

/-- At any actual input a call exposes its symbol and argument,
even when its continuation has no possible replies. -/
theorem interp_call (M : Model S) (γ : M.interp.ctx Γ) (f : S.EOp) (x : Var Γ (S.esrc f))
    (k : Tm S .imp (S.etrg f :: Γ) C) :
    M.interp.interp (.let_ (.eop f (.var x)) k) γ =
      Tree.node (R := M.Reply) ⟨f, M.interp.var x γ⟩ (fun y => M.interp.interp k (γ, y)) :=
  Proofs.interp_call M γ f x k

theorem eval_call (n : Naming M Δ) (i : Inputs Γ Δ) (f : S.EOp) (x : Var Γ (S.esrc f))
    (k : Tm S .imp (S.etrg f :: Γ) C) :
    eval n i (.let_ (.eop f (.var x)) k) =
      Tree.node (R := M.Reply) ⟨f, mapData n _ (i x)⟩ (fun y => M.interp.interp k (point n i, y)) :=
  Proofs.eval_call n i f x k

theorem eval_read (n : Naming M Δ) (i : Inputs Γ Δ) (p : S.POp) (x : Var Γ (S.psrc p))
    (u : Data Δ (S.ptrg p)) (h : M.op p (mapData n _ (i x)) = mapData n _ u)
    (k : Tm S .imp (S.ptrg p :: Γ) C) :
    eval n i (.let_ (.pop p (.var x)) k) = eval n (i.cons u) k :=
  Proofs.eval_read n i p x u h k

theorem eval_split (n : Naming M Δ) (i : Inputs Γ Δ) (x : Var Γ (.prod A B))
    (k : Tm S .imp (B :: A :: Γ) C) :
    eval n i (.letpair (.var x) k) = eval n ((i.cons (i x).1).cons (i x).2) k :=
  Proofs.eval_split n i x k

theorem eval_case (n : Naming M Δ) (i : Inputs Γ Δ) (x : Var Γ (.sum A B))
    (k : Tm S .imp (A :: Γ) C) (l : Tm S .imp (B :: Γ) C) :
    eval n i (.case (.var x) k l) =
      Sum.elim (fun y => eval n (i.cons y) k) (fun z => eval n (i.cons z) l) (i x) :=
  Proofs.eval_case n i x k l

/-- Constructor evaluation commutes with reification and interpretation. -/
theorem simple_data {v : Tm S .pure Γ A} (h : Simple v) (i : Inputs Γ Δ) :
    ∃ d : Data Δ A, v.subst i.val = reify A d ∧
      ∀ (M : Model S) (n : Naming M Δ), M.interp.interpP v (point n i) = mapData n A d :=
  Proofs.simple_data h i

end SSA.ExpressionReflection

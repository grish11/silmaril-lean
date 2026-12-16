module

public import Mathlib.Data.Fintype.Sum
public import Silmaril.SSA.AssertionIdeas.Finite.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Denot.Thms

/-! # Execute the finite-state check on Krishnaswami's actual source terms -/

@[expose] public section
namespace Silmaril.SSA.AssertionIdeas.Finite

open AssertionPowerset _root_.SSA CategoryTheory

/-- Effective primitive interpretations. Base types are finite.
Tests can be supplied as unit rows, returning only on success. -/
structure Machine (H : Type) (S : Sig) where
  base : S.Base → Type
  enum (i : S.Base) : Fintype (base i)
  pop (p : S.POp) : (S.psrc p).interp base → (S.ptrg p).interp base
  eop (f : S.EOp) : (S.esrc f).interp base → Row H ((S.etrg f).interp base)

namespace Machine

variable {H : Type} {S : Sig} (M : Machine H S)

noncomputable def impl : Interp S (model H) :=
  ⟨M.base, fun p => ↾(M.pop p), fun f a => denote (M.eop f a)⟩

@[instance_reducible] def values : (A : S.Ty) → Fintype (M.impl.ty A)
  | .base i => M.enum i
  | .unit => inferInstanceAs (Fintype Unit)
  | .zero => inferInstanceAs (Fintype PEmpty)
  | .prod A B =>
    letI := values A
    letI := values B
    inferInstanceAs (Fintype (M.impl.ty A × M.impl.ty B))
  | .sum A B =>
    letI := values A
    letI := values B
    inferInstanceAs (Fintype (M.impl.ty A ⊕ M.impl.ty B))

@[instance_reducible] def inputs : (Γ : Ctx S) → Fintype (M.impl.ctx Γ)
  | [] => inferInstanceAs (Fintype Unit)
  | A :: Γ =>
    letI := inputs Γ
    letI := M.values A
    inferInstanceAs (Fintype (M.impl.ctx Γ × M.impl.ty A))

def get : {Γ : Ctx S} → {A : S.Ty} → Var Γ A → M.impl.ctx Γ → M.impl.ty A
  | _, _, .z, γ => γ.2
  | _, _, .s x, γ => get x γ.1

variable [Fintype H]

/-- Follow the original direct interpreter, computing Boolean queries.
Only the loop header type and the heap determine the iteration bound. -/
def query : {ε : Eff} → {Γ : Ctx S} → {A : S.Ty} →
    Tm S ε Γ A → M.impl.ctx Γ → Query H (M.impl.ty A)
  | _, _, _, .var x, γ => pure (M.get x γ)
  | _, _, _, .pop p a, γ => bind (query a γ) fun x => pure (M.pop p x)
  | _, _, _, .eop f a, γ => bind (query a γ) fun x => row (M.eop f x)
  | _, _, _, .let_ a b, γ => bind (query a γ) fun x => query b (γ, x)
  | _, _, _, .unit, _ => pure ()
  | _, _, _, .pair a b, γ => bind (query a γ) fun x => bind (query b γ) fun y => pure (x, y)
  | _, _, _, .letpair a b, γ => bind (query a γ) fun p => query b ((γ, p.1), p.2)
  | _, _, _, .inl a, γ => bind (query a γ) fun x => pure (Sum.inl x)
  | _, _, _, .inr a, γ => bind (query a γ) fun x => pure (Sum.inr x)
  | _, _, _, .case a b c, γ =>
    bind (query a γ) (Sum.elim (fun x => query b (γ, x)) (fun x => query c (γ, x)))
  | _, _, _, .abort a, γ => bind (query a γ) PEmpty.elim
  | _, _, _, .iter (A := A) a b, γ =>
    letI := M.values A
    bind (query a γ) (loop fun x => query b (γ, x))

variable {Γ : Ctx S} {L : S.LTy} {K : S.CTy}

/-- Check every immutable input, including the incoming argument of
a label, using the port's translation to λ_iter. -/
def compare [DecidableEq H] [DecidableEq (M.impl.lty L)] (r t : LTm S Γ L K)
    (p : M.impl.ctx (K.ext Γ) → H → Bool) (q : M.impl.ctx (K.ext Γ) → M.impl.lty L × H → Bool) :
    Bool :=
  letI := M.values L.erase
  letI := M.inputs (K.ext Γ)
  decide (∀ γ, check (p γ) (M.query r.D γ) (M.query t.D γ) (q γ) = true)

/-- Compare denotations without requiring either side to be safe. -/
def equates [DecidableEq H] [DecidableEq (M.impl.lty L)] (r t : LTm S Γ L K) : Bool :=
  letI := M.values L.erase
  letI := M.inputs (K.ext Γ)
  decide (∀ γ, same (M.query r.D γ) (M.query t.D γ) = true)

end Machine
end Silmaril.SSA.AssertionIdeas.Finite

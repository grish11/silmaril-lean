module

public import Silmaril.SSA.MLIR.Institution.Syntax.Defs

/-!
# Separating total interpretations for isolated MLIR expressions

Part of the comparison with Neel Krishnaswami's SSA. This new model
observes an arbitrary callback only on its own formal arguments.
It can return no syntax for an ill-scoped probe. It always recovers
the complete syntax of a term evaluated on its formal arguments.
-/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions

open Silmaril.MLIR.Institution

abbrev Vocabulary := Silmaril.MLIR.Institution.Signature true

namespace Probe

noncomputable section

open Classical

variable {S : Vocabulary}

/-- A value can report a term in each context in which it makes sense. -/
abbrev Value (S : Vocabulary) (s : S.Ty) :=
  (C : Syntax.Context S) → Option (Term S C.ty s)

def formals (C : Syntax.Context S) : Assignment (Value S) C.ty :=
  fun i D => if h : C = D then h ▸ some (Term.var i) else none

@[simp] theorem formals_self (C : Syntax.Context S) (i : Fin C.length) :
    formals C i C = some (.var i) := by simp [formals]

variable {n : Nat} {Γ : Fin n → S.Ty} {s : S.Ty}
    {a : OpArity true} {p : Silmaril.MLIR.Institution.Profile a S.Ty}

def assemble (o : S.Op p) (args : ∀ i, Option (Term S Γ (p.operand i)))
    (bodies : ∀ r j, Option (Term S (p.param r) (p.yield r j))) (i : Fin a.results) :
    Option (Term S Γ (p.result i)) :=
  if h : (∀ j, (args j).isSome) ∧ (∀ r j, (bodies r j).isSome) then
    some (.app o (fun j => (args j).get (h.1 j)) (fun r j => (bodies r j).get (h.2 r j)) i)
  else none

theorem assemble_some (o : S.Op p) (args : Block S Γ p.operand)
    (bodies : ∀ r, Block S (p.param r) (p.yield r)) (i : Fin a.results) :
    assemble o (fun j => some (args j)) (fun r j => some (bodies r j)) i = some (.app o args bodies i) := by
  simp [assemble]

def model (S : Vocabulary) : Model S where
  carrier := Value S
  op {_} {p} o args bodies i C :=
    assemble o (fun j => args j C)
      (fun r j => let D := ⟨_, p.param r⟩; bodies r (formals D) j D) i

/-- Test at the formal parameters of the term's own context. -/
def quote (t : Term S Γ s) : Option (Term S Γ s) :=
  t.denote (model S) (formals ⟨n, Γ⟩) ⟨n, Γ⟩

theorem quote_app (o : S.Op p) (args : Block S Γ p.operand)
    (bodies : ∀ r, Block S (p.param r) (p.yield r)) (i : Fin a.results) :
    quote (.app o args bodies i) = assemble o (fun j => quote (args j)) (fun r j => quote (bodies r j)) i := rfl

theorem reify (t : Term S Γ s) : quote t = some t := by
  induction t with
  | var i => exact formals_self _ _
  | app o args bodies i ih hb => simp only [quote_app, ih, hb, assemble_some]

end
end Probe

variable {S : Vocabulary}

/-- One interpretation separates all unequal blocks, even at nested
isolated applications. This uses unrestricted total pure models. -/
theorem probe_iff (e : Equation S) : e.Holds (Probe.model S) ↔ e.lhs = e.rhs := by
  refine ⟨fun h => funext fun i => Option.some.inj ?_, fun h _ _ => by rw [h]⟩
  rw [← Probe.reify, ← Probe.reify]
  exact congrFun (h (Probe.formals ⟨_, e.context⟩) i) ⟨_, e.context⟩

theorem valid_iff (e : Equation S) : (∀ M, e.Holds M) ↔ e.lhs = e.rhs :=
  ⟨fun h => (probe_iff e).mp (h _), fun h _ _ _ => by rw [h]⟩

end SSA.Indexed.MLIR.Regions

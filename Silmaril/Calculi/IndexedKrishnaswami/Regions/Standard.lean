module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Defs

/-! # Function-space semantics for the generated vocabulary -/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions

open Silmaril.MLIR.Institution

variable {S : Vocabulary} {a : OpArity true} {p : Prof S a}

/-- Use the full function space. No choice of a default element is required. -/
def Wire.values (arity : Option Nat) (dom : Fin (arity.getD 0) → Type) (cod : Type) : Type :=
  if arity.isSome then ((i : Fin _) → dom i) → cod else cod

def carrier (M : Model S) (w : Wire S) :=
  Wire.values w.arity (M.carrier ∘ w.param) (M.carrier w.result)

/-- Read a typed child by its original position. -/
def read {V : Wire S → Type} {out : S.Ty → Wire S} {X : Fin (width a) → Wire S}
    (h : X = slot p out ∘ order a) (x : Assignment V X) (k : Key a) : V (slot p out k) :=
  cast (congrArg V ((congrFun h ((order a).symm k)).trans
    (congrArg (slot p out) ((order a).apply_symm_apply k)))) (x ((order a).symm k))

@[simp] theorem read_order {V : Wire S → Type} {out : S.Ty → Wire S}
    (x : ∀ k, V (slot p out k)) (k : Key a) :
    read (V := V) (p := p) (out := out) rfl (fun i => x (order a i)) k = x k := by
  exact eq_of_heq ((cast_heq _ _).trans (congr_arg_heq x ((order a).apply_symm_apply k)))

/-- Reassemble all yield functions into one callback per region.
A lifted operation evaluates its operands at the incoming assignment,
but the callbacks are independent of that assignment. -/
def interpret (M : Model S) {b : OpArity false}
    {q : Silmaril.MLIR.Institution.Profile b (Wire S)} :
    Prim S q → Assignment (carrier M) q.operand → Assignment (carrier M) q.result
  | .proj _ i, _ => fun _ env => env i
  | .call o h, x => M.op o (fun j => read h x (.inl j))
      (fun r env j => read h x (.inr ⟨r, j⟩) env)
  | .lift _ o h, x => fun i env => M.op o (fun j => read h x (.inl j) env)
      (fun r params j => read h x (.inr ⟨r, j⟩) params) i

def standard (M : Model S) : Model (target S) :=
  ⟨carrier M, fun o x _ => interpret M o x⟩

end SSA.Indexed.MLIR.Regions

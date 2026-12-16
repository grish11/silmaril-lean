module

public import Silmaril.SSA.MLIR.Institution.Syntax.Defs
public import Silmaril.SSA.IndexedProducts.Coherence

/-!
# Compiling isolated MLIR bodies to a first-order pure vocabulary

New comparison with Neel Krishnaswami's SSA. A function sort represents
one yield in a block-parameter context. There is no body syntax in the
alphabet. Projection and pointwise application build the functions in code.
-/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions

open Silmaril.MLIR.Institution

abbrev Vocabulary := Silmaril.MLIR.Institution.Signature true

variable {S : Vocabulary} {n m : Nat} {a : OpArity true}

/-- An ordinary value or a single yield as a function of a fresh parameter packet.
`some 0` is a function on the empty packet. -/
structure Wire (S : Vocabulary) where
  arity : Option Nat
  param : Fin (arity.getD 0) → S.Ty
  result : S.Ty

def data (s : S.Ty) : Wire S := ⟨none, fun _ => s, s⟩
def arrow (Γ : Fin n → S.Ty) (s : S.Ty) : Wire S := ⟨some n, Γ, s⟩

abbrev Key (a : OpArity true) := Fin a.operands ⊕ (Σ r : a.Region, Fin (a.region r).yields)
abbrev width (a : OpArity true) := a.operands + ∑ r : a.Region, (a.region r).yields

/-- Operands first, then yields in region order and within-region order. -/
def order (a : OpArity true) : Fin (width a) ≃ Key a :=
  finSumFinEquiv.symm.trans ((Equiv.refl _).sumCongr finSigmaFinEquiv.symm)

abbrev Prof (S : Vocabulary) (a : OpArity true) := Silmaril.MLIR.Institution.Profile a S.Ty

def slot (p : Prof S a) (out : S.Ty → Wire S) : Key a → Wire S
  | .inl j => out (p.operand j)
  | .inr ⟨r, j⟩ => arrow (p.param r) (p.yield r j)

def profile (X : Fin n → Wire S) (Y : Fin m → Wire S) :
    Silmaril.MLIR.Institution.Profile (⟨n, m, ()⟩ : OpArity false) (Wire S) :=
  ⟨X, Y, fun r _ => Y (Fin.elim0 r), fun r _ => Y (Fin.elim0 r)⟩

/-- The input profile is explicit so a sort map can act pointwise even
when it identifies sorts. The equality fixes the indexing uniquely. -/
inductive Prim (S : Vocabulary) :
    {b : OpArity false} → Silmaril.MLIR.Institution.Profile b (Wire S) → Type where
  | proj {n : Nat} (Γ : Fin n → S.Ty) (i : Fin n) :
    Prim S (profile (fun _ : Fin 0 => arrow Γ (Γ i)) (fun _ : Fin 1 => arrow Γ (Γ i)))
  | call {a : OpArity true} {p : Prof S a} (o : S.Op p) {X : Fin (width a) → Wire S}
    (h : X = slot p data ∘ order a) : Prim S (profile X (data ∘ p.result))
  | lift {n : Nat} (Γ : Fin n → S.Ty) {a : OpArity true} {p : Prof S a} (o : S.Op p)
    {X : Fin (width a) → Wire S} (h : X = slot p (arrow Γ) ∘ order a) :
    Prim S (profile X (arrow Γ ∘ p.result))

def target (S : Vocabulary) : Silmaril.MLIR.Institution.Signature false := ⟨Wire S, Prim S⟩

variable {p : Prof S a} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty} {s : S.Ty}

/-- Combine an operand family with the family of functions for isolated yields. -/
def children {V : Wire S → Type} {out : S.Ty → Wire S}
    (args : ∀ i, V (out (p.operand i))) (bodies : ∀ r j, V (arrow (p.param r) (p.yield r j))) :
    ∀ k, V (slot p out k)
  | .inl j => args j
  | .inr ⟨r, j⟩ => bodies r j

variable {l : Nat} {Θ : Fin l → Wire S}

/-- Compile in a completely arbitrary ambient context. No ambient variable
is read. Nested bodies reset the parameter context at each binder. -/
def freeze {n : Nat} {Γ : Fin n → S.Ty} {s : S.Ty} : Term S Γ s → Term (target S) Θ (arrow Γ s)
  | .var i => .app (S := target S) (Prim.proj Γ i) (fun j => Fin.elim0 j) (fun r => Fin.elim0 r) 0
  | .app (a := a) (p := p) o args bodies i =>
    .app (S := target S) (Prim.lift Γ o rfl)
      (fun k => children (V := Term (target S) Θ) (p := p) (out := arrow Γ)
        (fun j => freeze (args j)) (fun r j => freeze (bodies r j)) (order a k))
      (fun r => Fin.elim0 r) i

/-- Direct computation in the outer block. Only the isolated children are frozen. -/
def direct {s : S.Ty} : Term S Γ s → Term (target S) (data ∘ Γ) (data s)
  | .var i => .var i
  | .app (a := a) (p := p) o args bodies i =>
    .app (S := target S) (Prim.call o rfl)
      (fun k => children (V := Term (target S) (data ∘ Γ)) (p := p) (out := data)
        (fun j => direct (args j)) (fun r j => freeze (bodies r j)) (order a k))
      (fun r => Fin.elim0 r) i

def lower (b : Block S Γ Δ) : Block (target S) (data ∘ Γ) (data ∘ Δ) :=
  fun i => direct (b i)

def equation (e : Equation S) : Equation (target S) :=
  ⟨e.inputs, e.outputs, data ∘ e.context, data ∘ e.results, lower e.lhs, lower e.rhs⟩

end SSA.Indexed.MLIR.Regions

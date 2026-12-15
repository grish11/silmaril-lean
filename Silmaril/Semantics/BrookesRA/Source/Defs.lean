module

public import Silmaril.Semantics.BrookesRA.Denotation.Thms

/-! Typed compositional encoding of λRA (§§4, 7.1). Lean types denote
semantic types and functions out of Γ denote open expressions. Values and
computations have separate interpretations, even for tuples of values. -/

@[expose] public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA.Source

abbrev Value (Γ X : Type) := Γ → X
abbrev Term (L V : Type) (M : Model) (Γ X : Type) := Γ → Behavior L V M X
abbrev Arrow (L V : Type) (M : Model) (X Y : Type) := X → Behavior L V M Y
abbrev Product {n : Nat} (F : Fin n → Type) := (i : Fin n) → F i
abbrev Variant {n : Nat} (F : Fin n → Type) := Sigma F

variable {L V Γ X Y : Type} {M : Model} {n : Nat} {F : Fin n → Type}

def var (lookup : Value Γ X) : Term L V M Γ X := fun γ => ret (lookup γ)

def lambdaValue (body : Term L V M (Γ × X) Y) : Value Γ (Arrow L V M X Y) :=
  fun γ x => body (γ, x)

def lam (body : Term L V M (Γ × X) Y) : Term L V M Γ (Arrow L V M X Y) :=
  var (lambdaValue body)

def app (f : Term L V M Γ (Arrow L V M X Y)) (arg : Term L V M Γ X) :
    Term L V M Γ Y :=
  fun γ => bind (f γ) fun g => bind (arg γ) g

def tupleValue (xs : (i : Fin n) → Value Γ (F i)) : Value Γ (Product F) :=
  fun γ i => xs i γ

def variantValue (i : Fin n) (x : Value Γ (F i)) : Value Γ (Variant F) :=
  fun γ => ⟨i, x γ⟩

/-- Exactly n left-to-right binds followed by the continuation, including
the empty product. No unit laws are needed in the null or generating model. -/
def gather : (k : Nat) → (T : Fin k → Type) → ((i : Fin k) → Behavior L V M (T i)) →
    (Product T → Behavior L V M Y) → Behavior L V M Y
  | 0, _, _, done => done (fun i => Fin.elim0 i)
  | k + 1, T, xs, done => bind (xs 0) fun x =>
      gather k (fun i => T i.succ) (fun i => xs i.succ) fun rest =>
        done (Fin.cases x rest)

def tuple (xs : (i : Fin n) → Term L V M Γ (F i)) : Term L V M Γ (Product F) :=
  fun γ => gather n F (fun i => xs i γ) ret

def variant (i : Fin n) (x : Term L V M Γ (F i)) : Term L V M Γ (Variant F) :=
  fun γ => bind (x γ) fun v => ret ⟨i, v⟩

/-- Also matches a product, with all its components in the extended environment. -/
def matchValue (p : Term L V M Γ X) (body : Term L V M (Γ × X) Y) : Term L V M Γ Y :=
  fun γ => bind (p γ) fun x => body (γ, x)

def matchVariant (p : Term L V M Γ (Variant F))
    (branches : (i : Fin n) → Term L V M (Γ × F i) Y) : Term L V M Γ Y :=
  fun γ => bind (p γ) fun x => branches x.1 (γ, x.2)

/-- Fig. 4 defines let by matching a one-component tuple. -/
def letIn (p : Term L V M Γ X) (body : Term L V M (Γ × X) Y) : Term L V M Γ Y :=
  matchValue (tuple (F := fun _ : Fin 1 => X) (fun _ => p))
    (fun ctx => body (ctx.1, ctx.2 0))

def seq (p : Term L V M Γ X) (q : Term L V M Γ Y) : Term L V M Γ Y :=
  letIn p (fun ctx => q ctx.1)

def assign (l : Term L V M Γ L) (v : Term L V M Γ V) : Term L V M Γ Unit :=
  fun γ => bind (l γ) fun loc => bind (v γ) (store loc)

def modify [Countable V] (φ : (Fin n → V) → V → Option V)
    (l : Term L V M Γ L) (args : Term L V M Γ (Fin n → V)) : Term L V M Γ V :=
  fun γ => bind (l γ) fun loc => bind (args γ) fun vs => rmw loc (φ vs)

def fork (p : Term L V M Γ X) (q : Term L V M Γ Y) : Term L V M Γ (X × Y) :=
  fun γ => parallel (p γ) (q γ)

end Silmaril.Semantics.BrookesRA.Source

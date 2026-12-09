module

public import Std.Internal.Order.Basic

/-! # Verifier acceptance and finite inductive certificates -/

@[expose] public section

namespace Silmaril.Machine.BPF.Verifier

universe u v w
variable {P : Type u} {Q : Type v} {V : Type w}

/-- An extensional acceptance set. It need not admit an executable decision procedure. -/
abbrev Pred (P : Type u) := P → Prop

/-- The total Boolean interface of an executable verifier. -/
abbrev Checker (P : Type u) := P → Bool

def accepts (check : Checker P) : Pred P := fun p => check p = true

def Included (a b : Pred P) : Prop := ∀ p, a p → b p

def Sound (check : Checker P) (spec : Pred P) : Prop := Included (accepts check) spec

def Complete (check : Checker P) (spec : Pred P) : Prop := Included spec (accepts check)

/-- Preorder on implementations, which may differ even when they accept the same inputs. -/
def Below (run : V → Checker P) (v w : V) : Prop := Sound (run v) (accepts (run w))

/-- Union and intersection of an arbitrary collection of acceptance sets. -/
def union (family : Pred (Pred P)) : Pred P := fun p => ∃ a, family a ∧ a p

def intersection (family : Pred (Pred P)) : Pred P := fun p => ∀ a, family a → a p

def consensus (checks : List (Checker P)) : Checker P := fun p => checks.all (· p)

def alternatives (checks : List (Checker P)) : Checker P := fun p => checks.any (· p)

/-- Compose a partial translation with a checker. Translation failure rejects. -/
def translated (decode : P → Option Q) (check : Checker Q) : Checker P :=
  fun p => (decode p).any check

/-! ## Safety of arbitrary small-step systems -/

/-- `good` must rule out local faults, including any stuck states the client deems invalid. -/
structure System (S : Type u) where
  initial : S → Prop
  step : S → S → Prop
  good : S → Prop

variable {S : Type u} {A : Type v}

inductive Reach (sys : System S) : S → Prop where
  | start {s} : sys.initial s → Reach sys s
  | next {s t} : Reach sys s → sys.step s t → Reach sys t

/-- Every reachable state meets the local obligation, even on an infinite execution. -/
def Safe (sys : System S) : Prop := ∀ s, Reach sys s → sys.good s

/-- `none` fails verification. `some []` certifies a good state with no successors. -/
abbrev Transfer (A : Type v) := A → Option (List A)

/-- The implementation obligations for a transfer on abstract states. -/
structure Models (sys : System S) (covers : A → S → Prop)
    (entry : A) (transfer : Transfer A) : Prop where
  start : ∀ s, sys.initial s → covers entry s
  localStep : ∀ a s successors, covers a s → transfer a = some successors →
    sys.good s ∧ ∀ t, sys.step s t → ∃ b ∈ successors, covers b t

/-- Check every explicit successor against the certificate, including back edges. -/
def closedAt [DecidableEq A] (transfer : Transfer A) (cert : List A) (a : A) : Bool :=
  match transfer a with
  | none => false
  | some successors => successors.all fun b => decide (b ∈ cert)

def checkCert [DecidableEq A] (entry : A) (transfer : Transfer A) (cert : List A) : Bool :=
  decide (entry ∈ cert) && cert.all (closedAt transfer cert)

end Silmaril.Machine.BPF.Verifier

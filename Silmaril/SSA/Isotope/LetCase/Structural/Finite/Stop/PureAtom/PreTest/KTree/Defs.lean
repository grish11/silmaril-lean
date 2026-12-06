module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Defs

/-! # Tests keyed by symbolic atoms

A `KTree Γ A` is a test tree whose test **keys** are typed symbolic atom
expressions `e : Free Σ false Γ (base a₀)`: input slots, and atom-result leaf
projections of pure generator applications `g(v)` to symbolic values (nested
applications included). Its leaves are typed terms (test-free for user trees,
`TLeaves`).

- `test e L R` is `case test(e) of inl _ => L | inr _ => R`, where `e` is read
  as its term `e.term` (a projection of a generator call, or a slot);
- `prune e b T` resolves every test whose key is **syntactically** `e` to its
  branch `b`. Keys are compared as symbolic values (classically);
- `Avoid e T`: no test of `T` is keyed by `e`.

In a test model the test answers from the **code** of the key: in the code
model, a generator application's atom has the code `Code.app g (…)` of its
operand's code. Equal symbolic keys therefore share their answer at every
valuation; distinct symbolic keys have distinct codes at separated
valuations (`free_eval_injective`), which is what readback uses.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀

/-- Test trees keyed by symbolic atoms. -/
inductive KTree (G : Type) (gsrc : G → Ty α) (gtrg : G → PTy α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) (a₀ : α) : {n : Nat} → BoundCtx (Ty α) n → Ty α → Type where
  | leaf {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}
      {t : Tm Empty (TSig G gsrc gtrg K P src trg a₀) n}
      (d : Derivation (TSig G gsrc gtrg K P src trg a₀) Γ₀ Γ t A) :
      KTree G gsrc gtrg K P src trg a₀ Γ A
  | test {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}
      (e : Free (TSig G gsrc gtrg K P src trg a₀) false Γ (.base a₀))
      (L R : KTree G gsrc gtrg K P src trg a₀ Γ A) : KTree G gsrc gtrg K P src trg a₀ Γ A

local notation "KT" => KTree G gsrc gtrg K P src trg a₀

namespace KTree

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}

/-- The term of a tree. -/
def term : KT Γ A → Tm Empty Σ' n
  | .leaf (t := t) _ => t
  | .test e L R => .case (.op TSig.test e.term) L.term.lift R.term.lift

/-- The derivation of the term. -/
def termDer : (T : KT Γ A) → Derivation Σ' Γ₀ Γ T.term A
  | .leaf d => d
  | .test e L R => .case (.op (f := (TSig.test : Σ')) e.derivation)
      (L.termDer.lift (B := .unit)) (R.termDer.lift (B := .unit))

open Classical in
/-- Resolve every test keyed by `e` to its branch `b`. -/
noncomputable def prune (e : Free Σ' false Γ (.base a₀)) (b : Bool) : KT Γ A → KT Γ A
  | .leaf d => .leaf d
  | .test e' L R =>
    if e' = e then (if b then prune e b L else prune e b R)
    else .test e' (prune e b L) (prune e b R)

/-- Every leaf is syntactically test-free. -/
def TLeaves : KT Γ A → Prop
  | .leaf (t := t) _ => TFree t
  | .test _ L R => L.TLeaves ∧ R.TLeaves

/-- No test is keyed by `e`. -/
def Avoid (e : Free Σ' false Γ (.base a₀)) : KT Γ A → Prop
  | .leaf _ => True
  | .test e' L R => e' ≠ e ∧ L.Avoid e ∧ R.Avoid e

/-- The number of nodes. -/
def size : KT Γ A → Nat
  | .leaf _ => 1
  | .test _ L R => L.size + R.size + 1

end KTree

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

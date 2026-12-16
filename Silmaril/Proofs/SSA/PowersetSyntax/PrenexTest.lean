module

public import Silmaril.SSA.PowersetSyntax.PrenexDefs

/-!
# Two interpretations of the proof rules for the prenex obstruction

The only resources are empty and full. On the empty resource all
terms of the same sort are indistinguishable. On the full resource
equality compares their test values. A part of an empty resource is
empty, so the replacement rule remains valid. These interpretations
test *derivability*. They are not powerset models of the data types.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetSyntax.Proofs.PrenexTest

open PrenexExample

inductive Color | first | second | bad

variable {B : Base} {Δ Ξ : List B.lang.Kind} {a : B.lang.Kind} {b : Bool}

abbrev Space (b : Bool) : B.lang.Kind → Type
  | .inl _ => Unit
  | .inr .param => { _x : Unit // b = true }
  | .inr .ghost => Color

abbrev Env (b : Bool) (Δ : List B.lang.Kind) := ∀ {a}, Slot Δ a → Space b a

def extend (x : Space b a) (γ : Env b Δ) : Env b (a :: Δ)
  | _, .here => x
  | _, .next y => γ y

def term (γ : Env b Δ) : {a : B.lang.Kind} → Expr B.lang Δ a → Space b a
  | _, .var x => γ x
  | _, .value .. => ()
  | _, .call .first _ => .first
  | _, .call .fromParam _ => .second

def pull (σ : Sub B.lang Δ Ξ) (γ : Env b Ξ) : Env b Δ := fun x => term γ (σ x)

theorem term_sub (γ : Env b Ξ) (σ : Sub B.lang Δ Ξ) (t : Expr B.lang Δ a) :
    term γ (t.sub σ) = term (pull σ γ) t := by
  cases t with
  | var | value => rfl
  | call f _ => cases f <;> rfl

theorem term_up (γ : Env b Δ) (x : Space b a) {k} (t : Expr B.lang Δ k) :
    term (extend x γ) t.up = term γ t := term_sub _ _ _

private theorem lift_pull (γ : Env b Ξ) (σ : Sub B.lang Δ Ξ) (x : Space b a) :
    @pull B _ _ b σ.lift (extend x γ) = @extend B Δ a b x (pull σ γ) := by
  funext k y
  cases y with
  | here => rfl
  | next z => exact term_up γ x (σ z)

def times (U V : Bool → Prop) : Bool → Prop
  | false => U false ∧ V false
  | true => (U true ∧ V false) ∨ (U false ∧ V true)

def tag (b : Bool) : Predicate B [.inr .ghost] → Color
  | .entry => if b then .second else .first
  | .exit => .bad

def holds {Δ : List B.lang.Kind} (γ : Env b Δ) : Form B.lang Δ → Bool → Prop
  | .bot | .cell .. => fun _ => False
  | .top => fun _ => True
  | .emp => fun w => w = false
  | .eq e f => fun w => w = true → term γ e = term γ f
  | .atom .entry g => fun w => w = true ∧ term γ (g .here) = tag (B := B) b .entry
  | .atom .exit g => fun w => w = true ∧ term γ (g .here) = .bad
  | .bin .and U V => fun w => holds γ U w ∧ holds γ V w
  | .bin .or U V => fun w => holds γ U w ∨ holds γ V w
  | .bin .star U V => times (holds γ U) (holds γ V)
  | .bind .ex U => fun w => ∃ x, holds (extend x γ) U w
  | .bin .imp .. | .bin .wand .. | .bind .all .. => fun _ => False

end Silmaril.SSA.PowersetSyntax.Proofs.PrenexTest

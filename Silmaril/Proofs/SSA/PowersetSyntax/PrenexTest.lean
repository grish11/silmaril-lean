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

theorem holds_sub (U : Form B.lang Δ) (σ : Sub B.lang Δ Ξ) (γ : Env b Ξ) :
    holds γ (U.sub σ) = holds (pull σ γ) U := by
  induction U generalizing Ξ with
  | eq => simp only [Form.sub, holds, term_sub]
  | atom p _ => cases p <;> simp only [Form.sub, holds, term_sub]
  | bin op _ _ i j => cases op <;> simp only [Form.sub, holds, i, j]
  | bind q _ i => cases q <;> simp only [Form.sub, holds, i, lift_pull]
  | _ => rfl

theorem holds_up (U : Form B.lang Δ) (γ : Env b Δ) (x : Space b a) :
    holds (extend x γ) U.up = holds γ U := holds_sub _ _ _

theorem holds_inst (U : Form B.lang (a :: Δ)) (γ : Env b Δ) (e : Expr B.lang Δ a) :
    holds γ (U.inst e) = holds (extend (term γ e) γ) U := by
  rw [Form.inst, holds_sub]
  have h : @pull B _ _ b (Sub.cons e Expr.var) γ = @extend B Δ a b (term γ e) γ := by
    funext k x
    cases x <;> rfl
  rw [h]

/-- No formula, even a quantified frame, can distinguish environments
on the empty resource. -/
theorem empty_independent (U : Form B.lang Δ) (γ δ : Env b Δ) :
    holds γ U false → holds δ U false := by
  induction U with
  | eq => exact fun _ h => Bool.noConfusion h
  | atom p _ => cases p <;> exact fun h => Bool.noConfusion h.1
  | bin op _ _ i j =>
    cases op with
    | and | star => exact fun h => ⟨i _ _ h.1, j _ _ h.2⟩
    | or => exact fun h => h.elim (fun u => .inl (i _ _ u)) (fun v => .inr (j _ _ v))
    | imp | wand => exact id
  | bind q _ i =>
    cases q with
    | ex => exact fun ⟨x, h⟩ => ⟨x, i _ _ h⟩
    | all => exact id
  | _ => exact id

private theorem times_mono {U V F G : Bool → Prop} (h : ∀ w, U w → V w)
    (j : ∀ w, F w → G w) (w : Bool) : times U F w → times V G w := by
  cases w
  · exact fun ⟨u, f⟩ => ⟨h _ u, j _ f⟩
  · rintro (⟨u, f⟩ | ⟨u, f⟩)
    · exact .inl ⟨h _ u, j _ f⟩
    · exact .inr ⟨h _ u, j _ f⟩

private theorem times_assoc (U V F : Bool → Prop) (w : Bool) :
    times (times U V) F w → times U (times V F) w := by
  cases w
  · exact fun u => ⟨u.1.1, u.1.2, u.2⟩
  · rintro (⟨⟨u, v⟩ | ⟨u, v⟩, f⟩ | ⟨⟨u, v⟩, f⟩)
    · exact .inl ⟨u, v, f⟩
    · exact .inr ⟨u, .inl ⟨v, f⟩⟩
    · exact .inr ⟨u, .inr ⟨v, f⟩⟩

theorem left_exists {U V : Bool → Prop} {w : Bool} (s : times U V w) : ∃ z, U z := by
  cases w
  · exact ⟨_, s.1⟩
  · exact s.elim (fun h => ⟨_, h.1⟩) (fun h => ⟨_, h.1⟩)

/-- Two tests of every proof rule, even E3 replacement in arbitrary
formulas. Implication, wand and universal quantification have no
additional rules in the bare logic. -/
theorem entails {U V : Form B.lang Δ} (h : Entails (bare B.lang) U V) (γ : Env b Δ)
    (w : Bool) : holds γ U w → holds γ V w := by
  induction h generalizing w with
  | given h => exact h.elim
  | refl => exact id
  | trans _ _ i j => exact fun u => j γ w (i γ w u)
  | sub σ _ ih => rw [holds_sub, holds_sub]; exact ih _ _
  | bot => exact False.elim
  | top => exact fun _ => trivial
  | left => exact And.left
  | right => exact And.right
  | meet _ _ i j => exact fun u => ⟨i γ w u, j γ w u⟩
  | inl => exact Or.inl
  | inr => exact Or.inr
  | join _ _ i j => exact fun u => Or.elim u (i γ w) (j γ w)
  | exLeft _ ih =>
    rintro ⟨x, h⟩
    have k := ih (extend x γ) w h
    rw [holds_up] at k
    exact k
  | exRight _ ih =>
    have he : @extend B _ _ b (γ .here) (fun x => γ (.next x)) = @γ := by
      funext k x
      cases x <;> rfl
    rw [← he, holds_up]
    exact fun h => ih _ w ⟨_, h⟩
  | eqRefl => exact fun _ _ => rfl
  | replace e f U =>
    change (_ ∧ holds γ (U.inst e) w) → holds γ (U.inst f) w
    rw [holds_inst, holds_inst]
    rintro ⟨eq, h⟩
    cases w
    · exact empty_independent U _ _ h
    · rw [← eq rfl]; exact h
  | comm =>
    cases w
    · exact And.symm
    · exact fun h => h.elim (fun p => .inr p.symm) (fun p => .inl p.symm)
  | assoc => exact times_assoc _ _ _ w
  | unit =>
    cases w
    · exact And.left
    · exact fun u => u.elim And.left (fun h => Bool.noConfusion h.2)
  | unit' =>
    cases w
    · exact fun u => ⟨u, rfl⟩
    · exact fun u => .inl ⟨u, rfl⟩
  | star _ _ i j => exact times_mono (i γ) (j γ) w
  | starBot => exact fun u => (left_exists u).elim (fun _ h => h)
  | starJoin =>
    cases w
    · rintro ⟨u | v, f⟩
      · exact .inl ⟨u, f⟩
      · exact .inr ⟨v, f⟩
    · rintro (⟨u | v, f⟩ | ⟨u | v, f⟩)
      · exact .inl (.inl ⟨u, f⟩)
      · exact .inr (.inl ⟨v, f⟩)
      · exact .inl (.inr ⟨u, f⟩)
      · exact .inr (.inr ⟨v, f⟩)
  | @starEx _ a U F =>
    have up (x : Space b a) (z) (t : holds γ F z) : holds (extend x γ) F.up z := by
      rw [holds_up]; exact t
    cases w
    · rintro ⟨⟨x, u⟩, f⟩
      exact ⟨x, u, up x _ f⟩
    · rintro (⟨⟨x, u⟩, f⟩ | ⟨⟨x, u⟩, f⟩)
      · exact ⟨x, .inl ⟨u, up x _ f⟩⟩
      · exact ⟨x, .inr ⟨u, up x _ f⟩⟩
  | value => exact fun _ _ => Subsingleton.elim (α := Unit) _ _
  | cell => exact fun u => (left_exists u.1).elim (fun _ h => False.elim h)

end Silmaril.SSA.PowersetSyntax.Proofs.PrenexTest

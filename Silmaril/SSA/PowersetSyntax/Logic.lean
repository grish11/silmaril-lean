module

public import Silmaril.SSA.PowersetSyntax.Defs
import Silmaril.Proofs.SSA.PowersetSyntax.Substitution

/-!
# Finite entailment proofs

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions-powerset.md` §3.2.
The rules instantiate E1–E5 as schemas on formulas. Logical validity
in a chosen heap interpretation is not a premise. E3 includes the
stated nullary disjunction law. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetSyntax

open _root_.SSA

variable {S : Sig} {D : Language S} {Δ Ξ Ω : List D.Kind} {a b : D.Kind}

theorem Expr.sub_id (u : Expr D Δ a) : u.sub Expr.var = u := Proofs.expr_id u
theorem Expr.sub_sub (u : Expr D Δ a) (σ : Sub D Δ Ξ) (τ : Sub D Ξ Ω) :
    (u.sub σ).sub τ = u.sub (fun x => (σ x).sub τ) := Proofs.expr_comp u σ τ
theorem Expr.up_inst (u : Expr D Δ a) (e : Expr D Δ b) :
    u.up.sub (Sub.cons e Expr.var) = u := Proofs.expr_up_inst u e

theorem Form.sub_id (U : Form D Δ) : U.sub Expr.var = U := Proofs.form_id U
theorem Form.sub_sub (U : Form D Δ) (σ : Sub D Δ Ξ) (τ : Sub D Ξ Ω) :
    (U.sub σ).sub τ = U.sub (fun x => (σ x).sub τ) := Proofs.form_comp U σ τ
theorem Form.up_inst (U : Form D Δ) (e : Expr D Δ a) : U.up.inst e = U := Proofs.up_inst U e
theorem Form.up_lift (U : Form D Δ) (ρ : Rename Δ Ξ) :
    (U.up (a := a)).ren ρ.lift = (U.ren ρ).up := Proofs.up_lift U ρ
theorem Form.up_swap (U : Form D Δ) :
    ((U.up (a := b)).up (a := a)).ren Rename.swap = U.up.up := Proofs.up_swap U

/-- Optional additional entailments. A signature can supply further
pure equalities as entailments of equality from truth. -/
abbrev Sequents (D : Language S) := ∀ {Δ}, Form D Δ → Form D Δ → Prop

def bare (D : Language S) : Sequents D := fun _ _ => False

/-- A relation of pure value equations, e.g. §4.2 derivability including
a signature's additional axioms. The unextended case is `SSA.VEqv`. -/
abbrev ValueTheory (S : Sig) :=
  ∀ {Γ B}, Tm S .pure Γ B → Tm S .pure Γ B → Prop

/-- The E4 instances for a supplied theory of pure values. -/
inductive ValueSequents (D : Language S) (T : ValueTheory S) : Sequents D
  | of_eq {Δ Γ B} {v w : Tm S .pure Γ B}
      (args : ∀ {X}, Var Γ X → Expr D Δ (.inl X)) :
      T v w → ValueSequents D T .top (.eq (.pure v args) (.pure w args))

/-- The least relation closed under E1–E5 and the supplied sequents.
The converses of the distribution rules follow by monotonicity,
weakening and the lattice or adjunction rules. -/
inductive Entails (A : Sequents D) : {Δ : List D.Kind} → Form D Δ → Form D Δ → Prop
  | given {Δ : _} {U V : Form D Δ} : A U V → Entails A U V
  | refl {Δ : _} (U : Form D Δ) : Entails A U U
  | trans {Δ : _} {U V W : Form D Δ} : Entails A U V → Entails A V W → Entails A U W
  | sub {Δ Ξ : _} (σ : Sub D Δ Ξ) {U V} : Entails A U V → Entails A (U.sub σ) (V.sub σ)
  | bot {Δ : _} (U : Form D Δ) : Entails A .bot U
  | top {Δ : _} (U : Form D Δ) : Entails A U .top
  | left {Δ : _} (U V : Form D Δ) : Entails A (U.meet V) U
  | right {Δ : _} (U V : Form D Δ) : Entails A (U.meet V) V
  | meet {Δ : _} {U V W : Form D Δ} : Entails A U V → Entails A U W → Entails A U (V.meet W)
  | inl {Δ : _} (U V : Form D Δ) : Entails A U (U.join V)
  | inr {Δ : _} (U V : Form D Δ) : Entails A V (U.join V)
  | join {Δ : _} {U V W : Form D Δ} : Entails A U W → Entails A V W → Entails A (U.join V) W
  | exLeft {Δ a : _} {U : Form D (a :: Δ)} {V} : Entails A U V.up → Entails A U.ex V
  | exRight {Δ a : _} {U : Form D (a :: Δ)} {V} : Entails A U.ex V → Entails A U V.up
  | eqRefl {Δ a : _} (e : Expr D Δ a) : Entails A .top (.eq e e)
  | replace {Δ a : _} (e f : Expr D Δ a) (U : Form D (a :: Δ)) :
      Entails A ((Form.eq e f).meet (U.inst e)) (U.inst f)
  | comm {Δ : _} (U V : Form D Δ) : Entails A (U.star V) (V.star U)
  | assoc {Δ : _} (U V W : Form D Δ) : Entails A ((U.star V).star W) (U.star (V.star W))
  | unit {Δ : _} (U : Form D Δ) : Entails A (U.star .emp) U
  | unit' {Δ : _} (U : Form D Δ) : Entails A U (U.star .emp)
  | star {Δ : _} {U V F G : Form D Δ} : Entails A U V → Entails A F G → Entails A (U.star F) (V.star G)
  | starBot {Δ : _} (F : Form D Δ) : Entails A (Form.bot.star F) .bot
  | starJoin {Δ : _} (U V F : Form D Δ) :
      Entails A ((U.join V).star F) ((U.star F).join (V.star F))
  | starEx {Δ a : _} (U : Form D (a :: Δ)) (F : Form D Δ) :
      Entails A (U.ex.star F) (U.star F.up).ex
  | value {Δ : _} {Γ B} {v w : Tm S .pure Γ B}
      (args : ∀ {T}, Var Γ T → Expr D Δ (.inl T)) :
      VEqv v w → Entails A .top (.eq (.pure v args) (.pure w args))
  | cell {Δ : _} (l : Expr D Δ (.inl D.loc)) (v w : Expr D Δ (.inl D.val)) (F : Form D Δ) :
      Entails A (((Form.cell l v).star .top).meet ((Form.cell l w).star F))
        (((Form.eq v w).meet (.cell l w)).star F)

end Silmaril.SSA.PowersetSyntax

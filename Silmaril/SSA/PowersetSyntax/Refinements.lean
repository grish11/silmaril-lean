module

public import Silmaril.SSA.PowersetSyntax.Logic
import Silmaril.Proofs.SSA.PowersetSyntax.Connectives

/-!
# Refinement of the original label types

A formula for an arrow lives under its data binder. Record operations
act componentwise. The record positions are syntax, independent of
how many data values a model assigns to any type.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetSyntax

open _root_.SSA

variable {S : Sig} {D : Language S} {A : Sequents D} {Δ : List D.Kind} {a : D.Kind}

theorem Entails.ex_mono {P Q : Form D (a :: Δ)} (h : Entails A P Q) :
    Entails A P.ex Q.ex := .exLeft (h.trans (.exRight (.refl _)))

theorem Entails.ex_join (P Q : Form D (a :: Δ)) :
    Entails A (P.join Q).ex (P.ex.join Q.ex) := Proofs.ex_join P Q

theorem Entails.assoc_rev (P F G : Form D Δ) :
    Entails A (P.star (F.star G)) ((P.star F).star G) := Proofs.assoc_rev P F G

/-- A branch test can be passed to the owned part by equality
substitution. This statement need not hold for arbitrary assertions. -/
theorem Entails.frame_eq (P F : Form D Δ) (v w : Expr D Δ a) :
    Entails A ((P.star F).meet (.eq v w)) ((P.meet (.eq v w)).star F) :=
  Proofs.frame_eq P F v w

/-- An immutable program variable denotes the same logical variable
throughout the derivation. Fresh logical parameters need not be data. -/
structure Names (D : Language S) (Γ : Ctx S) (Δ : List D.Kind) where
  get : ∀ {B}, Var Γ B → Slot Δ (.inl B)

variable {Γ : Ctx S} {B : S.Ty} {L M : S.LTy}

def Names.up (ρ : Names D Γ Δ) : Names D Γ (a :: Δ) :=
  ⟨fun x => .next (ρ.get x)⟩

def Names.extend (ρ : Names D Γ Δ) : Names D (B :: Γ) (.inl B :: Δ) where
  get
    | .z => .here
    | .s x => .next (ρ.get x)

def Names.value (ρ : Names D Γ Δ) (v : Tm S .pure Γ B) : Expr D Δ (.inl B) :=
  .value v (fun x => .var (ρ.get x))

/-- A path to an arrow in a label record. The empty record has no paths. -/
inductive Path {β : Type} : LTy β → Type
  | arg {B : Ty β} : Path (.arr B)
  | left {L M : LTy β} : Path L → Path (.prod L M)
  | right {L M : LTy β} : Path M → Path (.prod L M)

def Path.input {β : Type} {L : LTy β} : Path L → Ty β
  | @Path.arg _ B => B
  | .left p | .right p => p.input

abbrev Label (D : Language S) (Δ : List D.Kind) (L : S.LTy) :=
  (p : Path L) → Form D (.inl p.input :: Δ)

def Label.pair (U : Label D Δ L) (V : Label D Δ M) : Label D Δ (.prod L M)
  | .left p => U p
  | .right p => V p

def Label.up (U : Label D Δ L) : Label D (a :: Δ) L :=
  fun p => (U p).ren (Rename.lift Slot.next)

abbrev Refine (D : Language S) (Δ : List D.Kind) : S.CTy → Type
  | .reg => Form D Δ
  | .lab L => Label D Δ L

/-- Implication on inputs. On label types this is reverse subtyping. -/
def Below (A : Sequents D) : (P : S.CTy) → Refine D Δ P → Refine D Δ P → Prop
  | .reg, U, V => Entails A U V
  | .lab _, U, V => ∀ p, Entails A (U p) (V p)

def join : (P : S.CTy) → Refine D Δ P → Refine D Δ P → Refine D Δ P
  | .reg, U, V => U.join V
  | .lab _, U, V => fun p => (U p).join (V p)

def frame : (P : S.CTy) → Refine D Δ P → Form D Δ → Refine D Δ P
  | .reg, U, F => U.star F
  | .lab _, U, F => fun p => (U p).star F.up

/-- Quantify the fresh parameter rather than the label argument. -/
def hide : (P : S.CTy) → Refine D (a :: Δ) P → Refine D Δ P
  | .reg, U => U.ex
  | .lab _, U => fun p => ((U p).ren Rename.swap).ex

end Silmaril.SSA.PowersetSyntax

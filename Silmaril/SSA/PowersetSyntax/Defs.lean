module

public import Silmaril.SSA.Krishnaswami.Lab.Eqv.Thms

/-!
# Syntax for the historical powerset assertion rules

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions-powerset.md` §§1–3.
See NOTICES/KrishnaswamiSSA. This is a new instantiation of the open
grammar. The program language is the original λ_lab. A logical context
can also contain variables which occur only in assertions.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetSyntax

open _root_.SSA

/-- Data sorts are always available. Additional sorted operations and
atomic predicates have finite arity. -/
structure Language (S : Sig) where
  Extra : Type
  loc : S.Ty
  val : S.Ty
  Func : List (S.Ty ⊕ Extra) → S.Ty ⊕ Extra → Type
  Atom : List (S.Ty ⊕ Extra) → Type

abbrev Language.Kind {S} (D : Language S) := S.Ty ⊕ D.Extra

/-- A variable in a finite, many-sorted logical context. -/
inductive Slot {α : Type} : List α → α → Type
  | here {a Δ} : Slot (a :: Δ) a
  | next {a b Δ} : Slot Δ a → Slot (b :: Δ) a

variable {S : Sig} {D : Language S} {Γ : Ctx S} {A : S.Ty}
    {Δ Ξ Ω : List D.Kind} {a b : D.Kind}

abbrev Rename (Δ Ξ : List D.Kind) := ∀ {a}, Slot Δ a → Slot Ξ a

def Rename.lift (ρ : Rename Δ Ξ) : Rename (a :: Δ) (a :: Ξ)
  | _, .here => .here
  | _, .next x => .next (ρ x)

def Rename.swap : Rename (a :: b :: Δ) (b :: a :: Δ)
  | _, .here => .next .here
  | _, .next .here => .here
  | _, .next (.next x) => .next (.next x)

/-- A pure expression with explicit arguments denotes substitution for
its program variables. Its argument positions are finite. -/
inductive Expr (D : Language S) (Δ : List D.Kind) : D.Kind → Type
  | var {a : D.Kind} : Slot Δ a → Expr D Δ a
  | value {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) (args : ∀ {B}, Var Γ B → Expr D Δ (.inl B)) :
      Expr D Δ (.inl A)
  | call {Ξ : List D.Kind} {a : D.Kind} (f : D.Func Ξ a) (args : ∀ {b}, Slot Ξ b → Expr D Δ b) : Expr D Δ a

/-- In particular a program variable *is* its argument, not a second
copy of the corresponding logical variable. -/
def Expr.pure (v : Tm S .pure Γ A) (args : ∀ {B}, Var Γ B → Expr D Δ (.inl B)) :
    Expr D Δ (.inl A) :=
  match v with
  | .var x => args x
  | _ => .value v args

abbrev Sub (D : Language S) (Δ Ξ : List D.Kind) := ∀ {a}, Slot Δ a → Expr D Ξ a

def Expr.sub {a : D.Kind} (σ : Sub D Δ Ξ) : Expr D Δ a → Expr D Ξ a
  | .var x => σ x
  | .value v f => .value v (fun x => (f x).sub σ)
  | .call v f => .call v (fun x => (f x).sub σ)

def Rename.sub (ρ : Rename Δ Ξ) : Sub D Δ Ξ := fun x => .var (ρ x)

def Expr.up (e : Expr D Δ a) : Expr D (b :: Δ) a := e.sub (Rename.sub Slot.next)

def Sub.lift (σ : Sub D Δ Ξ) : Sub D (a :: Δ) (a :: Ξ)
  | _, .here => .var .here
  | _, .next x => (σ x).up

def Sub.nil : Sub D [] Δ := fun x => nomatch x

def Sub.cons (e : Expr D Ξ a) (σ : Sub D Δ Ξ) : Sub D (a :: Δ) Ξ
  | _, .here => e
  | _, .next x => σ x

inductive Bin where
  | and | or | imp | star | wand

inductive Quant where
  | ex | all

inductive Form (D : Language S) : List D.Kind → Type
  | bot {Δ : List D.Kind} : Form D Δ
  | top {Δ : List D.Kind} : Form D Δ
  | emp {Δ : List D.Kind} : Form D Δ
  | cell {Δ : List D.Kind} : Expr D Δ (.inl D.loc) → Expr D Δ (.inl D.val) → Form D Δ
  | eq {Δ : List D.Kind} {a : D.Kind} : Expr D Δ a → Expr D Δ a → Form D Δ
  | atom {Δ Ξ : List D.Kind} (p : D.Atom Ξ) (args : Sub D Ξ Δ) : Form D Δ
  | bin {Δ : List D.Kind} : Bin → Form D Δ → Form D Δ → Form D Δ
  | bind {Δ : List D.Kind} {a : D.Kind} : Quant → Form D (a :: Δ) → Form D Δ

namespace Form

abbrev star (U F : Form D Δ) := bin .star U F
abbrev meet (U V : Form D Δ) := bin .and U V
abbrev join (U V : Form D Δ) := bin .or U V
abbrev ex (U : Form D (a :: Δ)) := bind .ex U

def sub {Δ Ξ : List D.Kind} (σ : Sub D Δ Ξ) : Form D Δ → Form D Ξ
  | .bot => .bot
  | .top => .top
  | .emp => .emp
  | .cell l v => .cell (l.sub σ) (v.sub σ)
  | .eq e f => .eq (e.sub σ) (f.sub σ)
  | .atom p f => .atom p (fun x => (f x).sub σ)
  | .bin op U V => .bin op (U.sub σ) (V.sub σ)
  | .bind q U => .bind q (U.sub σ.lift)

def ren (ρ : Rename Δ Ξ) (U : Form D Δ) : Form D Ξ := U.sub ρ.sub
def up (U : Form D Δ) : Form D (a :: Δ) := U.ren Slot.next
def inst (e : Expr D Δ a) (U : Form D (a :: Δ)) : Form D Δ := U.sub (Sub.cons e Expr.var)

end Form
end Silmaril.SSA.PowersetSyntax

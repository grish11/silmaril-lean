module

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Iter/Syntax.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

/-!
# λ_iter: intrinsically typed syntax (notes §1.1, §1.2)

Terms are indexed by an effect, a context and a type, so a term is its own typing derivation
for the judgement `Γ ⊢_ε a : A`.  Variables are de Bruijn indices, typed by the context.

Contexts are lists with the most recently bound variable at the head.
-/

namespace SSA

/-- Types of λ_iter over base types `B`. -/
inductive Ty (B : Type) : Type
  | base : B → Ty B
  | unit : Ty B
  | prod : Ty B → Ty B → Ty B
  | zero : Ty B
  | sum : Ty B → Ty B → Ty B

/-- A signature: base types, pure instructions and effectful instructions.

An instruction `f` of the notes with `eff(f) = ⊥` is a `POp`; one with `eff(f) = ⊤` is an `EOp`. -/
structure Sig where
  Base : Type
  POp : Type
  EOp : Type
  psrc : POp → Ty Base
  ptrg : POp → Ty Base
  esrc : EOp → Ty Base
  etrg : EOp → Ty Base

/-- Effects: `pure` is `⊥` and `imp` is `⊤`. -/
inductive Eff : Type
  | pure
  | imp

variable {S : Sig}

/-- Types over the base types of `S`. -/
abbrev Sig.Ty (S : Sig) := SSA.Ty S.Base

/-- Contexts.  The head of the list is the most recently bound variable. -/
abbrev Ctx (S : Sig) := List S.Ty

/-- `Var Γ A`: a de Bruijn index into `Γ` at a position holding `A`. -/
inductive Var : Ctx S → S.Ty → Type
  | z {Γ : Ctx S} {A : S.Ty} : Var (A :: Γ) A
  | s {Γ : Ctx S} {A B : S.Ty} : Var Γ A → Var (B :: Γ) A

/-- `Tm S ε Γ A` is the set of derivations of `Γ ⊢_ε a : A`.

Subsumption `⊢_⊥ ⟹ ⊢_⊤` is the function `Tm.up`.  A loop and an effectful instruction exist
only at effect `imp`. -/
inductive Tm (S : Sig) : Eff → Ctx S → S.Ty → Type
  | var {ε : Eff} {Γ : Ctx S} {A : S.Ty} : Var Γ A → Tm S ε Γ A
  | pop {ε : Eff} {Γ : Ctx S} (p : S.POp) : Tm S ε Γ (S.psrc p) → Tm S ε Γ (S.ptrg p)
  | eop {Γ : Ctx S} (f : S.EOp) : Tm S .imp Γ (S.esrc f) → Tm S .imp Γ (S.etrg f)
  | let_ {ε : Eff} {Γ : Ctx S} {A B : S.Ty} : Tm S ε Γ A → Tm S ε (A :: Γ) B → Tm S ε Γ B
  | unit {ε : Eff} {Γ : Ctx S} : Tm S ε Γ .unit
  | pair {ε : Eff} {Γ : Ctx S} {A B : S.Ty} : Tm S ε Γ A → Tm S ε Γ B → Tm S ε Γ (.prod A B)
  | letpair {ε : Eff} {Γ : Ctx S} {A B C : S.Ty} :
      Tm S ε Γ (.prod A B) → Tm S ε (B :: A :: Γ) C → Tm S ε Γ C
  | inl {ε : Eff} {Γ : Ctx S} {A B : S.Ty} : Tm S ε Γ A → Tm S ε Γ (.sum A B)
  | inr {ε : Eff} {Γ : Ctx S} {A B : S.Ty} : Tm S ε Γ B → Tm S ε Γ (.sum A B)
  | case {ε : Eff} {Γ : Ctx S} {A B C : S.Ty} :
      Tm S ε Γ (.sum A B) → Tm S ε (A :: Γ) C → Tm S ε (B :: Γ) C → Tm S ε Γ C
  | abort {ε : Eff} {Γ : Ctx S} {A : S.Ty} : Tm S ε Γ .zero → Tm S ε Γ A
  | iter {Γ : Ctx S} {A B : S.Ty} :
      Tm S .imp Γ A → Tm S .imp (A :: Γ) (.sum B A) → Tm S .imp Γ B

/-! ## Renaming -/

/-- A renaming from `Γ` to `Δ` sends each variable of `Γ` to a variable of `Δ`. -/
def Ren (Γ Δ : Ctx S) : Type := ∀ ⦃A : S.Ty⦄, Var Γ A → Var Δ A

/-- The identity renaming. -/
def Ren.id (Γ : Ctx S) : Ren Γ Γ := fun _ x => x

/-- Weakening by one variable. -/
def Ren.wk {Γ : Ctx S} {A : S.Ty} : Ren Γ (A :: Γ) := fun _ x => .s x

/-- Composition of renamings, in diagram order. -/
def Ren.comp {Γ Δ Θ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) : Ren Γ Θ := fun _ x => ρ' (ρ x)

/-- Extend a renaming under a binder. -/
def Ren.lift {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) : Ren (A :: Γ) (A :: Δ)
  | _, .z => .z
  | _, .s x => .s (ρ x)

/-- Apply a renaming to a term. -/
def Tm.ren {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) : Tm S ε Γ A → Tm S ε Δ A
  | .var x => .var (ρ x)
  | .pop p a => .pop p (a.ren ρ)
  | .eop f a => .eop f (a.ren ρ)
  | .let_ a b => .let_ (a.ren ρ) (b.ren ρ.lift)
  | .unit => .unit
  | .pair a b => .pair (a.ren ρ) (b.ren ρ)
  | .letpair a c => .letpair (a.ren ρ) (c.ren ρ.lift.lift)
  | .inl a => .inl (a.ren ρ)
  | .inr a => .inr (a.ren ρ)
  | .case a b c => .case (a.ren ρ) (b.ren ρ.lift) (c.ren ρ.lift)
  | .abort a => .abort (a.ren ρ)
  | .iter a b => .iter (a.ren ρ) (b.ren ρ.lift)

/-- Weaken a term by one variable. -/
abbrev Tm.wk {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (a : Tm S ε Γ A) : Tm S ε (B :: Γ) A :=
  a.ren Ren.wk

/-- Weaken a term by one variable, under one binder. -/
abbrev Tm.wk₁ {ε : Eff} {Γ : Ctx S} {A B C : S.Ty} (a : Tm S ε (B :: Γ) A) :
    Tm S ε (B :: C :: Γ) A :=
  a.ren Ren.wk.lift

/-- Weaken a term by two variables, under one binder. -/
abbrev Tm.wk₁₂ {ε : Eff} {Γ : Ctx S} {A B C D : S.Ty} (a : Tm S ε (B :: Γ) A) :
    Tm S ε (B :: C :: D :: Γ) A :=
  a.ren (Ren.wk.comp Ren.wk).lift

/-! ## Subsumption -/

/-- Subsumption: a pure term is a term at any effect. -/
def Tm.up {Γ : Ctx S} {A : S.Ty} {ε : Eff} : Tm S .pure Γ A → Tm S ε Γ A
  | .var x => .var x
  | .pop p a => .pop p a.up
  | .let_ a b => .let_ a.up b.up
  | .unit => .unit
  | .pair a b => .pair a.up b.up
  | .letpair a c => .letpair a.up c.up
  | .inl a => .inl a.up
  | .inr a => .inr a.up
  | .case a b c => .case a.up b.up c.up
  | .abort a => .abort a.up

/-! ## Substitution of pure terms -/

/-- A pure substitution from `Γ` to `Δ` sends each variable of `Γ` to a pure term over `Δ`.

(The notes write the contexts the other way round: this is "a substitution from `Δ` to `Γ`".) -/
def Subst (Γ Δ : Ctx S) : Type := ∀ ⦃A : S.Ty⦄, Var Γ A → Tm S .pure Δ A

/-- The identity substitution. -/
def Subst.id (Γ : Ctx S) : Subst Γ Γ := fun _ x => .var x

/-- Weakening as a substitution. -/
def Subst.wk {Γ : Ctx S} {A : S.Ty} : Subst Γ (A :: Γ) := fun _ x => .var (.s x)

/-- Extend a substitution by a term for the newest variable. -/
def Subst.cons {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) : Subst (A :: Γ) Δ
  | _, .z => v
  | _, .s x => σ x

/-- Extend a substitution under a binder. -/
def Subst.lift {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) : Subst (A :: Γ) (A :: Δ)
  | _, .z => .var .z
  | _, .s x => (σ x).wk

/-- Apply a pure substitution to a term. -/
def Tm.subst {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) : Tm S ε Γ A → Tm S ε Δ A
  | .var x => (σ x).up
  | .pop p a => .pop p (a.subst σ)
  | .eop f a => .eop f (a.subst σ)
  | .let_ a b => .let_ (a.subst σ) (b.subst σ.lift)
  | .unit => .unit
  | .pair a b => .pair (a.subst σ) (b.subst σ)
  | .letpair a c => .letpair (a.subst σ) (c.subst σ.lift.lift)
  | .inl a => .inl (a.subst σ)
  | .inr a => .inr (a.subst σ)
  | .case a b c => .case (a.subst σ) (b.subst σ.lift) (c.subst σ.lift)
  | .abort a => .abort (a.subst σ)
  | .iter a b => .iter (a.subst σ) (b.subst σ.lift)

/-- `[v/x]b`: substitute a pure term for the newest variable. -/
abbrev Tm.subst₁ {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (b : Tm S ε (A :: Γ) B)
    (v : Tm S .pure Γ A) : Tm S ε Γ B :=
  b.subst ((Subst.id Γ).cons v)

/-- `[h/x']b'` where `h` lives over `Γ, x : A` and `b'` over `Γ, x' : A'`: replace the newest
variable by a term that mentions a new newest variable. -/
abbrev Tm.substTop {ε : Eff} {Γ : Ctx S} {A A' B : S.Ty} (b' : Tm S ε (A' :: Γ) B)
    (h : Tm S .pure (A :: Γ) A') : Tm S ε (A :: Γ) B :=
  b'.subst (Subst.wk.cons h)

/-- Weakening by two variables, as a substitution. -/
def Subst.wk₂ {Γ : Ctx S} {A B : S.Ty} : Subst Γ (B :: A :: Γ) := fun _ x => .var (.s (.s x))

/-- `[(x, y)/w]`: replace the newest variable, of product type, by the pair of two new
variables. -/
def Subst.pair {Γ : Ctx S} {A B : S.Ty} : Subst (.prod A B :: Γ) (B :: A :: Γ) :=
  Subst.wk₂.cons (.pair (.var (.s .z)) (.var .z))

/-- `[v/x, w/y]`: substitute for the two newest variables. -/
abbrev Tm.subst₂ {ε : Eff} {Γ : Ctx S} {A B C : S.Ty} (e : Tm S ε (B :: A :: Γ) C)
    (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) : Tm S ε Γ C :=
  e.subst (((Subst.id Γ).cons v).cons w)

end SSA

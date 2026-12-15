module

public import Silmaril.SSA.Krishnaswami.Iter.Syntax.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/Syntax.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

/-!
# EEC†: intrinsically typed syntax (notes §2.1–§2.3)

Two judgements, values `Γ ⊢ v : A` and computations `Γ | Δ ⊢ t : P`, are two mutually defined
families `Val S Γ A` and `Cmp S Γ Δ P`.  A stoup `Δ` is `none` (the notes' `−`) or `some P` (the
notes' `z : P`).  The stoup variable needs no name: there is at most one.

`U P` is the abbreviation `I ⊸ P`, with `thunk` and `force` derived (notes §2.3, proofs 0.1).

Instructions take and return data types, embedded in the value types by `ofTy`.
-/

namespace SSA

namespace EEC

/-! ## Types -/

mutual
/-- Value types. -/
inductive VTy (B : Type) : Type
  | base : B → VTy B
  | unit : VTy B
  | prod : VTy B → VTy B → VTy B
  | zero : VTy B
  | sum : VTy B → VTy B → VTy B
  /-- `P ⊸ Q` -/
  | lolli : CTy B → CTy B → VTy B
/-- Computation types. -/
inductive CTy (B : Type) : Type
  /-- the answer type `R` -/
  | ans : CTy B
  /-- the unit `I` -/
  | one : CTy B
  /-- `F A ⊗ P` -/
  | tensor : VTy B → CTy B → CTy B
  /-- `A ⇒ P` -/
  | arr : VTy B → CTy B → CTy B
  /-- `P & Q` -/
  | with_ : CTy B → CTy B → CTy B
  | top : CTy B
  /-- `P ⊕ Q` -/
  | oplus : CTy B → CTy B → CTy B
  /-- `∅` -/
  | empty : CTy B
end

/-- `F A := F A ⊗ I`. -/
abbrev CTy.F {B : Type} (A : VTy B) : CTy B := .tensor A .one

/-- `U P := I ⊸ P`. -/
abbrev VTy.U {B : Type} (P : CTy B) : VTy B := .lolli .one P

/-- Data types are value types. -/
@[reducible]
def ofTy {B : Type} : Ty B → VTy B
  | .base b => .base b
  | .unit => .unit
  | .prod A A' => .prod (ofTy A) (ofTy A')
  | .zero => .zero
  | .sum A A' => .sum (ofTy A) (ofTy A')

/-- Returner types `S ::= F A | S ⊕ S | ∅`. -/
inductive RTy (B : Type) : Type
  | ret : VTy B → RTy B
  | oplus : RTy B → RTy B → RTy B
  | empty : RTy B

/-- A returner type as a computation type. -/
@[reducible]
def RTy.toC {B : Type} : RTy B → CTy B
  | .ret A => .F A
  | .oplus S S' => .oplus S.toC S'.toC
  | .empty => .empty

/-- `|S|`: the value type of results of a returner type. -/
@[reducible]
def RTy.car {B : Type} : RTy B → VTy B
  | .ret A => A
  | .oplus S S' => .sum S.car S'.car
  | .empty => .zero

/-- Label types `L ::= A ⇒ R | L & M | ⊤`. -/
inductive LTy (B : Type) : Type
  | arr : VTy B → LTy B
  | with_ : LTy B → LTy B → LTy B
  | top : LTy B

/-- A label type as a computation type. -/
@[reducible]
def LTy.toC {B : Type} : LTy B → CTy B
  | .arr A => .arr A .ans
  | .with_ L M => .with_ L.toC M.toC
  | .top => .top

/-- `|L|`: the value type of arguments of a label type. -/
@[reducible]
def LTy.car {B : Type} : LTy B → VTy B
  | .arr A => A
  | .with_ L M => .sum L.car M.car
  | .top => .zero

/-! ## Contexts and variables -/

/-- Value contexts; the head is the most recently bound variable. -/
abbrev Ctx (S : Sig) := List (VTy S.Base)

/-- Stoups: `none` is the empty stoup `−`, `some P` is `z : P`. -/
abbrev Stoup (S : Sig) := Option (CTy S.Base)

variable {S : Sig}

/-- De Bruijn indices. -/
inductive Var : Ctx S → VTy S.Base → Type
  | z {Γ : Ctx S} {A : VTy S.Base} : Var (A :: Γ) A
  | s {Γ : Ctx S} {A B : VTy S.Base} : Var Γ A → Var (B :: Γ) A

/-! ## Terms -/

mutual
/-- Values: derivations of `Γ ⊢ v : A`. -/
inductive Val (S : Sig) : Ctx S → VTy S.Base → Type
  | var {Γ : Ctx S} {A : VTy S.Base} : Var Γ A → Val S Γ A
  | unit {Γ : Ctx S} : Val S Γ .unit
  | pair {Γ : Ctx S} {A B : VTy S.Base} : Val S Γ A → Val S Γ B → Val S Γ (.prod A B)
  | pop {Γ : Ctx S} (p : S.POp) : Val S Γ (ofTy (S.psrc p)) → Val S Γ (ofTy (S.ptrg p))
  | inl {Γ : Ctx S} {A B : VTy S.Base} : Val S Γ A → Val S Γ (.sum A B)
  | inr {Γ : Ctx S} {A B : VTy S.Base} : Val S Γ B → Val S Γ (.sum A B)
  /-- `λ°z. t` -/
  | llam {Γ : Ctx S} {P Q : CTy S.Base} : Cmp S Γ (some P) Q → Val S Γ (.lolli P Q)
  | let_ {Γ : Ctx S} {A C : VTy S.Base} : Val S Γ A → Val S (A :: Γ) C → Val S Γ C
  | letpair {Γ : Ctx S} {A B C : VTy S.Base} :
      Val S Γ (.prod A B) → Val S (B :: A :: Γ) C → Val S Γ C
  | case {Γ : Ctx S} {A B C : VTy S.Base} :
      Val S Γ (.sum A B) → Val S (A :: Γ) C → Val S (B :: Γ) C → Val S Γ C
  | abort {Γ : Ctx S} {C : VTy S.Base} : Val S Γ .zero → Val S Γ C
/-- Computations: derivations of `Γ | Δ ⊢ t : P`. -/
inductive Cmp (S : Sig) : Ctx S → Stoup S → CTy S.Base → Type
  | let_ {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : CTy S.Base} :
      Val S Γ A → Cmp S (A :: Γ) Δ P → Cmp S Γ Δ P
  | letpair {Γ : Ctx S} {Δ : Stoup S} {A B : VTy S.Base} {P : CTy S.Base} :
      Val S Γ (.prod A B) → Cmp S (B :: A :: Γ) Δ P → Cmp S Γ Δ P
  | case {Γ : Ctx S} {Δ : Stoup S} {A B : VTy S.Base} {P : CTy S.Base} :
      Val S Γ (.sum A B) → Cmp S (A :: Γ) Δ P → Cmp S (B :: Γ) Δ P → Cmp S Γ Δ P
  | abort {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} : Val S Γ .zero → Cmp S Γ Δ P
  /-- the stoup variable -/
  | stoup {Γ : Ctx S} {P : CTy S.Base} : Cmp S Γ (some P) P
  /-- `v[t]` -/
  | lapp {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} :
      Val S Γ (.lolli P Q) → Cmp S Γ Δ P → Cmp S Γ Δ Q
  /-- `let z = t; u` -/
  | slet {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} :
      Cmp S Γ Δ P → Cmp S Γ (some P) Q → Cmp S Γ Δ Q
  /-- `∗` -/
  | star {Γ : Ctx S} : Cmp S Γ none .one
  /-- `let ∗ = t; u` -/
  | letstar {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} :
      Cmp S Γ Δ .one → Cmp S Γ none P → Cmp S Γ Δ P
  /-- `F v ⊗ t` -/
  | tens {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : CTy S.Base} :
      Val S Γ A → Cmp S Γ Δ P → Cmp S Γ Δ (.tensor A P)
  /-- `let F x ⊗ z = t; u` -/
  | lettens {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P Q : CTy S.Base} :
      Cmp S Γ Δ (.tensor A P) → Cmp S (A :: Γ) (some P) Q → Cmp S Γ Δ Q
  | lam {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : CTy S.Base} :
      Cmp S (A :: Γ) Δ P → Cmp S Γ Δ (.arr A P)
  | app {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : CTy S.Base} :
      Cmp S Γ Δ (.arr A P) → Val S Γ A → Cmp S Γ Δ P
  | pair {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} :
      Cmp S Γ Δ P → Cmp S Γ Δ Q → Cmp S Γ Δ (.with_ P Q)
  | fst {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} : Cmp S Γ Δ (.with_ P Q) → Cmp S Γ Δ P
  | snd {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} : Cmp S Γ Δ (.with_ P Q) → Cmp S Γ Δ Q
  | top {Γ : Ctx S} {Δ : Stoup S} : Cmp S Γ Δ .top
  | inl {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} : Cmp S Γ Δ P → Cmp S Γ Δ (.oplus P Q)
  | inr {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} : Cmp S Γ Δ Q → Cmp S Γ Δ (.oplus P Q)
  /-- `match t {inl z₁. u₁; inr z₂. u₂}` -/
  | match_ {Γ : Ctx S} {Δ : Stoup S} {P Q Q' : CTy S.Base} :
      Cmp S Γ Δ (.oplus P Q) → Cmp S Γ (some P) Q' → Cmp S Γ (some Q) Q' → Cmp S Γ Δ Q'
  | absurd {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} : Cmp S Γ Δ .empty → Cmp S Γ Δ P
  /-- `f(v)` -/
  | opd {Γ : Ctx S} (f : S.EOp) : Val S Γ (ofTy (S.esrc f)) → Cmp S Γ none (.F (ofTy (S.etrg f)))
  /-- `f(v; t)` -/
  | opl {Γ : Ctx S} {Δ : Stoup S} (f : S.EOp) :
      Val S Γ (ofTy (S.esrc f)) → Cmp S Γ Δ (.arr (ofTy (S.etrg f)) .ans) → Cmp S Γ Δ .ans
  /-- `iter s (z. t)`, at returner types -/
  | iter {Γ : Ctx S} {Δ : Stoup S} {S₁ S₂ : RTy S.Base} :
      Cmp S Γ Δ S₁.toC → Cmp S Γ (some S₁.toC) (.oplus S₂.toC S₁.toC) → Cmp S Γ Δ S₂.toC
  /-- `fix s (k. t)`, at label types -/
  | fix {Γ : Ctx S} {Δ : Stoup S} {L M : LTy S.Base} :
      Cmp S Γ Δ L.toC → Cmp S Γ (some (.with_ L.toC M.toC)) M.toC → Cmp S Γ Δ M.toC
end

/-- `thunk t := λ°z. let ∗ = z; t`. -/
abbrev Val.thunk {Γ : Ctx S} {P : CTy S.Base} (t : Cmp S Γ none P) : Val S Γ (.U P) :=
  .llam (.letstar .stoup t)

/-- `force v := v[∗]`. -/
abbrev Cmp.force {Γ : Ctx S} {P : CTy S.Base} (v : Val S Γ (.U P)) : Cmp S Γ none P :=
  .lapp v .star

/-! ## Renaming -/

/-- A renaming from `Γ` to `Γ'`. -/
def Ren (Γ Γ' : Ctx S) : Type := ∀ ⦃A : VTy S.Base⦄, Var Γ A → Var Γ' A

def Ren.id (Γ : Ctx S) : Ren Γ Γ := fun _ x => x

def Ren.wk {Γ : Ctx S} {A : VTy S.Base} : Ren Γ (A :: Γ) := fun _ x => .s x

def Ren.comp {Γ Γ' Γ'' : Ctx S} (ρ : Ren Γ Γ') (ρ' : Ren Γ' Γ'') : Ren Γ Γ'' :=
  fun _ x => ρ' (ρ x)

def Ren.lift {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ') : Ren (A :: Γ) (A :: Γ')
  | _, .z => .z
  | _, .s x => .s (ρ x)

mutual
/-- Apply a renaming to a value. -/
def Val.ren {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ') : Val S Γ A → Val S Γ' A
  | .var x => .var (ρ x)
  | .unit => .unit
  | .pair v w => .pair (v.ren ρ) (w.ren ρ)
  | .pop p v => .pop p (v.ren ρ)
  | .inl v => .inl (v.ren ρ)
  | .inr v => .inr (v.ren ρ)
  | .llam t => .llam (t.ren ρ)
  | .let_ v w => .let_ (v.ren ρ) (w.ren ρ.lift)
  | .letpair v w => .letpair (v.ren ρ) (w.ren ρ.lift.lift)
  | .case v w w' => .case (v.ren ρ) (w.ren ρ.lift) (w'.ren ρ.lift)
  | .abort v => .abort (v.ren ρ)
/-- Apply a renaming to a computation. -/
def Cmp.ren {Γ Γ' : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (ρ : Ren Γ Γ') :
    Cmp S Γ Δ P → Cmp S Γ' Δ P
  | .let_ v t => .let_ (v.ren ρ) (t.ren ρ.lift)
  | .letpair v t => .letpair (v.ren ρ) (t.ren ρ.lift.lift)
  | .case v t u => .case (v.ren ρ) (t.ren ρ.lift) (u.ren ρ.lift)
  | .abort v => .abort (v.ren ρ)
  | .stoup => .stoup
  | .lapp v t => .lapp (v.ren ρ) (t.ren ρ)
  | .slet t u => .slet (t.ren ρ) (u.ren ρ)
  | .star => .star
  | .letstar t u => .letstar (t.ren ρ) (u.ren ρ)
  | .tens v t => .tens (v.ren ρ) (t.ren ρ)
  | .lettens t u => .lettens (t.ren ρ) (u.ren ρ.lift)
  | .lam t => .lam (t.ren ρ.lift)
  | .app t v => .app (t.ren ρ) (v.ren ρ)
  | .pair t u => .pair (t.ren ρ) (u.ren ρ)
  | .fst t => .fst (t.ren ρ)
  | .snd t => .snd (t.ren ρ)
  | .top => .top
  | .inl t => .inl (t.ren ρ)
  | .inr t => .inr (t.ren ρ)
  | .match_ t u u' => .match_ (t.ren ρ) (u.ren ρ) (u'.ren ρ)
  | .absurd t => .absurd (t.ren ρ)
  | .opd f v => .opd f (v.ren ρ)
  | .opl f v t => .opl f (v.ren ρ) (t.ren ρ)
  | .iter s t => .iter (s.ren ρ) (t.ren ρ)
  | .fix s t => .fix (s.ren ρ) (t.ren ρ)
end

abbrev Val.wk {Γ : Ctx S} {A B : VTy S.Base} (v : Val S Γ A) : Val S (B :: Γ) A := v.ren Ren.wk

abbrev Cmp.wk {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {B : VTy S.Base} (t : Cmp S Γ Δ P) :
    Cmp S (B :: Γ) Δ P := t.ren Ren.wk

/-- Weaken by one variable, under one binder. -/
abbrev Val.wk₁ {Γ : Ctx S} {A B C : VTy S.Base} (v : Val S (B :: Γ) A) :
    Val S (B :: C :: Γ) A := v.ren Ren.wk.lift

abbrev Cmp.wk₁ {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {B C : VTy S.Base}
    (t : Cmp S (B :: Γ) Δ P) : Cmp S (B :: C :: Γ) Δ P := t.ren Ren.wk.lift

/-- Weaken by two variables, under one binder. -/
abbrev Val.wk₁₂ {Γ : Ctx S} {A B C D : VTy S.Base} (v : Val S (B :: Γ) A) :
    Val S (B :: C :: D :: Γ) A := v.ren (Ren.wk.comp Ren.wk).lift

abbrev Cmp.wk₁₂ {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {B C D : VTy S.Base}
    (t : Cmp S (B :: Γ) Δ P) : Cmp S (B :: C :: D :: Γ) Δ P := t.ren (Ren.wk.comp Ren.wk).lift

/-! ## Substitution of values -/

/-- A substitution from `Γ` to `Γ'` sends each variable of `Γ` to a value over `Γ'`. -/
def Subst (Γ Γ' : Ctx S) : Type := ∀ ⦃A : VTy S.Base⦄, Var Γ A → Val S Γ' A

def Subst.id (Γ : Ctx S) : Subst Γ Γ := fun _ x => .var x

def Subst.wk {Γ : Ctx S} {A : VTy S.Base} : Subst Γ (A :: Γ) := fun _ x => .var (.s x)

/-- Extend a substitution by a value for the newest variable. -/
def Subst.cons {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ') (v : Val S Γ' A) :
    Subst (A :: Γ) Γ'
  | _, .z => v
  | _, .s x => σ x

def Subst.lift {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ') : Subst (A :: Γ) (A :: Γ')
  | _, .z => .var .z
  | _, .s x => (σ x).wk

mutual
/-- Apply a substitution to a value. -/
def Val.subst {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ') : Val S Γ A → Val S Γ' A
  | .var x => σ x
  | .unit => .unit
  | .pair v w => .pair (v.subst σ) (w.subst σ)
  | .pop p v => .pop p (v.subst σ)
  | .inl v => .inl (v.subst σ)
  | .inr v => .inr (v.subst σ)
  | .llam t => .llam (t.subst σ)
  | .let_ v w => .let_ (v.subst σ) (w.subst σ.lift)
  | .letpair v w => .letpair (v.subst σ) (w.subst σ.lift.lift)
  | .case v w w' => .case (v.subst σ) (w.subst σ.lift) (w'.subst σ.lift)
  | .abort v => .abort (v.subst σ)
/-- Apply a substitution to a computation. -/
def Cmp.subst {Γ Γ' : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (σ : Subst Γ Γ') :
    Cmp S Γ Δ P → Cmp S Γ' Δ P
  | .let_ v t => .let_ (v.subst σ) (t.subst σ.lift)
  | .letpair v t => .letpair (v.subst σ) (t.subst σ.lift.lift)
  | .case v t u => .case (v.subst σ) (t.subst σ.lift) (u.subst σ.lift)
  | .abort v => .abort (v.subst σ)
  | .stoup => .stoup
  | .lapp v t => .lapp (v.subst σ) (t.subst σ)
  | .slet t u => .slet (t.subst σ) (u.subst σ)
  | .star => .star
  | .letstar t u => .letstar (t.subst σ) (u.subst σ)
  | .tens v t => .tens (v.subst σ) (t.subst σ)
  | .lettens t u => .lettens (t.subst σ) (u.subst σ.lift)
  | .lam t => .lam (t.subst σ.lift)
  | .app t v => .app (t.subst σ) (v.subst σ)
  | .pair t u => .pair (t.subst σ) (u.subst σ)
  | .fst t => .fst (t.subst σ)
  | .snd t => .snd (t.subst σ)
  | .top => .top
  | .inl t => .inl (t.subst σ)
  | .inr t => .inr (t.subst σ)
  | .match_ t u u' => .match_ (t.subst σ) (u.subst σ) (u'.subst σ)
  | .absurd t => .absurd (t.subst σ)
  | .opd f v => .opd f (v.subst σ)
  | .opl f v t => .opl f (v.subst σ) (t.subst σ)
  | .iter s t => .iter (s.subst σ) (t.subst σ)
  | .fix s t => .fix (s.subst σ) (t.subst σ)
end

/-- `e[v/x]` for the newest variable `x`. -/
abbrev Val.subst₁ {Γ : Ctx S} {A C : VTy S.Base} (w : Val S (A :: Γ) C) (v : Val S Γ A) :
    Val S Γ C := w.subst ((Subst.id Γ).cons v)

abbrev Cmp.subst₁ {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : CTy S.Base}
    (t : Cmp S (A :: Γ) Δ P) (v : Val S Γ A) : Cmp S Γ Δ P := t.subst ((Subst.id Γ).cons v)

/-- `e[v/x, w/y]` for the two newest variables, `y` the newer. -/
abbrev Val.subst₂ {Γ : Ctx S} {A B C : VTy S.Base} (e : Val S (B :: A :: Γ) C) (v : Val S Γ A)
    (w : Val S Γ B) : Val S Γ C := e.subst (((Subst.id Γ).cons v).cons w)

abbrev Cmp.subst₂ {Γ : Ctx S} {Δ : Stoup S} {A B : VTy S.Base} {P : CTy S.Base}
    (e : Cmp S (B :: A :: Γ) Δ P) (v : Val S Γ A) (w : Val S Γ B) : Cmp S Γ Δ P :=
  e.subst (((Subst.id Γ).cons v).cons w)

/-- `e[h/w]` where `e` has newest variable `w` and `h` lives over a context extending `Γ` by
one variable: used for the η-rules, e.g. `e[ιl x/w]`. -/
abbrev Val.substTop {Γ : Ctx S} {A B C : VTy S.Base} (e : Val S (A :: Γ) C)
    (h : Val S (B :: Γ) A) : Val S (B :: Γ) C := e.subst (Subst.wk.cons h)

abbrev Cmp.substTop {Γ : Ctx S} {Δ : Stoup S} {A B : VTy S.Base} {P : CTy S.Base}
    (e : Cmp S (A :: Γ) Δ P) (h : Val S (B :: Γ) A) : Cmp S (B :: Γ) Δ P :=
  e.subst (Subst.wk.cons h)

/-- The substitution `[(x, y)/w]` over a context extended by `x` and `y`. -/
def Subst.pair {Γ : Ctx S} {A B : VTy S.Base} : Subst (.prod A B :: Γ) (B :: A :: Γ) :=
  Subst.cons (fun _ x => .var (.s (.s x))) (.pair (.var (.s .z)) (.var .z))

/-! ## Substitution for the stoup -/

/-- `u[t/z]`: replace the stoup variable of `u` by `t`.  The stoup of `t` becomes the stoup of
the result.  Additive connectives copy `t`. -/
def Cmp.ssubst {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} :
    Cmp S Γ (some P) Q → Cmp S Γ Δ P → Cmp S Γ Δ Q
  | .let_ v u, t => .let_ v (u.ssubst t.wk)
  | .letpair v u, t => .letpair v (u.ssubst (t.ren (Ren.wk.comp Ren.wk)))
  | .case v u u', t => .case v (u.ssubst t.wk) (u'.ssubst t.wk)
  | .abort v, _ => .abort v
  | .stoup, t => t
  | .lapp v u, t => .lapp v (u.ssubst t)
  | .slet u u', t => .slet (u.ssubst t) u'
  | .letstar u u', t => .letstar (u.ssubst t) u'
  | .tens v u, t => .tens v (u.ssubst t)
  | .lettens u u', t => .lettens (u.ssubst t) u'
  | .lam u, t => .lam (u.ssubst t.wk)
  | .app u v, t => .app (u.ssubst t) v
  | .pair u u', t => .pair (u.ssubst t) (u'.ssubst t)
  | .fst u, t => .fst (u.ssubst t)
  | .snd u, t => .snd (u.ssubst t)
  | .top, _ => .top
  | .inl u, t => .inl (u.ssubst t)
  | .inr u, t => .inr (u.ssubst t)
  | .match_ u u₁ u₂, t => .match_ (u.ssubst t) u₁ u₂
  | .absurd u, t => .absurd (u.ssubst t)
  | .opl f v u, t => .opl f v (u.ssubst t)
  | .iter s b, t => .iter (s.ssubst t) b
  | .fix s b, t => .fix (s.ssubst t) b

end EEC

end SSA

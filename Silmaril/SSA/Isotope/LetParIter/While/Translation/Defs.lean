module

public import Silmaril.Semantics.While.Syntax.Thms
public import Silmaril.SSA.Isotope.LetParIter.While.Thms
public import Silmaril.SSA.Isotope.LetParIter.Thms
public import Silmaril.SSA.Isotope.LetIter.Monadic.Substitution.Thms

/-! # The shared WHILE folds into exact Isotope terms and computations -/

@[expose] public section

namespace Silmaril.Isotope.LetParIter.While

open Silmaril.Semantics.While.Syntax

universe u v

variable {A : Type u} {G : Type v} {m : Type → Type} [Monad m] [Elgot.Iterate m]

/-- The sequential fold needs no parallel operation. -/
def eval (a : A → m Unit) (g : G → m Test) : Cmd A G → m Unit :=
  Cmd.fold (pure ()) a seq (branch ∘ g) (loop ∘ g)

def evalPar (a : A → m Unit) (g : G → m Test) (P : Parallel.ParOp m) : PCmd A G → m Unit :=
  PCmd.fold (pure ()) a seq (branch ∘ g) (loop ∘ g) (fork P)

/-- Two primitive sorts. Memory, if any, lives in their effects. -/
inductive Instr (A : Type u) (G : Type v) where
  | action (op : A)
  | guard (test : G)

abbrev Code := Ty Empty
abbrev Value := Ty.denote (fun _ : Empty => Empty)
abbrev Closed : Ctx Empty Code := .nil

instance : HasTy (Instr A G) Code where
  src _ := unit
  trg
    | .action _ => unit
    | .guard _ => coprod unit unit

/-- No leaf is assumed pure. -/
instance : HasEff (Instr A G) Bool := ⟨fun _ => true⟩

def model (a : A → m Unit) (g : G → m Test) : Isotope.Semantics.InstructionModel Value (Instr A G) m where
  eval
    | .action x => fun _ => a x
    | .guard b => fun _ => g b

/-- Construct under arbitrary binders to avoid weakening closed subcommands. -/
abbrev Native (A : Type u) (G : Type v) {n : Nat} (β : BoundCtx Code n) (X : Code) :=
  Σ t : LetIter.LocallyNameless.Tm Empty (Instr A G) n,
    LetIter.LocallyNameless.Derivation (Instr A G) Closed β t X

abbrev Mixed (A : Type u) (G : Type v) {n : Nat} (β : BoundCtx Code n) (X : Code) :=
  Σ t : Tm Empty (Instr A G) n, Parallel.Derivation (Instr A G) Closed β t X

variable {n : Nat} {β : BoundCtx Code n} {X : Code}

def includeNative (x : Native A G β X) : Mixed A G β X :=
  ⟨embed x.1, derivation x.2⟩

/-- The left arm exits immediately. The right arm sends the body result back. -/
def nativeStep (b : G) (c : Native A G (.snoc β unit) unit) :
    Native A G β (coprod unit unit) :=
  ⟨_, .case (.op (f := Instr.guard b) .unit) (.inl .unit) (.inr c.2)⟩

def mixedStep (b : G) (c : Mixed A G (.snoc β unit) unit) :
    Mixed A G β (coprod unit unit) :=
  ⟨_, .case (h := hasCase) (.op (f := Instr.guard b) .unit)
    (.inl (h := hasCase) .unit) (.inr (h := hasCase) c.2)⟩

/-- Apply to the empty context for a closed native command. -/
def lower (c : Cmd A G) : ∀ {n} (β : BoundCtx Code n), Native A G β unit :=
  c.fold (R := ∀ {n} (β : BoundCtx Code n), Native A G β unit)
    (fun _ => ⟨_, .unit⟩)
    (fun x {_} _ => ⟨_, .op (f := Instr.action x) .unit⟩)
    (fun x y {_} β => ⟨_, .let₁ (x β).2 (y (.snoc β unit)).2⟩)
    (fun b x y {_} β => ⟨_, .case (.op (f := Instr.guard b) .unit)
      (y (.snoc β unit)).2 (x (.snoc β unit)).2⟩)
    (fun b x {_} β => ⟨_, .iter .unit (nativeStep b (x (.snoc (.snoc β unit) unit))).2⟩)

/-- Parallel is an explicit ordered tuple followed by a discard. -/
def lowerPar (c : PCmd A G) : ∀ {n} (β : BoundCtx Code n), Mixed A G β unit :=
  c.fold (R := ∀ {n} (β : BoundCtx Code n), Mixed A G β unit)
    (fun _ => ⟨_, .unit⟩)
    (fun x {_} _ => ⟨_, .op (f := Instr.action x) .unit⟩)
    (fun x y {_} β => ⟨_, .let₁ (x β).2 (y (.snoc β unit)).2⟩)
    (fun b x y {_} β => ⟨_, .case (h := hasCase) (.op (f := Instr.guard b) .unit)
      (y (.snoc β unit)).2 (x (.snoc β unit)).2⟩)
    (fun b x {_} β => ⟨_, .iter (h := rfl) .unit (mixedStep b (x (.snoc (.snoc β unit) unit))).2⟩)
    (fun x y {_} β => ⟨_, .let₁ (.par (x β).2 (y β).2) .unit⟩)

end Silmaril.Isotope.LetParIter.While

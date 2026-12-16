module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Operand.Thms

/-!
# Finite switches and tables for the native flat λSSA calculus

New Silmaril syntax following Jad Ghalayini and Neel Krishnaswami.
Nonempty switches lower to positional lets and cases. An empty switch
evaluates an aborting operand in a jump. Only the surrounding graph
can introduce a fresh target when the whole label space is empty.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA

open Silmaril.Isotope
open LetCase.LocallyNameless (Tm)

universe u v w
variable {Φ : Type u} {Ψ : Type v} {τ : Type w} {p : Profile} {l m b e n : Nat}

/-- Label scope is constant throughout a block. Each switch arm binds its own payload. -/
inductive Flat (p : Profile) (Φ : Type u) (l : Nat) : Nat → Type u
  | br {n : Nat} (i : Fin l) (a : Operand p Φ n) : Flat p Φ l n
  | let₁ {n : Nat} (a : Operand p Φ n) (body : Flat p Φ l (n + 1)) : Flat p Φ l n
  | split {n : Nat} (f : Spelling p 2) (a : Operand p Φ n) (body : Flat p Φ l (n + 2)) : Flat p Φ l n
  | switch {n k : Nat} (f : Spelling p k) (a : Operand p Φ n)
      (arms : Fin k → Flat p Φ l (n + 1)) : Flat p Φ l n

namespace Flat

/-- Rename variables of a binary continuation, stepping under its local binders. -/
def renameNative {n m : Nat} (ρ : Fin n → Fin m) : LambdaSSA.Flat Φ l n → LambdaSSA.Flat Φ l m
  | .br i a => .br i (a.rename ρ)
  | .let₁ a r => .let₁ (a.rename ρ) (renameNative (Tm.up ρ) r)
  | .let₂ a r => .let₂ (a.rename ρ) (renameNative (Tm.up (Tm.up ρ)) r)
  | .case a s t => .case (a.rename ρ) (renameNative (Tm.up ρ) s) (renameNative (Tm.up ρ) t)

/-- The target is used only for a zero-arm switch. Right arms skip the residual sum. -/
def dispatch (target : Fin l) : {k n : Nat} → Tm Empty Φ n →
    (Fin k → LambdaSSA.Flat Φ l (n + 1)) → LambdaSSA.Flat Φ l n
  | 0, _, a, _ => .br target (.abort a)
  | 1, _, a, r => .let₁ a (r 0)
  | 2, _, a, r => .case a (r 0) (r 1)
  | _ + 3, _, a, r => .case a (r 0)
      (dispatch target (.bv 0) (fun j => renameNative (Tm.up Fin.succ) (r j.succ)))

/-- Relocate written jumps with `ι`. Introduce no CFG inside the block. -/
def expandTo (ι : Fin l → Fin m) (target : Fin m) :
    {n : Nat} → Flat p Φ l n → LambdaSSA.Flat Φ m n
  | _, .br i a => .br (ι i) a.expand
  | _, .let₁ a r => .let₁ a.expand (r.expandTo ι target)
  | _, .split _ a r => .let₂ a.expand (r.expandTo ι target)
  | _, .switch _ a r => dispatch target a.expand (fun j => (r j).expandTo ι target)

abbrev expand (target : Fin l) (r : Flat p Φ l n) := r.expandTo id target

def quote (p : Profile) : {n : Nat} → LambdaSSA.Flat Φ l n → Flat p Φ l n
  | _, .br i a => .br i (Operand.quote p a)
  | _, .let₁ a r => .let₁ (Operand.quote p a) (quote p r)
  | _, .let₂ a r => .split p.pair (Operand.quote p a) (quote p r)
  | _, .case a s t => .switch p.pair (Operand.quote p a)
      (Fin.cases (quote p s) (fun _ => quote p t))

def mapInstr (f : Φ → Ψ) : {n : Nat} → Flat p Φ l n → Flat p Ψ l n
  | _, .br i a => .br i (a.mapInstr f)
  | _, .let₁ a r => .let₁ (a.mapInstr f) (r.mapInstr f)
  | _, .split h a r => .split h (a.mapInstr f) (r.mapInstr f)
  | _, .switch h a r => .switch h (a.mapInstr f) (fun j => (r j).mapInstr f)

/-- Type the written tree before choosing any target for empty elimination. -/
inductive Typed [TypeFormers τ] [HasTy Φ τ] (L : Fin l → τ) :
    {n : Nat} → BoundCtx τ n → Flat p Φ l n → Prop
  | br {n i a} {β : BoundCtx τ n} : Operand.Typed β a (L i) → Typed L β (.br i a)
  | let₁ {n a r A} {β : BoundCtx τ n} :
      Operand.Typed β a A → Typed L (β.snoc A) r → Typed L β (.let₁ a r)
  | split {n h a r A B} {β : BoundCtx τ n} :
      Operand.Typed β a (product A B) → Typed L ((β.snoc A).snoc B) r → Typed L β (.split h a r)
  | switch {n k a r} {β : BoundCtx τ n} {h : Spelling p k} (A : Fin k → τ) :
      Operand.Typed β a (sumTy A) → (∀ i, Typed L (β.snoc (A i)) (r i)) →
      Typed L β (.switch h a r)

end Flat

/-- Blocks precede exits in the label space. Each receives a payload above the captures. -/
structure FiniteCFG (p : Profile) (Φ : Type u) (blocks exits captured : Nat) where
  entry : Flat p Φ (blocks + exits) captured
  block : Fin blocks → Flat p Φ (blocks + exits) (captured + 1)

namespace FiniteCFG

structure Typed [TypeFormers τ] [HasTy Φ τ] (β : BoundCtx τ n)
    (R : Fin b → τ) (D : Fin e → τ) (g : FiniteCFG p Φ b e n) : Prop where
  entry : g.entry.Typed (Isotope.SSA.FiniteSum.append R D) β
  block : ∀ i, (g.block i).Typed (Isotope.SSA.FiniteSum.append R D) (β.snoc (R i))

/-- Preserve every block and exit index when the graph already has a label. -/
def expand (target : Fin (b + e)) (g : FiniteCFG p Φ b e n) : LambdaSSA.FiniteCFG Φ b e n :=
  ⟨g.entry.expand target, fun i => (g.block i).expand target⟩

/-- In the label-free case add a single private self-loop with no external exits. -/
def pad (g : FiniteCFG p Φ 0 0 n) : LambdaSSA.FiniteCFG Φ 1 0 n :=
  ⟨g.entry.expandTo Fin.elim0 0, fun _ => .br 0 (.bv 0)⟩

def quote (p : Profile) (g : LambdaSSA.FiniteCFG Φ b e n) : FiniteCFG p Φ b e n :=
  ⟨Flat.quote p g.entry, fun i => Flat.quote p (g.block i)⟩

def mapInstr (f : Φ → Ψ) (g : FiniteCFG p Φ b e n) : FiniteCFG p Ψ b e n :=
  ⟨g.entry.mapInstr f, fun i => (g.block i).mapInstr f⟩

end FiniteCFG
end Silmaril.SSA.IndexedLambdaSSA

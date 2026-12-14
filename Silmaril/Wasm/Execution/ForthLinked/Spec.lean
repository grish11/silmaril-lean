module

public import Silmaril.Wasm.Execution.ForthLinked.Instance

/-! # Finite executions of the open packed machine

The dictionary is an address in the *current* store. A premise about a word is a
Core invocation of that address, independent of the interpreter's Wasm body.
-/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthLinked

open Core Numerics
open ForthVM (Cell Answer Stack remaining)

variable {H : Type}

/-- Hosts may allocate new functions, but cannot replace existing instances.
Core instructions themselves satisfy this condition. -/
def KeepsFunctions (host : HostSemantics H) : Prop :=
  ∀ h s vs s' r, host h s vs (.returned s' r) → s.funcs <+: s'.funcs

def nonempty (x : Cell) : Option Cell → Stack
  | none => .one x
  | some y => .two x y

/-- A word call may mutate the store, trap or throw. The spec does not presume
termination. A Forth stack fault, in contrast, returns an ordinary i64. -/
inductive Runs (P : Profile) (host : HostSemantics H) (a : Nat) :
    Store H → Cell → Stack → Store H → Result → Prop where
  | answer {s c st v} (h : instruction c st = .answer v) :
      Runs P host a s c st s (.values [.i64 v])
  | next {s c st st' t r} (h : instruction c st = .next st')
      (rest : Runs P host a s (remaining c) st' t r) : Runs P host a s c st t r
  | empty {s c} (h : instruction c .empty = .external) :
      Runs P host a s c .empty s (.values [.i64 (-2)])
  | word {s c x tail s' y t r} (h : instruction c (nonempty x tail) = .external)
      (call : Steps P host (invoke s a [.i32 x]) ⟨s', {}, vals [.i32 y]⟩)
      (rest : Runs P host a s' (remaining c) (nonempty y tail) t r) :
      Runs P host a s c (nonempty x tail) t r
  | abrupt {s c x tail t r} (h : instruction c (nonempty x tail) = .external)
      (call : Steps P host (invoke s a [.i32 x]) ⟨t, {}, r.toAdmin⟩)
      (hr : r = .trap ∨ ∃ exn, r = .throw exn) :
      Runs P host a s c (nonempty x tail) t r

/-- A sufficient local condition for existence of finite runs. On stores in
`I`, every input admits a finite word invocation. Only a normal return must
restore `I`, as execution stops on a trap or throw. -/
def WordFinishesOn (P : Profile) (host : HostSemantics H) (a : Nat)
    (I : Store H → Prop) : Prop :=
  ∀ s x, I s → ∃ t r, Steps P host (invoke s a [.i32 x]) ⟨t, {}, Result.toAdmin r⟩ ∧
    ((∃ y, r = .values [.i32 y] ∧ I t) ∨ r = .trap ∨ ∃ exn, r = .throw exn)

end Silmaril.Wasm.Execution.ForthLinked

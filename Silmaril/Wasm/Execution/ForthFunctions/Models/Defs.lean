module

public import Silmaril.Wasm.Execution.ForthFunctions.Typed.Thms
public import Silmaril.Wasm.Execution.ForthFunctions.Thms
public import Silmaril.Calculi.Forth.TypedInstitution.Erasure.Thms

/-! # Linked Wasm instances as Forth models -/

@[expose] public section

namespace Silmaril.Wasm.Execution.ForthFunctions.Models

open Core SingleThreaded Silmaril.Calculi

/-- A chosen instance, starting store and Forth interface. An empty signature
table allows arbitrary recursive dictionaries in the untyped institution. -/
structure Linked (N H : Type) where
  oracle : GrowOracle
  ready : Entry.Ready H
  valid : StoreOk ready.store
  rules : Rules N
  calls : Forth.Typed.Signatures N Typed.Cell
  typed : Forth.Typed.DictTyped (Typed.system ready ready.store) calls rules.dict

variable {N H : Type}

/-- Build a model from checked startup. Every resolved function becomes a typed word. -/
def exports (o : GrowOracle) (test : Val → Bool) {n : Nat} {input : Entry.ModuleInput H}
    (hs : StoreOk input.store) {ready : Entry.Ready H} (h : start? o n input = some ready) :
    Linked String H :=
  ⟨o, ready, (start?_sound hs h).2.2, exportRules ready.instance_ test,
    Typed.signatures ready, Typed.exports_typed test⟩

def Linked.signature (l : Linked N H) : Forth.TypedInstitution.Signature Typed.Cell :=
  ⟨⟨Val, N, String⟩, Typed.system l.ready l.ready.store, l.calls, l.rules.dict⟩

abbrev alphabet (l : Linked N H) : Forth.Alphabet := l.signature.alphabet

def Linked.initial (l : Linked N H) (xs : List Val) : State H := ⟨xs, ⟨l.ready.store, none⟩⟩

/-- Observe every input stack at the chosen store and the entire terminal reply. -/
abbrev Reading (N H : Type) := Linked N H → Forth.Code Val N String → List Val → Answer H → Prop

def operational : Reading N H := fun l ws xs r =>
  Forth.Effects.Exec l.rules (spec l.oracle l.ready.instance_) (.start ws xs (l.initial xs).world) r

def computed : Reading N H := fun l ws xs r =>
  ∃ n fuel, run? l.rules l.oracle l.ready n fuel ws xs = some (.inl r)

def observe (read : Reading N H) : Forth.Institution.Observation (@alphabet N H) where
  Result _ := List Val × Answer H
  behavior l ws := {io | read l ws io.1 io.2}

/-- Only input stacks fitting the arrow's domain participate. Faults are retained. -/
def typed (k : Forth.TypedInstitution.Fragment) (read : Reading N H) :
    Forth.TypedInstitution.Observation k (@Linked.signature N H) :=
  Forth.TypedInstitution.Erasure.guarded (observe read) k
    (fun l i io => Forth.Typed.Fits l.signature.spec i io.1)

end Silmaril.Wasm.Execution.ForthFunctions.Models

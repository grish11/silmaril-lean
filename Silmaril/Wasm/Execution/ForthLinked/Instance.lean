module

public import Silmaril.Wasm.Execution.ForthLinked.Defs
public import Silmaril.Wasm.Execution.Core.Instantiation

/-! # Shared-store layout for a supplied word and the packed VM -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthLinked

open Core Validation

def wordType : DefType := .defn (liftRec wordSignature) 0
def entryType : DefType := .defn (liftRec ForthVM.module.types[0]) 0
def workerType : DefType := .defn (liftRec ForthVM.module.types[1]) 0

def moduleType : CModuleType := ⟨[.func wordType], [.func entryType]⟩

/-- `a` is the resolved import. `b` is the first free function address. -/
def modInst (a b : Nat) : ModuleInst where
  types := [wordType, entryType, workerType]
  funcs := [a, b, b + 1]
  exports := [⟨"eval", .func b⟩]

variable {H : Type}

/-- Resolve `dict.word` against a supplied instance. This executable check
accepts defined Wasm functions of the exact closed import type. The general
instantiation theorem also accepts Core's import subtyping relation. -/
def resolveWord? (s : Store H) (dict : ModuleInst) : Option Nat := do
  let export_ ← dict.exports.find? (·.name = "word")
  let .func a := export_.addr | none
  let fi ← s.funcs[a]?
  let .wasm _ := fi.code | none
  if fi.type = wordType then some a else none


/-- Preserve every existing instance, including the module captured by the word. -/
def linked (s : Store H) (a : Nat) : Store H :=
  let mi := modInst a s.funcs.length
  { s with funcs := (s.funcs ++ [⟨entryType, mi, .wasm entry⟩]) ++
      [⟨workerType, mi, .wasm worker⟩] }

/-- An invariant on a current store, also usable after previous invocations. -/
structure Installed (s : Store H) (a b : Nat) : Prop where
  wordAt : ∃ fi, s.funcs[a]? = some fi
  entryAt : s.funcs[b]? = some ⟨entryType, modInst a b, .wasm entry⟩
  workerAt : s.funcs[b + 1]? = some ⟨workerType, modInst a b, .wasm worker⟩

def exampleType : CModuleType := ⟨[], [.func wordType]⟩

def exampleInst : ModuleInst where
  types := [wordType]
  funcs := [0]
  exports := [⟨"word", .func 0⟩]

def Example.store (e : Example) (H : Type) : Store H where
  funcs := [⟨wordType, exampleInst, .wasm e.func⟩]

end Silmaril.Wasm.Execution.ForthLinked

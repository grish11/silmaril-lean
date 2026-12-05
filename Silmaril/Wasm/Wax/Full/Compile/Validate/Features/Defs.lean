module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Instr.Defs

@[expose] public section

/-! # Wax full target validation: proposal feature gating

Which WebAssembly proposals outside the Core 3.0 + SIMD baseline a target construct uses.
The baseline (`Silmaril.Wasm.Module`'s feature set: GC, typed references, tail calls,
`try_table` exceptions, SIMD and relaxed SIMD) needs no feature. Every other family the
Wax 0.3.0 target emits is one `Feature`.

`Instr.features i` lists the features `i` uses, including those of its nested bodies and of
the types it mentions. A construct is admitted under a feature predicate `en` when all of
them are enabled (`Admits`); the checker is `admits`.

Upstream (`src/lib-utils/feature.ml` of ocsigen/wax `v0.3.0`, commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) gates only `custom-descriptors` (and the
compact import section, a binary-format feature that is not a validation concern). Every
other proposal is always on. `Feature.upstream cd` is that predicate, where `cd` is the
value of `-X custom-descriptors`. Upstream checks the gate where an exact heap type or a
descriptor clause is resolved (`validation.ml`, `heaptype` and `subtype`); the `*_desc`
instructions need no gate upstream because their operand types already mention exact
types. Here they are gated directly, which agrees on every module upstream accepts.

The decompiler direction uses the same function: `Instr.features` of a decoded body is the
set of proposals the decompiled Wax must enable.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- A proposal outside the Core 3.0 + SIMD baseline. -/
inductive Feature where
  /-- Threads: shared memories, atomic accesses, `atomic.fence`. -/
  | threads
  /-- Wide arithmetic: `i64.add128`, `i64.sub128`, `i64.mul_wide_s/u`. -/
  | wideArithmetic
  /-- Stack switching: `cont`/`nocont`, continuation types and instructions. -/
  | stackSwitching
  /-- Custom descriptors: exact heap types, descriptor clauses, `*_desc` instructions. -/
  | customDescriptors
  /-- Custom page sizes: a memory with an explicit page size. -/
  | customPageSizes
  /-- Memory64 (and table64): an `i64` address type. -/
  | memory64
  /-- Legacy exception handling: `try … catch … catch_all … end`. -/
  | legacyExceptions
  /-- Branch hinting: a `metadata.code.branch_hint` entry. -/
  | branchHinting
  /-- Compilation hints: `metadata.code.instr_freq` or `metadata.code.call_targets`. -/
  | compilationHints
  deriving Repr, DecidableEq, Inhabited

/-- Upstream's gate: everything is on except custom descriptors, which follows `cd`. -/
def Feature.upstream (cd : Bool) : Feature → Bool
  | .customDescriptors => cd
  | _ => true

/-- Features of a heap type. -/
def heapFeatures {ι : Type} : HeapType ι → List Feature
  | .cont | .noCont => [.stackSwitching]
  | .exact _ => [.customDescriptors]
  | _ => []

def refFeatures {ι : Type} (r : RefType ι) : List Feature := heapFeatures r.typ

def valFeatures {ι α : Type} : ValType ι α → List Feature
  | .ref r => refFeatures r
  | _ => []

def storageFeatures {ι α : Type} : StorageType ι α → List Feature
  | .value t => valFeatures t
  | .packed _ => []

def funcFeatures {ι α : Type} (f : FuncType ι α) : List Feature :=
  (f.params.toList.flatMap fun p => valFeatures p.2) ++ f.results.toList.flatMap valFeatures

def compFeatures {ι α : Type} : CompType ι α → List Feature
  | .func f => funcFeatures f
  | .struct fs => fs.toList.flatMap fun f => storageFeatures f.2.typ
  | .array f => storageFeatures f.typ
  | .cont _ => [.stackSwitching]

/-- Features of a subtype: those of its composite type, and custom descriptors for a
`descriptor` or `describes` clause. -/
def subFeatures {ι α : Type} (s : SubType ι α) : List Feature :=
  compFeatures s.typ ++
    (if s.descriptor.isSome || s.describes.isSome then [.customDescriptors] else [])

/-- Features of memory or table limits. -/
def limitsFeatures (l : Limits) : List Feature :=
  (if l.shared then [.threads] else []) ++
  (if l.addressType = .i64 then [.memory64] else []) ++
  (if l.pageSizeLog2.isSome then [.customPageSizes] else [])

/-- Features of a hint record. -/
def hintsFeatures {ι : Type} (h : Hints ι) : List Feature :=
  (if h.branch.isSome then [.branchHinting] else []) ++
  (if h.freq.isSome || h.targets.isSome then [.compilationHints] else [])

section
variable {R : Spelling}

def blockTypeFeatures : Option (BlockType R) → List Feature
  | some (.valType t) => valFeatures t
  | _ => []

/-- Features of the instruction's own opcode and immediates, ignoring nested bodies. -/
def opFeatures : Instr R → List Feature
  | .block _ bt _ | .loop _ bt _ | .if _ bt _ _ | .tryTable _ bt _ _ => blockTypeFeatures bt
  | .try _ bt _ _ _ => .legacyExceptions :: blockTypeFeatures bt
  | .contNew _ | .contBind _ _ | .suspend _ | .resume _ _ | .resumeThrow _ _ _
  | .resumeThrowRef _ _ | .switch _ _ => [.stackSwitching]
  | .brOnCast _ r₁ r₂ | .brOnCastFail _ r₁ r₂ => refFeatures r₁ ++ refFeatures r₂
  | .brOnCastDescEq _ r₁ r₂ | .brOnCastDescEqFail _ r₁ r₂ =>
      .customDescriptors :: (refFeatures r₁ ++ refFeatures r₂)
  | .select (some ts) => ts.flatMap valFeatures
  | .atomic _ _ _ | .atomicFence => [.threads]
  | .refNull t => heapFeatures t
  | .refTest t | .refCast t => refFeatures t
  | .refCastDescEq t => .customDescriptors :: refFeatures t
  | .refGetDesc _ | .structNewDesc _ | .structNewDefaultDesc _ => [.customDescriptors]
  | .add128 | .sub128 | .mulWide _ => [.wideArithmetic]
  | .hinted h _ => hintsFeatures h
  | _ => []

mutual
/-- All features an instruction uses, including its nested bodies. -/
def Instr.features : Instr R → List Feature
  | i@(.block _ _ b) | i@(.loop _ _ b) | i@(.tryTable _ _ _ b) =>
      opFeatures i ++ Instr.featuresList b
  | i@(.if _ _ t e) => opFeatures i ++ Instr.featuresList t ++ Instr.featuresList e
  | i@(.try _ _ b cs ca) =>
      opFeatures i ++ Instr.featuresList b ++ Instr.featuresCatches cs ++
        Instr.featuresOpt ca
  | i@(.hinted _ j) => opFeatures i ++ Instr.features j
  | i => opFeatures i

def Instr.featuresList : List (Instr R) → List Feature
  | [] => []
  | i :: is => Instr.features i ++ Instr.featuresList is

def Instr.featuresCatches : List (R.Idx × List (Instr R)) → List Feature
  | [] => []
  | (_, b) :: cs => Instr.featuresList b ++ Instr.featuresCatches cs

def Instr.featuresOpt : Option (List (Instr R)) → List Feature
  | none => []
  | some b => Instr.featuresList b
end

end

/-- A list of used features is admitted by the enabled-feature predicate `en`. -/
def Admits (en : Feature → Bool) (fs : List Feature) : Prop := ∀ f ∈ fs, en f = true

/-- The executable gate. -/
def admits (en : Feature → Bool) (fs : List Feature) : Bool := fs.all en

/-- The first used feature that `en` rejects, for error reporting. -/
def firstDisabled? (en : Feature → Bool) (fs : List Feature) : Option Feature :=
  fs.find? (fun f => !en f)

end Silmaril.Wasm.Wax.Full.Validate

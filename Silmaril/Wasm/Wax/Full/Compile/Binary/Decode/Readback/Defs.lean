module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Module.Defs

@[expose] public section

/-! # Readback judgements between the Wax target writer and decoder

Two judgements connect the writer's encoders (`Binary.Enc`) and the decoder's readers
(`Decode.Dec`) through a byte list:

* `Emits e bs`: from any writer state, `e` succeeds and appends exactly `bs`. Its hints
  are left unchanged.
* `Reads d bs a`: from any cursor (within its input) whose remaining input starts with `bs`, `d` returns
  `a` and moves the cursor exactly past `bs`. The rest of the cursor (the bytes, hints,
  origin and matched offsets) is unchanged. What follows `bs` is not read.

A readback law for an encoder `w` and a reader `r` says that the bytes `w x` emits
are read back by `r` as `norm x`, where `norm` erases what the binary format does not
carry. The laws are stated in `Readback.Thms`.
-/

namespace Silmaril.Wasm.Wax.Full.Binary.Decode

/-- The bytes of the input from the cursor on. -/
def Cursor.rest (c : Cursor) : List UInt8 := c.bytes.data.toList.drop c.pos

/-- `d` reads exactly `bs` and returns `a`. -/
def Reads {α : Type} (d : Dec α) (bs : List UInt8) (a : α) : Prop :=
  ∀ (c : Cursor) (rest : List UInt8), c.pos ≤ c.bytes.size → c.rest = bs ++ rest →
    d.run c = .ok (a, { c with pos := c.pos + bs.length })

/-- `Reads`, from the cursors that carry no hints to attach (instruction sequences
decoded without a hint table). -/
def ReadsN {α : Type} (d : Dec α) (bs : List UInt8) (a : α) : Prop :=
  ∀ (c : Cursor) (rest : List UInt8), c.hints = #[] → c.pos ≤ c.bytes.size →
    c.rest = bs ++ rest → d.run c = .ok (a, { c with pos := c.pos + bs.length })

/-- `e` appends exactly `bs` and leaves the hints alone. -/
def Emits (e : Enc Unit) (bs : List UInt8) : Prop :=
  ∀ s : Out, e.run s = .ok ((), { s with bytes := s.bytes ++ bs.toArray })

/-! ## Bounds and normal forms

`Fits.*` are the bounds under which the writer succeeds and the reader takes its bytes
back: every index fits a `u32`, every limit a `u64`, every vector length a `u32`, a page
size exponent is at most 64, and a table has no page size. The reader enforces the last
two as malformedness (as upstream does), while the writer would write them.

`Norm.*` erase what the binary format does not carry: the names of function parameters
and struct fields. -/

open Target

/-- Index bounds of a heap type: its type index fits a `u32`. -/
def Fits.heapType : Target.HeapType Nat → Prop
  | .type i | .exact i => i < 2 ^ 32
  | _ => True

/-- Index bounds of a reference type. -/
def Fits.refType (r : Target.RefType Nat) : Prop := Fits.heapType r.typ

/-- Index bounds of a value type. -/
def Fits.valType : BValType → Prop
  | .ref r => Fits.refType r
  | _ => True

def Fits.storageType : BStorageType → Prop
  | .value v => Fits.valType v
  | .packed _ => True

def Fits.fieldType (f : BFieldType) : Prop := Fits.storageType f.typ

def Fits.globalType (g : BGlobalType) : Prop := Fits.valType g.typ

/-- Bounds of limits that the writer emits and the reader takes back: `u64` bounds, a page
size exponent of at most 64, and, for a table (`memory = false`), no page size. -/
def Fits.limits (memory : Bool) (l : Target.Limits) : Prop :=
  l.min < 2 ^ 64 ∧ (∀ m, l.max = some m → m < 2 ^ 64) ∧
  (∀ p, l.pageSizeLog2 = some p → memory = true ∧ p ≤ 64)

def Fits.tableType (t : Target.TableType Nat) : Prop := Fits.refType t.reftype ∧ Fits.limits false t.limits

/-- A function type without its parameter names (the binary format has none). -/
def Norm.funcType (f : BFuncType) : BFuncType :=
  ⟨f.params.map fun p => (none, p.2), f.results⟩

def Norm.compType : BCompType → BCompType
  | .func f => .func (Norm.funcType f)
  | .struct fs => .struct (fs.map fun p => (none, p.2))
  | c => c

def Norm.subType (s : BSubType) : BSubType := { s with typ := Norm.compType s.typ }

def Fits.funcType (f : BFuncType) : Prop :=
  f.params.size < 2 ^ 32 ∧ f.results.size < 2 ^ 32 ∧
  (∀ p ∈ f.params.toList, Fits.valType p.2) ∧ ∀ v ∈ f.results.toList, Fits.valType v

def Fits.compType : BCompType → Prop
  | .func f => Fits.funcType f
  | .struct fs => fs.size < 2 ^ 32 ∧ ∀ p ∈ fs.toList, Fits.fieldType p.2
  | .array f => Fits.fieldType f
  | .cont i => i < 2 ^ 32

def Fits.subType (s : BSubType) : Prop :=
  Fits.compType s.typ ∧ (∀ x, s.supertype = some x → x < 2 ^ 32) ∧
  (∀ x, s.describes = some x → x < 2 ^ 32) ∧ (∀ x, s.descriptor = some x → x < 2 ^ 32)

def Fits.recType (t : BRecType) : Prop := t.size < 2 ^ 32 ∧ ∀ p ∈ t.toList, Fits.subType p.2

/-- A recursion group without its type names. -/
def Norm.recType (t : BRecType) : BRecType := t.map fun p => (none, Norm.subType p.2)

def Fits.importDesc : Target.ImportDesc → Prop
  | .func _ t | .tag t => t < 2 ^ 32
  | .table t => Fits.tableType t
  | .memory l => Fits.limits true l
  | .global g => Fits.globalType g

/-- The bounds of a written import entry. A group is nonempty and (as the writer's
`importEntries` guarantees) a `0x7F` group of two or more does not share one
description. -/
def Fits.importEntry : Binary.ImportEntry → Prop
  | .single i => i.module.utf8ByteSize < 2 ^ 32 ∧ i.name.utf8ByteSize < 2 ^ 32 ∧
      Fits.importDesc i.desc
  | .byModule m items => m.utf8ByteSize < 2 ^ 32 ∧ items ≠ [] ∧ items.length < 2 ^ 32 ∧
      (∀ p ∈ items, p.1.utf8ByteSize < 2 ^ 32 ∧ Fits.importDesc p.2) ∧
      (items.length ≥ 2 → ¬ items.all (·.2 == (items.head?.map (·.2)).getD default))
  | .byModuleAndDesc m d names => m.utf8ByteSize < 2 ^ 32 ∧ names ≠ [] ∧
      names.length < 2 ^ 32 ∧ Fits.importDesc d ∧ ∀ n ∈ names, n.utf8ByteSize < 2 ^ 32

/-- The imports of a written entry. -/
def entryImports : Binary.ImportEntry → List Target.Import
  | .single i => [i]
  | .byModule m items => items.map fun (n, d) => ⟨m, n, d⟩
  | .byModuleAndDesc m d names => names.map fun n => ⟨m, n, d⟩

/-- The grouping the decoder reports for a written entry: a `0x7E` group of two or more
reads as `byModule`, since the writer writes `byModule` groups with a shared
description that way. -/
def Norm.importGroup : Binary.ImportEntry → Target.ImportGroup
  | .single _ => .single
  | .byModule _ items => .byModule items.length
  | .byModuleAndDesc _ _ names => if names.length = 1 then .byModuleAndDesc 1 else .byModule names.length

mutual
/-- Whether an instruction has no `hinted` node (the payload's bodies are hint-free). -/
def HintFree.instr : Target.BInstr → Bool
  | .block _ _ b => HintFree.list b
  | .loop _ _ b => HintFree.list b
  | .if _ _ a e => HintFree.list a && HintFree.list e
  | .tryTable _ _ _ b => HintFree.list b
  | .try _ _ b cs ca => HintFree.list b && HintFree.catches cs && HintFree.opt ca
  | .hinted _ _ => false
  | _ => true
def HintFree.list : List Target.BInstr → Bool
  | [] => true
  | i :: is => HintFree.instr i && HintFree.list is
def HintFree.catches : List (Nat × List Target.BInstr) → Bool
  | [] => true
  | (_, b) :: cs => HintFree.list b && HintFree.catches cs
def HintFree.opt : Option (List Target.BInstr) → Bool
  | none => true
  | some b => HintFree.list b
end

/-- Hints sorted by strictly increasing ordinal (the order `Target.detachHints` produces). -/
def HintsSorted (hs : List (Nat × Target.Hints Nat)) : Prop := hs.Pairwise fun a b => a.1 < b.1

/-! ## Instructions: the proved fragment -/

def Fits.blockType : Option (Target.BlockType Target.Spelling.binary) → Prop
  | none => True
  | some (.valType v) => Fits.valType v
  | some (.typeUse t) => t < 2 ^ 32

mutual
/-- The instructions whose readback is proved (`Readback.Thms`), with the writer's
bounds: the control skeleton (`block`, `loop`, `if` with any bodies) and the
instructions whose immediates are indices, a label table, or nothing. Every other
constructor (memory and SIMD instructions, constants, numeric operators, casts,
exception handlers, resume tables, typed `select`) and `hinted` is outside the fragment
for now (`False`). -/
def Fits.instr : Target.BInstr → Prop
  | .block _ ty b | .loop _ ty b => Fits.blockType ty ∧ Fits.instrs b
  | .if _ ty t e => Fits.blockType ty ∧ Fits.instrs t ∧ Fits.instrs e
  | .unreachable | .nop | .return | .drop | .throwRef | .refIsNull | .refAsNonNull | .refEq
  | .arrayLen | .refI31 | .add128 | .sub128 | .i32WrapI64 | .f32DemoteF64 | .f64PromoteF32
  | .externConvertAny | .anyConvertExtern | .select none | .mulWide _ | .i64ExtendI32 _
  | .i31Get _ => True
  | .throw x | .br x | .brIf x | .brOnNull x | .brOnNonNull x | .call x | .callRef x
  | .returnCall x | .returnCallRef x | .localGet x | .localSet x | .localTee x | .globalGet x
  | .globalSet x | .tableGet x | .tableSet x | .memorySize x | .memoryGrow x | .refFunc x
  | .contNew x | .suspend x | .structNew x | .structNewDefault x | .arrayNew x
  | .arrayNewDefault x | .arraySet x | .arrayFill x | .refGetDesc x | .structNewDesc x
  | .structNewDefaultDesc x | .dataDrop x | .elemDrop x | .tableSize x | .tableGrow x
  | .tableFill x | .memoryFill x | .arrayGet _ x => x < 2 ^ 32
  | .callIndirect x y | .returnCallIndirect x y | .contBind x y | .switch x y | .tableCopy x y
  | .tableInit x y | .memoryCopy x y | .memoryInit x y | .structGet _ x y | .structSet x y
  | .arrayNewFixed x y | .arrayNewData x y | .arrayNewElem x y | .arrayCopy x y
  | .arrayInitData x y | .arrayInitElem x y => x < 2 ^ 32 ∧ y < 2 ^ 32
  | .brTable ls d => ls.length < 2 ^ 32 ∧ (∀ l ∈ ls, l < 2 ^ 32) ∧ d < 2 ^ 32
  | _ => False
/-- Every instruction of a sequence is in the fragment. -/
def Fits.instrs : List Target.BInstr → Prop
  | [] => True
  | i :: is => Fits.instr i ∧ Fits.instrs is
end

end Silmaril.Wasm.Wax.Full.Binary.Decode

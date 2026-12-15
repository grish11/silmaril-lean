module

public import Silmaril.Prelude.LayoutTree.Thms
meta import Silmaril.Prelude.LayoutTree.Thms

/-! Geometry-only declarations with application-specific leaf IDs. -/

@[expose] public section
namespace Silmaril.LayoutTree.Examples

open ScalarABI

/-- Different function and data pointer declarations can occupy the same bytes. -/
inductive Slot where
  | callback | context | byte
  deriving Repr, DecidableEq

instance (t : Target) : ABI.Aligned t Slot where
  size s := if s = .byte then 1 else t.pointer.size
  alignment s := if s = .byte then 1 else t.pointer.align
  positive s := by split <;> first | exact Nat.zero_lt_one | exact t.pointer.positive

def payload : CLayout.Ty Slot :=
  .record .union false 3 [.leaf .callback, .leaf .context, .leaf .byte].get

def entry : CLayout.Ty Slot := .record .struct false 2 [.leaf .byte, payload].get

/-- Packing the batch preserves the padding inside each entry. -/
def batch : CLayout.Ty Slot := .record .struct true 2 [.leaf .byte, .array entry 2].get

inductive Batch where | object

instance (abi : Target) : HasLayoutIn abi Batch := ⟨batch.field abi⟩
instance (abi : Target) : HasLayoutTreeIn abi Batch Slot :=
  ⟨resolve abi batch, resolve_layout abi batch⟩

#guard (layoutOf Batch).toPair == (33, 1)
#guard (treeIn Target.i386SysV Batch).layout.toPair == (17, 1)
#guard ((treeOf Batch).leafAt? [1, 1, 1, 0]).map (·.offset) == some 25
#guard ((treeOf Batch).leafAt? [1, 1, 1, 1]).map (·.id) == some .context
#guard ((treeOf Batch).leafAt? [1, 1, 1, 2]).map (·.storage.size) == some 1
#guard ((treeOf Batch).leafAt? [1, 2]).isNone
#guard ((treeOf Batch).leafAt? [1]).isNone
#guard ((treeOf Batch).leafAt? [0, 0]).isNone

def arm : List Nat → Nat
  | [1, 0, 1] => 0
  | [1, 1, 1] => 2
  | _ => 3

def selected := (treeOf Batch).select? arm

#guard selected.map (·.layout.size) == some 33
#guard selected.map (fun s => s.fields.map (·.offset)) == some [0, 1, 9, 17, 25]
#guard selected.map (fun s => s.fields.map (·.id)) ==
  some [.byte, .byte, .callback, .byte, .byte]
#guard ((treeOf Batch).select? (fun _ => 3)).isNone

-- Independent choices without enumerating 3^64 combinations.
def repeated := Tree.array (resolve Target.x86_64SysV payload) 64
#guard (repeated.select? (fun path => path.headD 0 % 3)).map (·.fields.length) == some 64
#guard ((Tree.array (treeOf UInt32) 1000000000).leafAt? [999999999]).map (·.offset) ==
  some 3999999996

-- Empty conjunctions have one empty struct. Empty unions have no arm.
def empty (k : CLayout.Kind) : Tree Slot := .ofList k false []
#guard ((empty .struct).select? (fun _ => 0)).map (·.fields.length) == some 0
#guard ((empty .union).select? (fun _ => 0)).isNone
#guard ((Tree.array (empty .union) 0).select? (fun _ => 0)).isSome

def marker : Tree Slot := .named "mark" (.leaf .byte (.packed 0))
def markers := Tree.ofList .struct false [marker, marker]
#guard (markers.select? (fun _ => 0)).map (fun s => s.fields.map (·.toPosition.indices)) ==
  some [[0], [1]]

def partialTable : Slot → Layout.Result
  | .byte => .ok (.packed 1)
  | .context => .error .opaque
  | .callback => .error .unknown

#guard (resolve? partialTable (.leaf Slot.byte)).isSome
#guard (resolve? partialTable batch).isNone
#guard (resolve? partialTable (.array (.leaf Slot.context) 0)).isNone
#guard (resolve? Target.i386SysV batch).map (·.layout.size) == some 17

-- Each product checks and reads the same child.
def deep : Nat → General Nat
  | 0 => .leaf 42
  | n + 1 => .all 1 fun _ => deep n

#guard ((deep 40).choose? (fun _ => 0)).map (·.term.flatten) == some [42]

inductive Incomplete where | declaration
instance : LookupLayoutTree Incomplete Slot := ⟨none⟩
#guard (LookupLayoutTree.tree? Incomplete).isNone
#guard (LookupLayoutTreeIn.tree? Target.i386SysV Batch).isSome
example : True := by
  fail_if_success have _ : HasLayout Incomplete := inferInstance
  trivial

end Silmaril.LayoutTree.Examples

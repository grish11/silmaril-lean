module

import Silmaril.Formats.Sqlite.ABI.Layout.Thms

/-! Catalogue-wide inference. Variables range over all codes, counts and signatures. -/

namespace Silmaril.SqliteABI

variable {A : Type} (abi : A) [ABI.Aligned abi Atom]

-- These use out-parameter inference without registering a codec or a C scalar projection.
example (a : Atom) : treeOf (Object a) = treeIn sysv (Object a) := rfl
example (a : Stable.Alias) : (treeIn abi (Stable.Typedef a)).layout = ABI.field abi a.atom := rfl
example (h : Stable.Handle) : (treeIn abi (Stable.Pointer h)).layout = ABI.field abi h.pointer := rfl
example (m : Member) : (treeIn abi (Object m)).layout = layoutIn abi (Object m) := rfl
example (t : MethodTable) : treeIn abi (Object t) = treeIn abi (Object t.aggregate) := rfl
example (r : Aggregate) : (treeOf (Object r)).layout = LayoutLike.layout r := rfl
example (s : Stable.PublicStruct) :
    treeOf (Stable.Struct s) = treeIn sysv (Object (Aggregate.header s)) := rfl
example (s : V35401.InternalStruct) :
    treeOf (V35401.Struct s) = treeIn sysv (Object (Aggregate.internal s)) := rfl
example (u : V35401.InternalUnion) :
    treeOf (V35401.Union u) = treeIn sysv (Object (Aggregate.union u)) := rfl
example (v : V35300.Variant) :
    (treeIn abi (Object v)).layout = layoutIn abi (Object v) := rfl

example (h : Handle) : partialLayoutOf (Stable.Opaque h) = .error .opaque := rfl
example (h : Handle) : LookupLayoutTree.tree? (Stable.Opaque h) = none := rfl
omit [ABI.Aligned abi Atom] in
example (h : Handle) : ABI.lookupLayout abi h = .error .opaque := rfl

-- The shared partial providers lift every complete declaration, including pointers.
example {K : Type} [Declaration K] (x : K) :
    partialLayoutOf (Object x) = .ok (layoutOf (Object x)) := rfl
example {K : Type} [Declaration K] (x : K) :
    partialLayoutIn abi (Object x) = .ok (layoutIn abi (Object x)) := rfl
example (h : Handle) :
    partialLayoutIn abi (Stable.Pointer h) = ABI.lookupLayout abi h.pointer := rfl

-- Even tags completed in the private source have no total *header* instance.
example : True := by
  fail_if_success have := (inferInstance : HasLayout (Stable.Opaque .value))
  fail_if_success have := (inferInstance : HasLayoutIn sysv (Stable.Opaque .backup))
  trivial

-- The older release reuses unchanged private codes and exports its own changed ones.
example : Object V35300.InternalStruct.value = V35401.Struct .value := rfl
example : Object V35300.InternalUnion.memValue = V35401.Union .memValue := rfl
example : Object V35300.InternalStruct.backup = V35300.Backup := rfl
example : Object V35300.InternalStruct.vdbeOp = V35300.VdbeOp := rfl
example : Object V35300.InternalUnion.p4 = V35300.P4 := rfl
example : treeOf V35401.Backup = treeOf (Object V35401.InternalStruct.backup) := rfl
example : treeIn abi V35401.P4 = treeIn abi (Object V35401.InternalUnion.p4) := rfl
example : treeOf (Object Stable.Alias.callback) = treeOf (Stable.Typedef .callback) := rfl
example : (layoutOf (Stable.Struct .snapshot)).toPair = (48, 1) := by decide +kernel
example : (layoutOf V35300.Backup).size = 72 ∧ (layoutOf V35401.Backup).size = 80 := by
  decide +kernel
example : (layoutOf V35300.P4).size = 8 ∧ (layoutOf V35401.P4).size = 8 := by decide +kernel
example : V35300.p4Fields.length = 16 ∧ InternalUnion.p4.fields.length = 14 := by decide +kernel

example : Object V35004.InternalStruct.backup = V35103.Backup := rfl
example : treeOf (Object V35004.InternalUnion.p4) = treeOf V35103.P4 := rfl
example : treeIn abi (Object V35004.InternalStruct.vdbeOp) = treeIn abi V35103.VdbeOp := rfl
example : Object V35103.InternalStruct.backup = V35103.Backup := rfl
example : Object V35103.InternalUnion.p4 = V35103.P4 := rfl
example : Object V35103.InternalStruct.vdbeOp = V35103.VdbeOp := rfl
example : Object V35304.InternalStruct.backup = V35304.Backup := rfl
example : Object V35304.InternalUnion.p4 = V35304.P4 := rfl
example : Object V35304.InternalStruct.vdbeOp = V35304.VdbeOp := rfl
example : partialLayoutOf (Stable.Opaque .apiRoutines) = .error .opaque := rfl

-- Probe the actual field names, because the insertion shifts declaration indices too.
private def atField (t : LayoutTree.Tree Atom) (i : Nat) : Option (String × Nat) := do
  let x ← t.leafAt? [i]
  let .name name ← x.path.getLast? | none
  return (name, x.offset)

example : atField (treeOf V35103.Backup) 8 = some ("nRemaining", 52) ∧
    atField (treeOf V35103.Backup) 9 = some ("nPagecount", 56) := by decide +kernel
example : atField (treeOf V35304.Backup) 9 = some ("nRemaining", 60) ∧
    atField (treeOf V35401.Backup) 10 = some ("nPagecount", 64) := by decide +kernel

example : (layoutOf V35103.P4).size = 8 ∧ (layoutOf V35103.VdbeOp).size = 24 := by decide +kernel
example : (layoutOf V35304.VdbeOp).size = 24 ∧ (layoutOf V35401.VdbeOp).size = 24 := by
  decide +kernel
example : V35103.p4Fields.length = 15 ∧ atField (treeOf V35103.P4) 15 = none := by decide +kernel
example : atField (treeOf V35304.P4) 15 = some ("pIdx", 0) ∧
    atField (treeOf V35401.P4) 13 = some ("pIdx", 0) := by decide +kernel
example : atField (treeOf V35304.P4) 3 = some ("pI64", 0) ∧
    atField (treeOf V35304.P4) 4 = some ("pReal", 0) := by decide +kernel

-- Direct scalar tables and compiler-specific profiles use the same SQLite identities.
example (r : Aggregate) :
    treeIn (Target.ScalarProfile.mk Target.clang64) (Object r) = treeOf (Object r) := rfl
example (r : Aggregate) :
    treeIn (forTarget Target.gcc32) (Object r) =
      treeIn ScalarABI.Target.i386SysV (Object r) := rfl
example : (layoutIn (forTarget Target.gcc32) (Stable.Pointer .stmt)).size = 4 := rfl

-- Only the old union has this arm. The override must propagate through VdbeOp.p4.
private def wide (a : Atom) : Layout :=
  if a = .ptr "i64 *" then ⟨32, 32, by decide⟩ else ABI.field sysv a

example : (layoutIn wide V35300.VdbeOp).toPair = (64, 32) := by decide +kernel
example : (layoutIn wide V35401.VdbeOp).toPair = (24, 8) := by decide +kernel

-- Identical structural indices refer to different pointer types across releases.
example : ((treeOf V35300.VdbeOp).leafAt? [6, 3]).map (fun x => (x.id, x.offset)) =
    some (.ptr "i64 *", 16) := by decide +kernel
example : ((treeOf V35401.VdbeOp).leafAt? [6, 3]).map (fun x => (x.id, x.offset)) =
    some (.ptr "FuncDef *", 16) := by decide +kernel
example : ((treeIn wide V35300.VdbeOp).leafAt? [6, 3]).map (·.offset) = some 32 := by
  decide +kernel

-- Array stride and the empty flexible tail of the base object.
example : ((treeOf (V35401.Struct .walIndexHdr)).leafAt? [8, 1]).map (·.offset) = some 28 := by
  decide +kernel
example : (treeOf (V35401.Struct .context)).leafAt? [9, 0] = none := by decide +kernel

-- A Profile can keep distinct storage IDs for callbacks and object pointers.
private def split : Profile (Atom → Layout) Atom :=
  ⟨fun a => match a with
    | .callback _ => ⟨16, 16, by decide⟩
    | _ => ABI.field sysv a, id⟩

example : (layoutIn split (Stable.Typedef .callback)).size = 16 := rfl
example : (layoutIn split (Stable.Pointer .stmt)).size = 8 := rfl
example : ((Aggregate.header .ioMethods).placement split).offset ⟨1, by decide⟩ = 16 := by decide +kernel

end Silmaril.SqliteABI

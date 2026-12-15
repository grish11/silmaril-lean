module

public import Silmaril.Formats.Sqlite.ABI.Layout.Defs
public import Silmaril.Prelude.LayoutTree.Thms
public import Silmaril.Formats.Sqlite.ABI.Stock.Thms
public import Silmaril.Formats.Sqlite.ABI.Target.Thms

/-! # SQLite tree identity and agreement with C placement -/

@[expose] public section
namespace Silmaril.SqliteABI

open LayoutTree (Tree)

variable {A B K ι : Type}

/-- Coherence is for the SQLite instances. A local default override is independent. -/
theorem Object.default_layout [Declaration K] (x : K) :
    layoutOf (Object x) = layoutIn sysv (Object x) := rfl

theorem Object.default_tree [Declaration K] (x : K) :
    treeOf (Object x) = treeIn sysv (Object x) := rfl

/-- The entire tree agrees when the two leaf interpreters agree. -/
theorem Object.tree_congr [Declaration K] (x : K) (a : A) (b : B)
    [ABI.Aligned a Atom] [ABI.Aligned b Atom]
    (h : ∀ i : Atom, ABI.field a i = ABI.field b i) :
    treeIn a (Object x) = treeIn b (Object x) :=
  congrArg (Declaration.tree x) (funext h)

theorem Object.compiler_tree [Declaration K] (x : K) {f : Target.Family}
    (t : Target.X86Linux f) :
    treeIn (Target.ScalarProfile.mk t) (Object x) = treeIn (forTarget t) (Object x) := rfl

theorem Object.target_tree [Declaration K] (x : K) {f : Target.Family}
    (t : Target.X86Linux f) (h : t.scalar = .x86_64SysV) :
    treeIn (forTarget t) (Object x) = treeOf (Object x) :=
  Object.tree_congr x (forTarget t) sysv fun a =>
    congrArg (fun s : ScalarABI.Target => ABI.field s a.sysv) h

variable (abi : A) [ABI.Aligned abi Atom]

theorem Atom.treeIn_eq (a : Atom) :
    treeIn abi (Object a) = .leaf a (ABI.field abi a) := rfl

theorem Alias.treeIn_eq (a : Alias) :
    treeIn abi (Stable.Typedef a) = .named a.cName (.leaf a.atom (ABI.field abi a.atom)) := rfl

theorem Handle.pointer_tree (h : Handle) :
    treeIn abi (Stable.Pointer h) = .leaf h.pointer (ABI.field abi h.pointer) := rfl

omit [ABI.Aligned abi Atom] in
theorem Handle.incomplete (h : Handle) :
    partialLayoutIn abi (Stable.Opaque h) = .error .opaque ∧
    LookupLayoutTreeIn.tree? abi (Stable.Opaque h) = none := ⟨rfl, rfl⟩

theorem Member.atom_tree (a : Atom) :
    treeIn abi (Object (Member.atom a)) = treeIn abi (Object a) := rfl

theorem Member.array_tree (k : ScalarABI.CScalar) (n : Nat) :
    treeIn abi (Object (Member.array k n)) = .array (treeIn abi (Object (Atom.scalar k))) n := rfl

theorem Member.flex_tree (a : Atom) :
    treeIn abi (Object (Member.flex a)) = .array (treeIn abi (Object a)) 0 := rfl

theorem Member.embedded_tree (u : InternalUnion) :
    treeIn abi (Object (Member.embedded u)) = treeIn abi (V35401.Union u) := rfl

theorem Aggregate.treeIn_eq (r : Aggregate) :
    treeIn abi (Object r) = .named r.cName (.record r.kind false r.count fun i =>
      .named (r.member i).1 (treeIn abi (Object (r.member i).2))) := rfl

theorem Member.treeIn_ty (m : Member) (f : Atom → ι) :
    (treeIn abi (Object m)).ty.map f = m.ty f := by cases m <;> rfl

/-- Erasing labels and remapping leaves recovers the original C declaration at every depth. -/
theorem Aggregate.treeIn_ty (r : Aggregate) (f : Atom → ι) :
    (treeIn abi (Object r)).ty.map f = (r.record f).ty :=
  congrArg (CLayout.Ty.record r.kind false r.count) (funext fun i =>
    Member.treeIn_ty abi (r.member i).2 f)

theorem Aggregate.treeIn_id (r : Aggregate) :
    (treeIn abi (Object r)).ty = (r.record id).ty := by
  simpa only [CLayout.Ty.map_id] using r.treeIn_ty abi id

theorem Stable.struct_tree (s : PublicStruct) :
    treeIn abi (Stable.Struct s) = treeIn abi (Object (Aggregate.header s)) := rfl

theorem V35401.struct_tree (s : InternalStruct) :
    treeIn abi (V35401.Struct s) = treeIn abi (Object (Aggregate.internal s)) := rfl

theorem V35401.union_tree (u : InternalUnion) :
    treeIn abi (V35401.Union u) = treeIn abi (Object (Aggregate.union u)) := rfl

/-- Version aliases reuse the original providers, including their layout proofs. -/
theorem V35401.struct_instances (s : InternalStruct) :
    (inferInstance : HasLayoutTree (V35401.Struct s) Atom) =
      (inferInstance : HasLayoutTree (Object s) Atom) ∧
    (inferInstance : HasLayoutTreeIn abi (V35401.Struct s) Atom) =
      (inferInstance : HasLayoutTreeIn abi (Object s) Atom) := ⟨rfl, rfl⟩

theorem V35401.union_instances (u : InternalUnion) :
    (inferInstance : HasLayoutTree (V35401.Union u) Atom) =
      (inferInstance : HasLayoutTree (Object u) Atom) ∧
    (inferInstance : HasLayoutTreeIn abi (V35401.Union u) Atom) =
      (inferInstance : HasLayoutTreeIn abi (Object u) Atom) := ⟨rfl, rfl⟩

theorem V35300.changed_instances (v : V35300.Variant) :
    (inferInstance : HasLayoutTree (V35300.Changed v) Atom) =
      (inferInstance : HasLayoutTree (Object v) Atom) ∧
    (inferInstance : HasLayoutTreeIn abi (V35300.Changed v) Atom) =
      (inferInstance : HasLayoutTreeIn abi (Object v) Atom) := ⟨rfl, rfl⟩

theorem V35103.changed_instances (v : V35103.Variant) :
    (inferInstance : HasLayoutTree (V35103.Changed v) Atom) =
      (inferInstance : HasLayoutTree (Object v) Atom) ∧
    (inferInstance : HasLayoutTreeIn abi (V35103.Changed v) Atom) =
      (inferInstance : HasLayoutTreeIn abi (Object v) Atom) := ⟨rfl, rfl⟩

theorem V35103.p4_tree :
    treeIn abi V35103.P4 = namedRecord V35103.Variant.p4.cName .union V35103.p4Fields.get
      (fun a => treeIn abi (Object a)) := rfl

theorem V35103.vdbeOp_tree :
    treeIn abi V35103.VdbeOp = instructionTree (ABI.field abi) (treeIn abi V35103.P4) := rfl

theorem V35300.p4_tree :
    treeIn abi V35300.P4 = namedRecord V35300.Variant.p4.cName .union V35300.p4Fields.get
      (fun a => treeIn abi (Object a)) := rfl

theorem V35300.backup_tree :
    treeIn abi V35300.Backup = namedRecord V35300.Variant.backup.cName .struct
      V35300.backupFields.get (fun m => treeIn abi (Object m)) := rfl

theorem V35300.vdbeOp_tree :
    treeIn abi V35300.VdbeOp = namedRecord V35300.Variant.vdbeOp.cName .struct
      V35401.InternalStruct.vdbeOp.fields.get (fun
        | .embedded .p4 => treeIn abi V35300.P4
        | m => treeIn abi (Object m)) := rfl

/-- The patch release has the larger backup but still embeds the 16-arm p4. -/
theorem V35304.backup_instances :
    (inferInstance : HasLayoutTree V35304.Backup Atom) =
      (inferInstance : HasLayoutTree V35401.Backup Atom) ∧
    (inferInstance : HasLayoutTreeIn abi V35304.Backup Atom) =
      (inferInstance : HasLayoutTreeIn abi V35401.Backup Atom) := ⟨rfl, rfl⟩

theorem V35304.p4_instances :
    (inferInstance : HasLayoutTree V35304.P4 Atom) =
      (inferInstance : HasLayoutTree V35300.P4 Atom) ∧
    (inferInstance : HasLayoutTreeIn abi V35304.P4 Atom) =
      (inferInstance : HasLayoutTreeIn abi V35300.P4 Atom) := ⟨rfl, rfl⟩

theorem V35304.vdbeOp_instances :
    (inferInstance : HasLayoutTree V35304.VdbeOp Atom) =
      (inferInstance : HasLayoutTree V35300.VdbeOp Atom) ∧
    (inferInstance : HasLayoutTreeIn abi V35304.VdbeOp Atom) =
      (inferInstance : HasLayoutTreeIn abi V35300.VdbeOp Atom) := ⟨rfl, rfl⟩

theorem V35103.backup_instances :
    (inferInstance : HasLayoutTree V35103.Backup Atom) =
      (inferInstance : HasLayoutTree V35300.Backup Atom) ∧
    (inferInstance : HasLayoutTreeIn abi V35103.Backup Atom) =
      (inferInstance : HasLayoutTreeIn abi V35300.Backup Atom) := ⟨rfl, rfl⟩

namespace V35004
export V35103 (changed_instances backup_instances p4_tree vdbeOp_tree)
end V35004

theorem Aggregate.placement_field (r : Aggregate) :
    (r.placement abi).field = layoutIn abi (Object r) := rfl

theorem Aggregate.placement_member (r : Aggregate) (i : Fin r.count) :
    (r.placement abi).member i = layoutIn abi (Object (r.member i).2) :=
  CLayout.aggregate_member r.kind false _ i

theorem Aggregate.child_bound (r : Aggregate) (i : Fin r.count) :
    (r.placement abi).offset i + (layoutIn abi (Object (r.member i).2)).size ≤
      (layoutIn abi (Object r)).size := by
  rw [← placement_member, ← placement_field]
  exact (r.placement abi).bound i

theorem Aggregate.children_ordered (r : Aggregate) (h : r.kind = .struct)
    (i j : Fin r.count) (lt : i < j) :
    (r.placement abi).offset i + (layoutIn abi (Object (r.member i).2)).size ≤
      (r.placement abi).offset j := by
  rw [← placement_member]
  exact (r.placement abi).ordered i h j lt

/-- All arms start at the same address, including inside a containing struct. -/
theorem InternalUnion.arm_offset (u : InternalUnion) (i : Fin (Aggregate.union u).count) :
    ((Aggregate.union u).placement abi).offset i = 0 :=
  CLayout.Layout.union_offset _ i rfl

theorem InternalUnion.arm_bound (u : InternalUnion) (j : Fin (Aggregate.union u).count) :
    (layoutIn abi (Object ((Aggregate.union u).member j).2)).size ≤
      (layoutIn abi (Object (Aggregate.union u))).size := by
  simpa only [arm_offset, Nat.zero_add] using (Aggregate.union u).child_bound abi j

/-- At a by-value union's offset every arm fits in the enclosing record. -/
theorem Aggregate.embedded_bound (r : Aggregate) (i : Fin r.count) (u : InternalUnion)
    (h : (r.member i).2 = .embedded u) (j : Fin (Aggregate.union u).count) :
    (r.placement abi).offset i + (layoutIn abi (Object ((Aggregate.union u).member j).2)).size ≤
      (layoutIn abi (Object r)).size := by
  have outer := r.child_bound abi i
  rw [h] at outer
  exact Nat.le_trans (Nat.add_le_add_left (u.arm_bound abi j) _) outer

variable (p : Profile A ι) [ABI.Aligned p.abi ι]

theorem Member.layoutIn_eq (m : Member) :
    layoutIn p (Object m) = (m.ty p.idOf).field p.abi := by cases m <;> rfl

/-- Full equality, including child alignments, ordered rows and coincident union offsets. -/
theorem Aggregate.placement_eq (r : Aggregate) : r.placement p = r.layout p :=
  congrArg (CLayout.aggregate r.kind false) (funext fun i => Member.layoutIn_eq p (r.member i).2)

theorem Aggregate.layoutIn_eq (r : Aggregate) :
    layoutIn p (Object r) = (r.layout p).field :=
  congrArg CLayout.Layout.field (r.placement_eq p)

/-- A successful indexed path retains its identity and fits in the C object. -/
theorem Aggregate.leafAt?_bound (r : Aggregate) {path : List Nat} {x : LayoutTree.Placed Atom}
    (h : (treeIn p (Object r)).leafAt? path = some x) :
    x.toPosition.indices = path ∧ x.offset + x.storage.size ≤ (r.layout p).size := by
  have bound := (treeIn p (Object r)).leafAt?_spec h
  rw [treeIn_layout, layoutIn_eq] at bound
  exact bound

theorem Aggregate.stock_tree (r : Aggregate) :
    let l := r.placement sysv
    (l.size, l.alignment, l.rows.map (·.span.start)) = r.stock := by
  rw [placement_eq]
  exact r.sysv_layout

end Silmaril.SqliteABI

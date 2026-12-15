module

public import Silmaril.Prelude.LayoutTree.Named.Defs
public import Silmaril.Prelude.LayoutTree.Traversal.Defs
import Silmaril.Proofs.Prelude.LayoutTree.Normal
import Silmaril.Proofs.Prelude.LayoutTree.Traversal

/-! # Resolved layouts, ordered flattening and path identity -/

public section
namespace Silmaril
universe u v
variable {ι α : Type} {A : Type v}

@[simp] theorem treeOf_layout (T : Type u) [HasLayout T] [HasLayoutTree T ι] :
    (treeOf T).layout = layoutOf T := HasLayoutTree.layout_eq

@[simp] theorem treeIn_layout (abi : A) (T : Type u) [HasLayoutIn abi T]
    [HasLayoutTreeIn abi T ι] : (treeIn abi T).layout = layoutIn abi T :=
  HasLayoutTreeIn.layout_eq

namespace LayoutTree

@[simp] theorem resolve?_total {B : Type} (abi : B) [ABI.Aligned abi ι] (t : CLayout.Ty ι) :
    resolve? abi t = some (resolve abi t) := by
  induction t <;> simp [resolve?, resolve, *]
  rfl

@[simp] theorem resolve_ty {B : Type} (abi : B) [ABI.Aligned abi ι] (t : CLayout.Ty ι) :
    (resolve abi t).ty = t := by
  induction t <;> simp [resolve, Tree.ty, *]

@[simp] theorem Tree.label_ty (t : Tree ι) (names : Names) : (t.label names).ty = t.ty := by
  induction t generalizing names <;> cases names <;> simp [label, ty, *]
  split <;> simp [ty, *]

@[simp] theorem ofRecords_layout {B : Type} {n : Nat} (abi : B) [ABI.Aligned abi ι]
    (f : CLayout.Family ι n) (i : Fin n) :
    (ofRecords abi f i).layout = (f.layouts abi i).field :=
  resolve_layout abi (f.record i).ty

/-- Every typed choice can be requested with the path-based selector. -/
@[simp] theorem Choice.choose?_arm {g : General α} (c : Choice g) :
    g.choose? c.arm = some c := by
  induction c <;> simp [General.choose?, Choice.arm, *]

theorem Choice.sound {g : General α} (c : Choice g) : g.Derives c.term.flatten :=
  Proofs.Prelude.LayoutTree.sound c

/-- DNF gives exactly the ordered lists allowed by the original tree. -/
theorem General.dnf_exact (g : General α) (xs : List α) :
    g.Derives xs ↔ ∃ i, g.dnf.flatten i = xs :=
  ⟨Proofs.Prelude.LayoutTree.complete g xs, fun ⟨c, eq⟩ => eq ▸ Choice.sound c⟩

theorem Conj.singleton_exact (t : Conj α) (xs : List α) :
    t.general.Derives xs ↔ xs = (DNF.singleton t).flatten () :=
  Proofs.Prelude.LayoutTree.singleton t xs

@[simp] theorem FlatStruct.singleton_select (s : FlatStruct ι) : s.singleton.select () = s :=
  Proofs.Prelude.LayoutTree.singleton_select s

@[simp] theorem Tree.select_layout (t : Tree ι) (c : Choice t.general) :
    (t.flatten.select c).layout = t.layout := rfl

@[simp] theorem Tree.select?_arm (t : Tree ι) (c : Choice t.general) :
    t.select? c.arm = some (t.flatten.select c) := by
  rw [Tree.select?, Choice.choose?_arm]
  rfl

theorem Tree.select?_sound (t : Tree ι) (pick : List Nat → Nat) (s : FlatStruct ι)
    (h : t.select? pick = some s) : ∃ c : Choice t.general, t.flatten.select c = s := by
  obtain ⟨c, _, eq⟩ := Option.map_eq_some_iff.mp h
  exact ⟨c, eq⟩

theorem Tree.leafAt?_spec (t : Tree ι) {path : List Nat} {x : Placed ι}
    (h : t.leafAt? path = some x) :
    x.toPosition.indices = path ∧ x.offset + x.storage.size ≤ t.layout.size := by
  obtain ⟨eq, _, hi⟩ := Proofs.Prelude.LayoutTree.walk_bound t {} path x h
  exact ⟨eq, by simpa using hi⟩

/-- Every selected field can be recovered by its recorded structural path. -/
theorem Tree.select_lookup (t : Tree ι) (c : Choice t.general) {x : Placed ι}
    (h : x ∈ (t.flatten.select c).fields) : t.leafAt? x.toPosition.indices = some x := by
  obtain ⟨path, hp⟩ := Proofs.Prelude.LayoutTree.lookup c x h
  rw [(t.leafAt?_spec hp).1]
  exact hp

theorem Tree.select_ordered (t : Tree ι) (c : Choice t.general) :
    (t.flatten.select c).fields.Pairwise Placed.Before :=
  Proofs.Prelude.LayoutTree.walk_ordered t {} _ c.sound

/-- The executable selector inherits the storage, path and ordering guarantees. -/
theorem Tree.select?_spec (t : Tree ι) (pick : List Nat → Nat) (s : FlatStruct ι)
    (h : t.select? pick = some s) :
    s.layout = t.layout ∧ s.fields.Pairwise Placed.Before ∧
      ∀ x ∈ s.fields, t.leafAt? x.toPosition.indices = some x ∧
        x.offset + x.storage.size ≤ s.layout.size := by
  obtain ⟨c, rfl⟩ := t.select?_sound pick s h
  exact ⟨rfl, t.select_ordered c, fun _ hx =>
    ⟨t.select_lookup c hx, (t.leafAt?_spec (t.select_lookup c hx)).2⟩⟩

end LayoutTree
end Silmaril

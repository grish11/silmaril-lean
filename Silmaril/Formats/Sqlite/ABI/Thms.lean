module

public import Silmaril.Formats.Sqlite.ABI.Defs

/-! # Agreement with C aggregates -/

public section
namespace Silmaril.SqliteABI

variable {A B ι κ : Type} (p : Profile A ι) [ABI.Aligned p.abi ι]

/-- An aggregate has the same storage as the corresponding by-value C type. -/
theorem Aggregate.sameLayout (r : Aggregate) :
    ABI.SameLayout p r p.abi (r.record p.idOf).ty := rfl

theorem Alias.sameLayout (a : Alias) :
    ABI.SameLayout p a p.abi (p.idOf a.atom) := rfl

theorem Handle.pointer_sameLayout (h : Handle) :
    ABI.SameLayout p h.pointer p.abi (p.idOf h.pointer) := rfl

theorem Aggregate.member_eq (r : Aggregate) (i : Fin r.count) :
    (r.layout p).member i = ((r.member i).2.ty p.idOf).field p.abi := by
  simp [layout, record, CLayout.Record.layout, CLayout.Layout.member,
    CLayout.aggregate, CLayout.effective]

theorem InternalUnion.embedded_field (u : InternalUnion) :
    ((Member.embedded u).ty p.idOf).field p.abi = ((Aggregate.union u).layout p).field := rfl

theorem InternalUnion.offset_zero (u : InternalUnion) (i : Fin (Aggregate.union u).count) :
    ((Aggregate.union u).layout p).offset i = 0 := by
  simp [CLayout.Layout.offset, CLayout.Layout.row, CLayout.Layout.rows, Aggregate.layout,
    Aggregate.record, CLayout.Record.layout, CLayout.aggregate, Aggregate.kind]

variable (q : Profile B κ) [ABI.Aligned q.abi κ]

/-- Agreement on leaf storage suffices, even with unrelated C type IDs. -/
theorem InternalUnion.layout_congr (u : InternalUnion)
    (h : ∀ a, ABI.field p.abi (p.idOf a) = ABI.field q.abi (q.idOf a)) :
    (u.record p.idOf).layout p.abi = (u.record q.idOf).layout q.abi := by
  simp only [CLayout.Record.layout, record, CLayout.Ty.field, h]

theorem Member.field_congr (m : Member)
    (h : ∀ a, ABI.field p.abi (p.idOf a) = ABI.field q.abi (q.idOf a)) :
    (m.ty p.idOf).field p.abi = (m.ty q.idOf).field q.abi := by
  cases m <;> simp only [ty, CLayout.Record.ty_field, CLayout.Ty.field, h,
    InternalUnion.layout_congr p q _ h]

theorem Aggregate.layout_congr (r : Aggregate)
    (h : ∀ a, ABI.field p.abi (p.idOf a) = ABI.field q.abi (q.idOf a)) :
    r.layout p = r.layout q := by
  simp only [layout, record, CLayout.Record.layout, Member.field_congr p q _ h]

end Silmaril.SqliteABI

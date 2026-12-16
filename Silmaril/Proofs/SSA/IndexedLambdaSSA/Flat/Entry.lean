module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Entry.Defs

/-! # The graph-level padding case and the two inhabited label spaces -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Entry

open Silmaril.SSA.IndexedLambdaSSA Silmaril.Isotope CategoryTheory
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open Silmaril.SSA.IndexedLambdaSSA.Flat.Entry

universe u v
variable {κ : Type (u + 1)} {n e : Nat} {β : BoundCtx (Ty κ) n} {D : Fin e → Ty κ}
  {P Q : FlatInstitution.Signature.{u,v} κ} {p : Profile}

theorem expand_quote (p : Profile) (a : EntryInstitution.Table P β D) :
    (Table.quote p a).expand = a := by
  obtain ⟨b, R, code, h⟩ := a
  cases e with
  | zero =>
    cases b with
    | zero => exact (Nat.lt_irrefl 0 (Flat.native_labels code.entry)).elim
    | succ b => simp [Table.expand, Table.quote, EntryInstitution.Table.ofTyped]
  | succ e =>
    simp [Table.expand, Table.quote, EntryInstitution.Table.ofTyped]
    apply FiniteCFG.expand_quote

theorem expand_map (a : Table p P β D) (g : P ⟶ Q) : (a.map g).expand = a.expand.map g := by
  obtain ⟨b, R, code, h⟩ := a
  cases e <;> cases b <;>
    simp [Table.map, Table.expand, EntryInstitution.Table.map, EntryInstitution.Table.ofTyped]
  all_goals apply FiniteCFG.expand_mapInstr

theorem blocks_expand (a : Table p P β D) :
    a.expand.blocks = if a.blocks + e = 0 then 1 else a.blocks := by
  obtain ⟨b, R, code, h⟩ := a
  cases e <;> cases b <;> simp [Table.expand, EntryInstitution.Table.ofTyped]

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Entry

module

public import Silmaril.Formats.Sqlite.BTree.Wire.Local.Space.Defs
import Silmaril.Formats.Sqlite.File.Freeblocks.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Local.Space
open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.BTree.Wire.Local

variable {f : Integrity.Ownership.Frame} {n : Nat} (p : Page f n) (h : p.DocumentedSpace)

include h in
theorem nodup : (p.extents ++ p.fragmentSpans).Nodup := by
  let all := p.extents ++ p.fragmentSpans
  let le := fun a b : File.Freeblocks.Span => decide (a.start ≤ b.start)
  obtain ⟨ordered, bounds⟩ := File.Freeblocks.cover_order _ _ _ h.1
  apply (List.mergeSort_perm all le).nodup_iff.mp
  apply ordered.imp_of_mem
  intro a b ha _ hab eq
  subst b
  have := (bounds a ha).2.1
  omega

include h in
theorem partition {i : Nat} (lo : p.view.header.contentStart ≤ i) (hi : i < p.view.usableSize) :
    ∃ s ∈ p.extents ++ p.fragmentSpans, (s.start ≤ i ∧ i < s.stop) ∧
      ∀ t ∈ p.extents ++ p.fragmentSpans, t.start ≤ i → i < t.stop → t = s := by
  obtain ⟨s, mem, hits, unique⟩ := File.Freeblocks.cover_partition _ _ _ h.1 i lo hi
  exact ⟨s, List.mem_mergeSort.mp mem, hits, fun t ht a b =>
    unique t (List.mem_mergeSort.mpr ht) ⟨a, b⟩⟩

end Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Local.Space

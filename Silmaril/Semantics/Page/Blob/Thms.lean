module

public import Silmaril.Semantics.Page.Blob.Defs

public section
namespace Silmaril.Semantics.Page

universe u v
variable {P : Type u} {M : Type v} {w n : Nat} [PageLike P w] [NeZero w]

/-- Necessary and sufficient constraints at every mapped address in the window. -/
theorem Store.isImage_iff (store : Store Nat P M) (m : M) (s : Span) (b : Blob) :
    Blob.IsImage (store.blobWindow m s) b ↔
      Blob.length b = s.length ∧ ∀ i < s.length, ∀ p,
        (store.lookup m ((s.start + i) / w)).value = some p →
          b.out.data.toList[i]? = some (PageLike.get p
            ⟨(s.start + i) % w, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne w))⟩) := by
  change (store.blobWindow m s).Compatible b.out.data.toList ↔ _
  simp [Blob.Window.Compatible, Store.blobWindow, Store.byte?, Option.map_eq_some_iff, Blob.length]

theorem Store.refine (store : Store Nat P M) {x y : M} {s : Span} {b : Blob}
    (keep : ∀ k p, (store.lookup x k).value = some p → (store.lookup y k).value = some p)
    (h : Blob.IsImage (store.blobWindow y s) b) : Blob.IsImage (store.blobWindow x s) b := by
  rw [isImage_iff] at h ⊢
  exact ⟨h.1, fun i hi p hp => h.2 i hi p (keep _ _ hp)⟩

theorem Array.lookup_embed (a : Array n P) (i : Nat) (hi : i < n * w) :
    a.embed.blobWindow.lookup i = some (a.byte ⟨i, hi⟩) := by
  have h := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne w))).mpr hi
  simp [UndefArray.blobWindow, MapMemory.blobWindow, Store.blobWindow, Store.byte?,
    mapStore, UndefArray.toMemory, h, embed, Slot.value, byte]

/-- Forgetting totality preserves exactly the total array's image. -/
theorem Array.embed_canonImage (a : Array n P) : Blob.CanonImage a.embed (Blob.toBlob a) := by
  have h := Blob.Window.canonImage_of_exact (w := a.embed.blobWindow) (xs := List.ofFn a.byte)
    List.length_ofFn (fun i (hi : i < n * w) => by
      change a.embed.blobWindow.lookup (0 + i) = _
      simp [lookup_embed a i hi, hi])
  exact ⟨h.mem, h.only⟩

end Silmaril.Semantics.Page

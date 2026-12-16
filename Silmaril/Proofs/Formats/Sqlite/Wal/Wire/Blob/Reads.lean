module
public import Silmaril.Formats.Sqlite.Wal.Wire.Blob.Defs

public section
namespace Silmaril.Proofs.SqliteWal
open Formats.Sqlite.Wal Wire

theorem admitted (budget : Nat) (b : ByteArray) (c : Checked) :
    Checked.read? budget b = some c ↔ b = c.source ∧ b.size ≤ budget := by
  rw [Checked.read?, Option.pbind_eq_some_iff]
  constructor
  · rintro ⟨l, h, e⟩
    exact ⟨congrArg Checked.encode (Option.some.inj e), ((recognize?_iff _ _ _).mp h).1⟩
  · rintro ⟨rfl, h⟩
    exact ⟨c.log, (recognize?_iff _ _ _).mpr ⟨h, c.valid⟩, rfl⟩

theorem visible (v : Snapshot.Visible) :
    Blob.CanonImage v.snapshot (Blob.toBlob v) := by
  constructor
  · change v.snapshot.Coherent ∧ v.snapshot.image? = some (Blob.ofBytes v.contents).out
    rw [Blob.out_ofBytes]; exact ⟨v.coherent, v.image?_eq⟩
  · intro b hb
    apply Blob.out_inj
    exact (Option.some.inj (hb.2.symm.trans v.image?_eq)).trans (Blob.out_ofBytes _).symm

theorem visible_iff (c : Checked) (base : ByteArray) (budget : Nat) :
    (c.visible? base budget).isSome ↔ (c.snapshot base).Coherent ∧
      (c.snapshot base).size * c.log.header.pageSize ≤ budget := by
  let s := c.snapshot base
  change _ ↔ s.Coherent ∧ s.size * s.header.pageSize ≤ budget
  unfold Checked.visible?
  dsimp only
  split
  · rename_i tooBig
    change s.size * s.header.pageSize > budget at tooBig
    simp [Nat.not_le_of_gt tooBig]
  · rename_i fits
    change ¬ s.size * s.header.pageSize > budget at fits
    split
    · rename_i covered
      exact ⟨fun _ => ⟨c.coherent base (s.baseCovers covered), Nat.le_of_not_gt fits⟩,
        fun _ => rfl⟩
    · rename_i missing
      refine ⟨by simp, fun ⟨hc, _⟩ => False.elim (missing ?_)⟩
      intro j hj
      by_cases h : InLog s.wal s.header s.mark (j+1)
      · obtain ⟨k, hk⟩ := h.exists_last
        exact .inr (Option.isSome_iff_exists.mpr ⟨k, (latest_some_iff _ _ _ _ _).mpr hk⟩)
      · exact .inl (hc.base (j+1) (by omega) hj h)

end Silmaril.Proofs.SqliteWal

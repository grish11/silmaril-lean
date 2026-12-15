module

public import Silmaril.Prelude.Pun.Transfer.Defs
public import Silmaril.Prelude.Blob.Edit.Thms

/-! # Address arithmetic and the pre-copy snapshot -/

public section
namespace Silmaril.Pun

variable {S T : Type _} {gs : S → Layout} {gt : T → Layout}
variable {s : LayoutRep.Model S gs} {t : LayoutRep.Model T gt} {x : S} {y : T}

theorem at_iff (addr : Nat) :
    At s t x y addr ↔ Pun s t x y ∧ Nat.lcm (gs x).align (gt y).align ∣ addr :=
  and_congr_right fun _ => Nat.lcm_dvd_iff.symm

/-- Use the certified base of each object without imposing either alignment on the other. -/
theorem across_of_aligned (h : Pun s t x y)
    (src : AlignedNat (gs x).alignment) (dst : AlignedNat (gt y).alignment) :
    Across s t x y src.val dst.val :=
  ⟨h, src.property, dst.property⟩

theorem at_of_join (h : Pun s t x y)
    (addr : AlignedNat ((gs x).alignment.join (gt y).alignment)) :
    At s t x y addr.val :=
  (at_iff _).mpr ⟨h, addr.property⟩

/-- Divisibility in this direction is necessary only for the universal guarantee. -/
theorem all_addresses_iff (src dst : Layout) :
    (∀ addr, AlignedAt src addr → AlignedAt dst addr) ↔ dst.align ∣ src.align :=
  ⟨fun h => h _ (Nat.dvd_refl _), fun h _ ha => Nat.dvd_trans h ha⟩

variable (a b : ByteArray) (span : Span) (off : Nat)
  (ha : span.Fits a.size) (hb : off + span.length ≤ b.size)

/-- No alignment is required for the raw transfer. With a single buffer
this is a move from the original snapshot, even when spans overlap. -/
theorem copy_valid_iff :
    (∃ bytes, Blob.segment? ⟨off, span.length⟩ (Blob.copyBytes a span b off ha hb) = some bytes ∧
      t.valid y bytes) ↔ t.valid y (Blob.sliceBytes a span ha) := by
  simp [Blob.segment?_copyBytes]

/-- The actual source slice must represent both values. A plain existential
pun alone cannot justify reading this particular result. -/
theorem of_copy (hs : s.valid x (Blob.sliceBytes a span ha))
    (ht : ∃ bytes, Blob.segment? ⟨off, span.length⟩ (Blob.copyBytes a span b off ha hb) =
      some bytes ∧ t.valid y bytes) : Pun s t x y :=
  ⟨_, hs, (copy_valid_iff a b span off ha hb).mp ht⟩

end Silmaril.Pun

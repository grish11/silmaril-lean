module

public import Silmaril.Prelude.Blob.Bytemuck.Defs
import Init.Data.ByteArray.Lemmas

public section
namespace Silmaril.Proofs.Blob.Bytemuck
open Silmaril.Blob

private theorem split {b : Blob} {n m : Nat} (h : length b = n + m) :
    ∃ x y, length x = n ∧ length y = m ∧ b = append x y := by
  change b.out.size = n + m at h
  refine ⟨ofBytes (b.out.extract 0 n), ofBytes (b.out.extract n b.out.size), ?_, ?_, ?_⟩
  · rw [length_ofBytes, ByteArray.size_extract]; omega
  · rw [length_ofBytes, ByteArray.size_extract]; omega
  · rw [append_ofBytes, ← ByteArray.extract_eq_extract_append_extract n (by omega) (by omega),
      ByteArray.extract_zero_size]
    exact (Blob.ofBytes_out b).symm

universe u v
variable {S : Type u} {T : Type v} [Blob.Image S] [Blob.Image T] [Sized S] [Sized T]
  [AnyBitPattern S] [AnyBitPattern T]

private theorem field (s : S) {b : Blob} (h : length b = width S) :
    ∃ x : S, Blob.IsImage x b :=
  AnyBitPattern.covers b ((fixed_support _).mpr ⟨⟨s⟩, h.symm⟩)

theorem pair : AnyBitPattern (S × T) := by
  constructor
  intro b h
  obtain ⟨⟨s, t⟩, he⟩ := (fixed_support _).mp h
  obtain ⟨x, y, hx, hy, e⟩ := split (n := width S) (m := width T) he.symm
  obtain ⟨a, ha⟩ := field s hx
  obtain ⟨c, hc⟩ := field t hy
  exact ⟨(a, c), x, y, ha, hc, e⟩

private theorem sequence (ss : List S) (b : Blob) (h : length b = ss.length * width S) :
    ∃ xs : List S, xs.length = ss.length ∧ sequenceImage xs b := by
  induction ss generalizing b with
  | nil =>
    have he : b.out.size = 0 := by simpa [length] using h
    exact ⟨[], rfl, (Blob.ofBytes_out b).symm.trans
      (congrArg ofBytes (ByteArray.size_eq_zero_iff.mp he))⟩
  | cons s ss ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm] at h
    obtain ⟨x, y, hx, hy, e⟩ := split h
    obtain ⟨a, ha⟩ := field s hx
    obtain ⟨xs, hn, hs⟩ := ih y hy
    exact ⟨a :: xs, congrArg Nat.succ hn, x, y, ha, hs, e⟩

theorem vector (n : Nat) : AnyBitPattern (Vector S n) := by
  constructor
  intro b h
  obtain ⟨⟨ss⟩, he⟩ := (fixed_support _).mp h
  change n * width S = length b at he
  obtain ⟨xs, hn, hs⟩ := sequence ss.toList b (by simpa using he.symm)
  exact ⟨⟨xs.toArray, by simpa using hn⟩, hs⟩

end Silmaril.Proofs.Blob.Bytemuck

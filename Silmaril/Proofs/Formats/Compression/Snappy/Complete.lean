module

public import Silmaril.Formats.Compression.Snappy.Wire.Defs
import Silmaril.Formats.Compression.Snappy.Thms

namespace Silmaril.Proofs.Formats.Compression.Snappy.Complete

open Silmaril.Formats.Compression Snappy Snappy.Internal Snappy.Wire

/-- The last available digit is limited to four bits. Dividing the
uint32 bound by 128 at each continuation gives this invariant. -/
private theorem length_prefix {ds : List UInt8} {k n : Nat} (digits : Varint k ds n)
    (bound : 8 * n < 128^k) (tail : List UInt8) : readLength k (ds ++ tail) = .ok (n, tail) := by
  induction digits with
  | @last k b small =>
    have ok : ¬(k = 0 ∧ 16 ≤ b.toNat) := by rintro ⟨rfl, _⟩; simp at bound; omega
    simp [readLength, ok, small]
  | @more k b rest high cont ds ih =>
    have pos : k ≠ 0 := by cases ds <;> simp
    have rest := ih (by rw [Nat.pow_succ] at bound; omega)
    have low : b.toNat % 128 = b.toNat - 128 := by have := b.toNat_lt; omega
    simp [readLength, pos, Nat.not_lt.mpr cont, rest, low, bind, Except.bind, pure, Except.pure]

private theorem take (xs tail : List UInt8) : takeBytes xs.length (xs ++ tail) = .ok (xs, tail) := by
  simp [takeBytes, List.splitAt_eq]

private theorem le (xs tail : List UInt8) : readLE xs.length (xs ++ tail) = .ok (KBytes.leVal xs, tail) := by
  simp only [readLE, take, bind, Except.bind, pure, Except.pure]

private theorem element {bytes : List UInt8} {tag : Tag} (w : Element bytes tag) (tail : List UInt8) :
    0 < tag.size ∧ ∃ head rest, readTagHead (bytes ++ tail) = .ok (head, rest) ∧
      head.size = tag.size ∧ head.readBody rest = .ok (tag, tail) := by
  cases w with
  | @literalShort b xs kind small len =>
    refine ⟨by simp [Tag.size, len], .literal xs.length, xs ++ tail, ?_, rfl, ?_⟩
    · simp [readTagHead, kind, small, len, pure, Except.pure]
    · simp [TagHead.readBody, take, bind, Except.bind, pure, Except.pure]
  | @literalLong b field xs kind large width len =>
    refine ⟨by simp [Tag.size, len], .literal xs.length, xs ++ tail, ?_, rfl, ?_⟩
    · simp [readTagHead, kind, Nat.not_lt.mpr large, ← width, len, le, bind, Except.bind, pure, Except.pure]
    · simp [TagHead.readBody, take, bind, Except.bind, pure, Except.pure]
  | @copy1 b low kind =>
    have word : readLE 1 (low :: tail) = .ok (low.toNat, tail) := by simpa [KBytes.leVal] using le [low] tail
    refine ⟨by simp [Tag.size]; omega, .copy _ _, tail, ?_, rfl, rfl⟩
    simp [readTagHead, kind, word, Nat.div_div_eq_div_mul, Nat.add_comm, bind, Except.bind, pure, Except.pure]
  | @copy2 b field kind width | @copy4 b field kind width =>
    refine ⟨by simp [Tag.size], .copy _ _, tail, ?_, rfl, rfl⟩
    have word := le field tail
    rw [width] at word
    simp [readTagHead, kind, word, bind, Except.bind, pure, Except.pure]

private theorem tags {bytes : List UInt8} {ts : List Tag} (w : Elements bytes ts)
    (fuel : Nat) (room : tagsSize ts ≤ fuel) (acc : List Tag) :
    readTags fuel (tagsSize ts) bytes acc = .ok (acc.reverse ++ ts, []) := by
  induction w generalizing fuel acc with
  | nil => simp [tagsSize, readTags]
  | @cons xs rest t ts hdr _ ih =>
    obtain ⟨pos, head, tail, read, size, body⟩ := element hdr rest
    have len : tagsSize (t :: ts) = t.size + tagsSize ts := rfl
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    obtain ⟨n, total⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : tagsSize (t :: ts) ≠ 0)
    rw [total, readTags]
    simp only [read, bind, Except.bind, show ¬ n + 1 < head.size by omega, ↓reduceIte, body,
      show n + 1 - head.size = tagsSize ts by omega]
    simpa [List.reverse_cons] using ih fuel (by omega) (t :: acc)

private theorem expand {xs ys : List UInt8} {ts : List Tag} (h : Denotes xs ts ys) :
    expandTags xs.toArray ts = .ok ys.toArray := by
  induction h with
  | nil => rfl
  | @cons xs next out t ts first _ ih =>
    have one : applyTag xs.toArray t = .ok next.toArray := by
      cases first with
      | literal bytes => simp [applyTag]
      | copy n pos within =>
        simp only [applyTag, List.size_toArray, pos, within, and_self, ↓reduceIte, Except.ok.injEq]
        apply Array.toList_inj.mp
        simp [Deflate.copyBackArr_toList]
    simp [expandTags, one, ih, bind, Except.bind]

private theorem uncons {xs hist out : List UInt8} {ts : List Tag}
    (w : Elements xs ts) (den : Denotes hist ts out)
    {head : TagHead} {body rest : List UInt8} {t : Tag}
    (read : readTagHead xs = .ok (head, body)) (value : head.readBody body = .ok (t, rest)) :
    ∃ next tail, t.Denotes hist next ∧ Elements rest tail ∧ Denotes next tail out := by
  cases w with
  | nil => contradiction
  | @cons bytes remaining tag tags first other =>
    obtain ⟨_, _, _, h, _, v⟩ := element first remaining
    cases Except.ok.inj (h.symm.trans read)
    cases Except.ok.inj (v.symm.trans value)
    cases den with
    | cons d ds => exact ⟨_, _, d, other, ds⟩

/-- Interpreted as raw tags, the framed identifier would copy from
beyond a one-byte history. The format check therefore costs no premise. -/
private theorem not_framed {input bytes out : List UInt8} {n : Nat} {ts : List Tag}
    (pre : readLength 5 input = .ok (n, bytes)) (w : Elements bytes ts)
    (meaning : Denotes [] ts out) : input.take framedMagic.length ≠ framedMagic := by
  intro magic
  let tail := input.drop framedMagic.length
  have eq : input = framedMagic ++ tail := by
    simpa only [magic] using (List.take_append_drop framedMagic.length input).symm
  rw [eq] at pre
  let rest : List UInt8 := [0x73, 0x4e, 0x61, 0x50, 0x70, 0x59] ++ tail
  have parsed : readLength 5 (framedMagic ++ tail) = .ok (895, 0 :: 0 :: rest) := rfl
  cases Except.ok.inj (parsed.symm.trans pre)
  obtain ⟨hist, tags, d, more, den⟩ := uncons w meaning (head := .literal 1) (body := 0 :: rest)
    (t := .literal [0]) (rest := rest) rfl rfl
  cases d
  obtain ⟨_, _, copy, _⟩ := uncons more den (head := .copy 0x7050614e 29) (body := 0x59 :: tail)
    (t := .copy 0x7050614e 29) (rest := 0x59 :: tail) rfl rfl
  cases copy with
  | copy _ _ bound => simp at bound

public theorem decode_complete {limit : Nat} {input out : List UInt8}
    (wire : Decodes input out) (cap : out.length ≤ limit) : decode limit input = .ok out := by
  obtain ⟨⟨n, ts⟩, ⟨ds, bs, rfl, ⟨pre, small⟩, elts, size⟩, meaning⟩ := wire
  change tagsSize ts = n at size
  have len : out.length = n := by simpa [size] using denotes_length meaning
  have first := length_prefix pre (by unfold maxLength at small; omega) bs
  have raw := not_framed first elts meaning
  have rest := tags elts n (by simp [size]) []
  rw [size] at rest
  have parsed : parse limit (ds ++ bs) = .ok ⟨n, ts⟩ := parse_eq_ok_iff.mpr (by
    simp [parseMember, raw, first, rest, Nat.not_lt.mpr (len ▸ cap), bind, Except.bind, pure, Except.pure])
  have values : expandTags #[] ts = .ok out.toArray := expand meaning
  simp [decode, parsed, values, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Compression.Snappy.Complete

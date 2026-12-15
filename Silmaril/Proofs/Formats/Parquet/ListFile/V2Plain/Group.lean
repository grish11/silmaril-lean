module

public import Silmaril.Formats.Parquet.ListFile.V2Plain.Wire
import Silmaril.Formats.Parquet.ListPage.V2Plain.Thms
import Silmaril.Formats.Parquet.Footer.Thms

namespace Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain

open Silmaril.Formats Parquet ListFile.V2Plain

variable {l : ListFile.Limits} {src : Bytes} {s : Footer.Span} {pos stop : Nat} {ps : Pages}

public theorem frame_read {x : ListPage.V2Plain.Result} (inside : s.stop ≤ src.length)
    (h : FrameRows l src s pos x) :
    ListPage.V2Plain.read l.framing l.page 0 src s pos = .ok x ∧ pos < s.stop := by
  obtain ⟨i, kind, plain, body⟩ := h.body
  obtain ⟨read, _, progress, bound⟩ :=
    ListPage.V2Plain.read_page inside h.header kind plain h.sizes h.cap h.crc body
  rw [← h.status, ← h.slots] at read
  exact ⟨read, Nat.lt_of_lt_of_le progress bound⟩

public theorem walk (inside : s.stop ≤ src.length) (chain : Chain l src s pos stop ps) (k fuel : Nat) :
    pages l src s k pos (ps.length + fuel) =
      (pages l src s (k + ps.length) stop fuel).map (ps ++ ·) := by
  induction chain generalizing k with
  | nil pos =>
    simp only [List.length_nil, Nat.zero_add, Nat.add_zero]
    cases pages l src s k pos fuel <;> rfl
  | @cons pos stop x ps here more ih =>
    obtain ⟨read, lt⟩ := frame_read inside here
    rw [List.length_cons, Nat.succ_add, pages]
    simp only [Nat.ne_of_lt lt, ↓reduceIte, read, Except.mapError, bind, Except.bind, ih,
      show k + 1 + ps.length = k + (ps.length + 1) by omega]
    cases pages l src s (k + (ps.length + 1)) stop fuel <;> rfl

public theorem all_slots (chain : Chain l src s pos stop ps) :
    groupSlots ps = (groupRows ps).flatMap ListPage.rowEvents := by
  induction chain with
  | nil => rfl
  | cons h _ ih => simpa [groupSlots, groupRows, h.slots, List.flatMap_append] using ih

public theorem complete (inside : s.stop ≤ src.length) (chain : Chain l src s pos s.stop ps)
    (cap : ps.length ≤ l.framing.maxPages) :
    pages l src s 0 pos l.framing.maxPages = .ok ps := by
  have done (k fuel : Nat) : pages l src s k s.stop fuel = .ok [] := by cases fuel <;> simp [pages, pure, Except.pure]
  simpa [Nat.add_sub_of_le cap, done, Except.map] using walk inside chain 0 (l.framing.maxPages - ps.length)

variable {caps : Limits} {r : Root} {g : Footer.RowGroup} {c : Footer.ColumnChunk}

public theorem span {n : Names} {start : Nat} (h : Local n start g c s) :
    Page.columnSpan start c.metadata = some s := by
  obtain ⟨_, _, _, _, dict, _⟩ := h.profile
  simpa [Page.columnSpan, dict] using Footer.checkDataSpan_some_iff.mpr h.interval

public theorem inside (o : Origin caps r) (local_ : Local o.names o.footer.start g c s) :
    s.stop ≤ o.bytes.length := by
  have := local_.interval
  have := o.framed.stop
  have := o.framed.nonempty
  omega

public theorem group_read (o : Origin caps r) (w : o.Group g ps) :
    readGroup caps.file o.bytes o.footer.start g = .ok ps ∧
      groupSlots ps = (groupRows ps).flatMap ListPage.rowEvents ∧
      (groupRows ps).length = g.numRows.toNat ∧ (groupSlots ps).length = slotCount g := by
  obtain ⟨c, s, h, chain, cap, rows, slots⟩ := w
  have all := complete (inside o h) chain cap
  refine ⟨?_, all_slots chain, by omega, by simp [slotCount, h.column, ← slots]⟩
  simp [readGroup, h.column, h.profile, span h, all, rows, slots, bind, Except.bind, pure, Except.pure]

public theorem page_error (o : Origin caps r) (h : Local o.names o.footer.start g c s)
    (before : Chain caps.file o.bytes s s.start pos ps)
    (room : ps.length < caps.file.framing.maxPages) (atPage : pos < s.stop)
    {reason : ListPage.V2Plain.Failure}
    (bad : ListPage.V2Plain.read caps.file.framing caps.file.page 0 o.bytes s pos = .error reason) :
    readGroup caps.file o.bytes o.footer.start g = .error (.page ps.length pos reason) := by
  let fuel := caps.file.framing.maxPages - ps.length - 1
  have take := walk (inside o h) before 0 (fuel + 1)
  rw [show ps.length + (fuel + 1) = caps.file.framing.maxPages by omega, Nat.zero_add, pages] at take
  simp only [Nat.ne_of_lt atPage, ↓reduceIte, bad, Except.map, Except.mapError, bind, Except.bind] at take
  simp [readGroup, h.column, h.profile, span h, take, bind, Except.bind]

end Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain

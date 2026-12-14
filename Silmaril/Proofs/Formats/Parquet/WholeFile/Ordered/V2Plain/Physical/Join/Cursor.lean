module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.Defs
import all Silmaril.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Defs
import all Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Projection.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join

open Silmaril.Formats.Parquet.RecursiveSchema
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join
open Tree.Occurrences Tree.Rows.Projection
open Tree.Physical.Rows (Payload Value cells Row)
open ListPath.Rows (Atom)

private abbrev Leaf := Repeated.Leaf Tree.Physical.Kind
private abbrev Window := Slice Payload

/-- The cursor suffix and the projection accumulator describe complementary
pieces of the same original tape. -/
private def Remaining (n : Nat) (l : Leaf) (s : Window) : Prop :=
  s.start + n = s.stop ∧ Column s.stop l s.tape

private def past (s : Window) := (s.tape.atoms.take s.start).reverse

variable {widths : Array Nat} {depth budget : Nat} {l : Leaf} {s : Window}

private theorem seek_flat {t : Tape Payload} (fits : ∀ a ∈ t.atoms, Fits l a) (i n : Nat) :
    (seek t 0 i n).val = i := by
  cases n with
  | zero => simp [seek]
  | succ n =>
    have flat : t.slots[i]?.any (fun e => 0 < e.atom.repetition) = false := by
      cases atSlot : t.slots[i]? with
      | none => rfl
      | some e =>
        have mem : e.atom ∈ t.atoms := by
          exact List.mem_map.mpr ⟨e, List.mem_of_getElem? (by simpa using atSlot), rfl⟩
        have rep : e.atom.repetition = 0 := by
          generalize e.atom = a at *
          cases fits a mem <;> rfl
        simp [rep]
    rw [seek, flat]
    rfl

private theorem advance {n : Nat} (h : Remaining (n + 1) l s) :
    ∃ head tail e, s.take 0 = some (head, tail) ∧ Remaining n l tail ∧
      head.first = some e ∧ head.stop = head.start + 1 ∧ Fits l e.atom ∧
      past tail = e.atom :: past s ∧ tail.tape = s.tape := by
  obtain ⟨len, size, fits⟩ := h
  have lt : s.start < s.stop := by omega
  have hi : s.start < s.tape.slots.size := by omega
  let e := s.tape.slots[s.start]
  let head : Window := ⟨s.tape, s.start, s.start + 1, by omega, by omega⟩
  let tail : Window := ⟨s.tape, s.start + 1, s.stop, by omega, s.within⟩
  have next := seek_flat fits (s.start + 1) (s.stop - (s.start + 1))
  have ha : s.start < s.tape.atoms.length := by simpa [Tape.atoms] using hi
  have atom : s.tape.atoms[s.start] = e.atom := by simp [Tape.atoms, e]
  refine ⟨head, tail, e, ?_, ⟨by simp only [tail]; omega, size, fits⟩, ?_, rfl,
    fits _ (atom ▸ List.getElem_mem ha), ?_, rfl⟩
  · simp [Slice.take, lt, next, head, tail]
  · simp [Slice.first, head, hi, e]
  · simp [past, tail, List.take_succ_eq_append_getElem ha, atom]

private theorem cell {e : Addressed Payload} (first : s.first = some e) (one : s.stop = s.start + 1)
    (fits : Fits l e.atom) (p : Position) (i : Nat) (acc : Traces Payload) :
    buildField cells widths budget (depth + 1) p 0 0 (.leaf l) [s] = .ok (e.atom.word.map Value.leaf) ∧
    cellFor cells emit widths (depth + 1) {} (.leaf l) i (e.atom.word.map Value.leaf) acc =
      emit acc i e.atom := by
  simp only [buildField, first, one]
  generalize e.atom = a at *
  cases fits with
  | null optional => simp [cellFor, optional, pure, Except.pure]
  | present word typed => simp [cellFor, cells, typed, pure, Except.pure]

private theorem push (pre : List (List (Atom Payload))) (a : Atom Payload) (xs : List (Atom Payload))
    (rest : List (List (Atom Payload))) (acc : Traces Payload) (h : acc.toList = pre ++ xs :: rest) :
    ∃ next, emit acc pre.length a = some next ∧ next.toList = pre ++ (a :: xs) :: rest := by
  have lt : pre.length < acc.size := by
    have := congrArg List.length h
    simp at this
    omega
  simp only [emit, lt, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  rw [Array.toList_modify, h]
  clear h lt
  induction pre with
  | nil => rfl
  | cons hd tl ih => simpa using congrArg (List.cons hd) ih

variable {ls : List Leaf} {ws : List Window} {n : Nat}

/-- Both passes visit fields in lockstep. The accumulator prefix
contains the fields already advanced in this row. -/
private theorem rowStep (aligned : List.Forall₂ (Remaining (n + 1)) ls ws)
    (single : ∀ l ∈ ls, width widths (.leaf l) = 1)
    (p : Position) (pre : List (List (Atom Payload))) (acc : Traces Payload)
    (consumed : acc.toList = pre ++ ws.map past) :
    ∃ parts : List (Window × Window), ∃ row next,
      List.Forall₂ (fun w pair => w.take 0 = some pair) ws parts ∧
      List.Forall₂ (Remaining n) ls (parts.map Prod.snd) ∧
      (parts.map Prod.snd).map Slice.tape = ws.map Slice.tape ∧
      buildFields (buildField cells widths budget (depth + 1) p 0 0) widths p (ls.map .leaf)
        (parts.map Prod.fst) = .ok row ∧
      fields (cellFor cells emit widths (depth + 1) {}) widths (ls.map .leaf) row pre.length acc = some next ∧
      next.toList = pre ++ (parts.map Prod.snd).map past := by
  induction aligned generalizing pre acc with
  | nil => exact ⟨[], [], acc, .nil, .nil, rfl, rfl, rfl, consumed⟩
  | @cons l s ls ws ready more ih =>
    rw [List.forall_mem_cons] at single
    obtain ⟨head, tail, e, take, remaining, first, one, fits, advanced, tape⟩ := advance ready
    obtain ⟨built, projected⟩ := cell (widths := widths) (budget := budget) (depth := depth)
      first one fits p pre.length acc
    obtain ⟨mid, emitted, moved⟩ := push pre e.atom (past s) (ws.map past) acc consumed
    obtain ⟨parts, row, next, split, ready, tapes, build, project, done⟩ :=
      ih single.2 (pre ++ [past tail]) mid (by simpa [advanced] using moved)
    refine ⟨(head, tail) :: parts, (e.atom.word.map Value.leaf) :: row, next, .cons take split, .cons remaining ready,
      by simp only [List.map_cons, tape, tapes], ?_, ?_, by simpa using done⟩
    · simp [buildFields, single.1, built, build, bind, Except.bind, pure, Except.pure]
    · simpa [fields, projected, emitted, single.1] using project

private theorem together (p : Position) (nonempty : ws ≠ []) {parts : List (Window × Window)}
    (steps : List.Forall₂ (fun w pair => w.take 0 = some pair) ws parts) :
    takeTogether p none 0 ws = .ok (some (parts.map Prod.fst, parts.map Prod.snd)) := by
  cases steps with
  | nil => contradiction
  | @cons first pair rest parts take more =>
    obtain ⟨front, back⟩ := pair
    simp only [takeTogether, take]
    have collect (f : Window → Except Fault (Window × Window))
        (step : ∀ w pair, w.take 0 = some pair → f w = .ok pair) :
        (rest.mapM f >>= fun xs => pure (some (front :: xs.map Prod.fst, back :: xs.map Prod.snd))) =
          .ok (some (front :: parts.map Prod.fst, back :: parts.map Prod.snd)) := by
      suffices rest.mapM f = .ok parts by rw [this]; rfl
      clear nonempty
      induction more with
      | nil => rfl
      | cons h _ ih => simp [List.mapM_cons, step _ _ h, ih, bind, Except.bind, pure, Except.pure]
    apply collect
    intro w pair h
    simp only [h]

private theorem finished (h : List.Forall₂ (Remaining 0) ls ws) :
    ws.all Slice.empty = true ∧ (ws.map past).map List.reverse = (ws.map Slice.tape).map Tape.atoms := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | @cons l s ls ws ready rest ih =>
    have stop : s.start = s.stop := ready.1
    have last : s.start = s.tape.atoms.length := by simp [Tape.atoms, ready.2.1, stop]
    simp only [List.all_cons, List.map_cons, ih.1, ih.2]
    exact ⟨by simp [Slice.empty, stop], by simp [past, last]⟩

private theorem walk (nonempty : ls ≠ []) (single : ∀ l ∈ ls, width widths (.leaf l) = 1)
    (aligned : List.Forall₂ (Remaining n) ls ws)
    (expected index : Nat) (rev : List Row) (acc : Traces Payload) (consumed : acc.toList = ws.map past) :
    ∃ rows out, rows.length = n ∧
      buildRows cells widths budget (depth + 1) (ls.map .leaf) expected n index ws rev = .ok (rev.reverse ++ rows) ∧
      foldFor cells emit widths (depth + 1) (ls.map .leaf) rows acc = some out ∧
      out.toList.map List.reverse = (ws.map Slice.tape).map Tape.atoms := by
  induction n generalizing ws index rev acc with
  | zero =>
    obtain ⟨empty, done⟩ := finished aligned
    exact ⟨[], acc, rfl, by simp [buildRows, empty], rfl, by rw [consumed, done]⟩
  | succ n ih =>
    let p : Position := ⟨index, []⟩
    obtain ⟨parts, row, next, split, ready, tapes, build, project, seen⟩ :=
      rowStep (budget := budget) (depth := depth) aligned single p [] acc consumed
    have hasColumns : ws ≠ [] := by
      intro nil
      have := aligned.length_eq
      simp [nil] at this
      exact nonempty this
    have take := together p hasColumns split
    obtain ⟨rows, out, len, read, fold, complete⟩ := ih ready (index + 1) (row :: rev) next seen
    refine ⟨row :: rows, out, by simp [len], ?_, ?_, by rw [complete, tapes]⟩
    · dsimp only [p] at take build
      simp only [buildRows, take, bind, Except.bind, build, read, List.reverse_cons, List.append_assoc,
        List.singleton_append]
    · unfold foldFor at fold ⊢
      simp only [List.length_nil] at project
      simp only [List.foldlM_cons, project, Option.bind_some, bind, fold]

public theorem flat_join {leaves : List (Repeated.Leaf Tree.Physical.Kind)} {ts : Array (Tape Payload)}
    (nonempty : leaves ≠ []) (single : ∀ l ∈ leaves, width widths (.leaf l) = 1) (positive : 0 < depth)
    (aligned : List.Forall₂ (Column n) leaves ts.toList) (bounded : Tree.Rows.slotCount ts ≤ budget) :
    ∃ out, Tree.Rows.joinFor cells widths budget depth (leaves.map .leaf) n ts = .ok out := by
  cases depth with
  | zero => omega
  | succ d =>
    have ready : List.Forall₂ (Remaining n) leaves (ts.toList.map Tape.full) := by
      generalize ts.toList = tapes at aligned ⊢
      clear nonempty single
      induction aligned with
      | nil => exact .nil
      | cons h _ ih => exact .cons ⟨by simp [Tape.full, h.1], by simpa [Tape.full, h.1] using h⟩ ih
    have initial : (Array.replicate ts.size ([] : List (Atom Payload))).toList =
        (ts.toList.map Tape.full).map past := by
      simp [List.map_map, Function.comp_def, past, Tape.full]
      apply List.ext_getElem <;> simp
    obtain ⟨rows, out, count, build, fold, done⟩ :=
      walk (depth := d) (budget := budget) nonempty single ready n 0 [] _ initial
    have assembled : assembleFor cells widths budget (d + 1) (leaves.map .leaf) n ts = .ok rows := build
    have recovered : out.map List.reverse = ts.map Tape.atoms := by
      apply Array.toList_inj.mp
      simpa [Function.comp_def, Tape.full] using done
    have exact : traceFor cells widths ts.size (d + 1) (leaves.map .leaf) rows = some (ts.map Tape.atoms) := by
      simp [traceFor, fold, recovered]
    simp only [Tree.Rows.joinFor, bounded, assembled, count, exact, ↓reduceDIte]
    exact ⟨_, rfl⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join

module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Column
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Reader.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Open.Thms
import Silmaril.Formats.Parquet.Snapshot.Footer.Thms
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.Reader.Thms
import Silmaril.Semantics.Relational.Table.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open WholeFile.Ordered.V2SplitInt64 (Schema Cell leaf Bindings bindLeaves Root policy)
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain (sequenceFin_complete)

variable {l : Limits} {r : Root}

section Footer
variable (f : Origin l r)

private def bindingAt {s : Snapshot.Checked} (md : s.metadata = f.metadata) : Bindings s f.schema :=
  fun i => ⟨i.val, leaf (f.schema.kind i), by rw [md, ← List.getElem?_tail]; simp [f.leaves], rfl, rfl, rfl⟩

private theorem bound {s : Snapshot.Checked} (md : s.metadata = f.metadata) :
    bindLeaves s f.schema = .ok (bindingAt f md) := by
  obtain ⟨root, leaves, shape, _, _, _, arity, pos, names, typed⟩ := f.valid.schema
  have flat : FlatProjection.Events.FlatSchema s.metadata.schema := by
    refine ⟨root, leaves, by rw [md, shape], arity, names, ?_⟩
    intro e he
    obtain ⟨t, rest⟩ := typed e he
    exact ⟨by simp [t], rest⟩
  have width : s.metadata.schema.tail.length = f.schema.width := by simp [md, f.leaves]
  have nonzero : f.schema.width ≠ 0 := by rw [← width, md, shape]; exact Nat.ne_of_gt pos
  simp only [bindLeaves, nonzero, width, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  apply sequenceFin_complete
  intro i
  have b := FlatProjection.Events.bindColumn_complete flat (bindingAt f md i)
  simp [b, show (bindingAt f md i).columnOrdinal = i.val from rfl, Except.mapError, bind, Except.bind,
    pure, Except.pure]

private theorem position {g : Footer.RowGroup} (mem : g ∈ f.metadata.rowGroups)
    {cs : Scan.Columns f.schema Cell} (gw : GroupWire l f.bytes f.schema g cs) (i : Fin f.schema.width) :
    ∃ c, g.columns[i.val]? = some c ∧ c.metadata.pathInSchema = [(f.schema.kind i).1] ∧
      c.metadata.physicalType = .int64 ∧ Footer.ColumnBounds f.footer.start c ∧
      Footer.DataInterval f.footer.start c.metadata.dataPageOffset c.metadata.totalCompressedSize ∧
      Chunk l.page l.column f.bytes (f.schema.kind i).2 g c.metadata (cs.values i) := by
  obtain ⟨c, loc, w⟩ := gw.2.2 i
  obtain ⟨_, _, paths, bounds⟩ := f.valid.groups _ mem
  have pos : f.metadata.schema.tail[i.val]? = some (leaf (f.schema.kind i)) := by simp [f.leaves]
  have pair := congrArg (fun xs => xs[i.val]?) paths
  simp only [List.getElem?_map, loc, pos, Option.map_some, Option.some.injEq, Prod.mk.injEq] at pair
  have fits := bounds c (List.mem_of_getElem? loc)
  have span := fits.2.2.1
  rw [w.dictionary] at span
  exact ⟨c, loc, pair.1, pair.2, fits, span, w⟩

public theorem opened (f : Origin l r) :
    ∃ s, Snapshot.check (Failure := Error) l.snapshot f.bytes = .ok s ∧
      s.bytes = f.bytes ∧ s.footer = f.footer ∧ s.metadata = f.metadata ∧
      ∃ bs, bindLeaves s f.schema = .ok bs ∧
        ∀ i, (bs i).columnOrdinal = i.val ∧ (bs i).leaf = leaf (f.schema.kind i) := by
  have wire : Footer.Wire.Compatible.MetadataWire (fun _ => .int64)
      ⟨Footer.fileBytes f.bytes f.footer.start f.footer.stop, l.snapshot.footer.compact, l.snapshot.footer.varintMode⟩
      0 (Footer.footerLength f.bytes) f.metadata := by
    cases r with
    | strict => exact Footer.Wire.Compatible.ofStrict f.wire
    | compatible => exact f.wire
  obtain ⟨s, checked, bytes, footer, md⟩ :=
    Snapshot.check_flat_typed (Failure := Error) f.framed (Footer.Wire.Compatible.readMetadataPrefix wire) f.valid
  exact ⟨s, checked, bytes, footer, md, bindingAt f md, bound f md, fun _ => ⟨rfl, rfl⟩⟩

private theorem readAt {s : Snapshot.Checked} (src : s.bytes = f.bytes) (ft : s.footer = f.footer)
    {bs : Bindings s f.schema} (bound : ∀ i, (bs i).columnOrdinal = i.val ∧ (bs i).leaf = leaf (f.schema.kind i))
    {j : Nat} {g : Footer.RowGroup} (found : s.groupAt j = some g) (mem : g ∈ f.metadata.rowGroups)
    {cs : Scan.Columns f.schema Cell} (gw : GroupWire l f.bytes f.schema g cs) (i : Fin f.schema.width) :
    FlatColumn.readColumnFor .lz4Raw (bs i) l.column policy (boundedPage l.page l.column (f.schema.kind i).2) j =
      .ok (cs.values i) := by
  obtain ⟨c, loc, path, physical, fits, _, w⟩ := position f mem gw i
  obtain ⟨ordinal, decl⟩ := bound i
  exact (column (bs i) (by rw [decl]; rfl) found (ordinal ▸ loc) path physical (ft ▸ fits) (src ▸ w)).1

end Footer

variable (f : File l r)

public theorem chunk_at (j : Nat) (hj : j < f.groups.length) (i : Fin f.schema.width) :
    let g := f.metadata.rowGroups[j]'(f.ordered.length_eq.symm ▸ hj)
    ∃ c, g.columns[i.val]? = some c ∧ c.metadata.pathInSchema = [(f.schema.kind i).1] ∧
      c.metadata.physicalType = .int64 ∧ Footer.ColumnBounds f.footer.start c ∧
      Footer.DataInterval f.footer.start c.metadata.dataPageOffset c.metadata.totalCompressedSize ∧
      Chunk l.page l.column f.bytes (f.schema.kind i).2 g c.metadata (f.groups[j].values i) := by
  have h := f.ordered.length_eq.symm ▸ hj
  exact position f.toOrigin (List.getElem_mem h) (f.ordered.get h hj) i

public theorem columns :
    ∃ s, Snapshot.check (Failure := Error) l.snapshot f.bytes = .ok s ∧
      s.bytes = f.bytes ∧ s.footer = f.footer ∧ s.metadata = f.metadata ∧
      ∃ bs, bindLeaves s f.schema = .ok bs ∧
        (∀ i, (bs i).columnOrdinal = i.val ∧ (bs i).leaf = leaf (f.schema.kind i)) ∧
        ∀ j (hj : j < f.groups.length) i,
          FlatColumn.readColumnFor .lz4Raw (bs i) l.column policy (boundedPage l.page l.column (f.schema.kind i).2) j =
            .ok (f.groups[j].values i) := by
  obtain ⟨s, checked, bytes, footer, md, bs, binds, pos⟩ := opened f.toOrigin
  refine ⟨s, checked, bytes, footer, md, bs, binds, pos, ?_⟩
  intro j hj i
  have h := f.ordered.length_eq.symm ▸ hj
  have found : s.groupAt j = some f.metadata.rowGroups[j] := by
    rw [(Snapshot.check_groups checked).2, md, List.getElem?_eq_getElem h]
  exact readAt f.toOrigin bytes footer pos found (List.getElem_mem h) (f.ordered.get h hj) i

private theorem assemble {s : Snapshot.Checked} {schema : Schema} (bs : Bindings s schema)
    (j : Nat) (g : Footer.RowGroup) (cols : Scan.Columns schema Cell)
    (rows : cols.rowCount = g.numRows.toNat) (cells : cols.rowCount * schema.width ≤ l.maxGroupCells)
    (each : ∀ i, FlatColumn.readColumnFor .lz4Raw (bs i) l.column policy (boundedPage l.page l.column (schema.kind i).2) j = .ok (cols.values i)) :
    group l bs j g = .ok cols.toRows := by
  have seq := sequenceFin_complete (fun i => congrArg (Except.mapError (fun e => (.column e : Error))) (each i))
  change _ = Except.ok (ε := Error) cols.values at seq
  simp only [group, ← rows, Nat.not_lt.mpr cells, ↓reduceIte, seq, bind, Except.bind,
    dite_eq_left cols.length_eq, pure, Except.pure]

/-- The same bounded prefix traversal serves successful EOS and first failure. -/
private theorem reads (src : Origin l r) {s : Snapshot.Checked} (bytes : s.bytes = src.bytes)
    (footer : s.footer = src.footer) {bs : Bindings s src.schema}
    (pos : ∀ i, (bs i).columnOrdinal = i.val ∧ (bs i).leaf = leaf (src.schema.kind i))
    (lookup : ∀ k, s.groupAt k = src.metadata.rowGroups[k]?)
    {j : Nat} (hj : j ≤ src.metadata.rowGroups.length) {done : List (Scan.Columns src.schema Cell)}
    (earlier : List.Forall₂ (GroupWire l src.bytes src.schema) (src.metadata.rowGroups.take j) done) :
    (List.range j).mapM (s.readGroup (fun _ => group l bs)) = .ok (done.map AlignedColumns.toRows) := by
  have length : done.length = j := by simpa [Nat.min_eq_left hj] using earlier.length_eq.symm
  apply List.mapM_eq_ok_iff_forall₂.mpr
  apply List.forall₂_of_length_eq_of_get (by simp [length])
  intro k _ hk
  simp only [List.get_eq_getElem, List.getElem_range, List.getElem_map]
  have hd : k < done.length := by simpa using hk
  have hm : k < src.metadata.rowGroups.length := by omega
  have w := earlier.get (earlier.length_eq.symm ▸ hd) hd
  simp only [List.get_eq_getElem, List.getElem_take] at w
  have found := (lookup k).trans (List.getElem?_eq_getElem hm)
  exact (s.readGroup_ok_iff _ _ _).mpr ⟨_, found,
    assemble bs k _ _ w.1 w.2.1 (readAt src bytes footer pos found (List.getElem_mem hm) w),
    (AlignedColumns.length_toRows _).trans w.1⟩

private theorem through_eos {schema : Schema} {read : Nat → Except (Snapshot.Error Error) (Reader.RowGroup schema Cell)}
    {js : List Nat} {rs : List (Reader.RowGroup schema Cell)} (h : js.mapM read = .ok rs) :
    Reader.denoteGroups read js = (rs, .eos) := by
  have pairs := List.mapM_eq_ok_iff_forall₂.mp h
  clear h
  induction pairs with
  | nil => rfl
  | cons first _ ih => simp [Reader.denoteGroups, first, ih]

private theorem first_error {schema : Schema} {bytes : Bytes} {s : Snapshot.Checked} {bs : Bindings s schema}
    (size : bytes.length ≤ l.maxFileBytes) (checked : Snapshot.check (Failure := Error) l.snapshot bytes = .ok s)
    (fit : Fits l schema s.metadata) (binds : bindLeaves s schema = .ok bs)
    {before after : List Nat} {j : Nat} {groups : List (Scan.Columns schema Cell)} {reason : Snapshot.Error Error}
    (order : List.range s.groupCount = before ++ j :: after)
    (earlier : before.mapM (s.readGroup (fun _ => group l bs)) = .ok (groups.map AlignedColumns.toRows))
    (failed : s.readGroup (fun _ => group l bs) j = .error reason) :
    readAll l schema bytes = .ok ⟨schema, ⟨groups, .readError reason⟩⟩ := by
  let read := s.readGroup (fun _ => group l bs)
  have stop {js : List Nat} {rs : List (Reader.RowGroup schema Cell)}
      (pairs : List.Forall₂ (fun i rows => read i = .ok rows) js rs) :
      Reader.denoteGroups read (js ++ j :: after) = (rs, .readError reason) := by
    induction pairs with
    | nil => simp [Reader.denoteGroups, read, failed]
    | cons h _ ih => simp [Reader.denoteGroups, h, ih]
  have result := stop (List.mapM_eq_ok_iff_forall₂.mp earlier)
  rw [← order] at result
  unfold read at result
  simp only [readAll, Nat.not_lt.mpr size, checked, ite_eq_left fit, ↓reduceIte, binds,
    Snapshot.Checked.readAll, Reader.readAll_opened]
  simp [Snapshot.Checked.source, result, List.map_map, Function.comp_def]

public theorem prefix_error (src : Origin l r) (size : src.bytes.length ≤ l.maxFileBytes)
    (fit : Fits l src.schema src.metadata) {j : Nat} (hj : j < src.metadata.rowGroups.length)
    {done : List (Scan.Columns src.schema Cell)}
    (earlier : List.Forall₂ (GroupWire l src.bytes src.schema) (src.metadata.rowGroups.take j) done)
    {reason : Error}
    (failed : ∀ (s : Snapshot.Checked) (bs : Bindings s src.schema),
      s.bytes = src.bytes → s.footer = src.footer → s.metadata = src.metadata →
      (∀ i, (bs i).columnOrdinal = i.val ∧ (bs i).leaf = leaf (src.schema.kind i)) →
      s.groupAt j = some src.metadata.rowGroups[j] → group l bs j src.metadata.rowGroups[j] = .error reason) :
    done.length = j ∧ readAll l src.schema src.bytes = .ok ⟨src.schema, ⟨done, .readError (.decode j reason)⟩⟩ := by
  obtain ⟨s, checked, bytes, footer, md, bs, binds, pos⟩ := opened src
  have ⟨count, lookup⟩ := Snapshot.check_groups checked
  rw [md] at count lookup
  have length : done.length = j := by simpa [Nat.min_eq_left hj.le] using earlier.length_eq.symm
  refine ⟨length, first_error (before := List.range j) (j := j)
    (after := (List.range s.groupCount).drop (j + 1)) size checked (md ▸ fit) binds ?_ ?_ ?_⟩
  · have idx : j < (List.range s.groupCount).length := by simpa [count]
    have split := (List.take_append_drop j (List.range s.groupCount)).symm
    rw [List.take_range, Nat.min_eq_left (by omega), List.drop_eq_getElem_cons idx, List.getElem_range] at split
    exact split
  · exact reads src bytes footer pos lookup hj.le earlier
  · have found := (lookup j).trans (List.getElem?_eq_getElem hj)
    simp [Snapshot.Checked.readGroup, found, failed s bs bytes footer md pos found]

public theorem counts :
    f.groups.map (·.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      f.metadata.numRows = (f.denote.rows.length : Int) := by
  have aux {gs : List Footer.RowGroup} {cs : List (Scan.Columns f.schema Cell)}
      (all : List.Forall₂ (GroupWire l f.bytes f.schema) gs cs) (nonneg : ∀ g ∈ gs, 0 ≤ g.numRows) :
      cs.map (·.rowCount) = gs.map (·.numRows.toNat) ∧
        (gs.map (·.numRows)).sum = ((cs.map AlignedColumns.toRows).flatten.length : Int) := by
    induction all with
    | nil => simp
    | @cons g c gs cs w _ ih =>
      obtain ⟨sizes, total⟩ := ih (fun t ht => nonneg t (.tail _ ht))
      have := nonneg g (by simp)
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons, sizes, total,
        AlignedColumns.length_toRows, w.1, true_and]
      omega
  rw [f.valid.rows]
  exact aux f.ordered fun g mem => (f.valid.groups g mem).1

public theorem events (admit : f.admitted) :
    readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨f.groups, .eos⟩⟩ ∧
      (readAll l f.schema f.bytes).collect = .ok ⟨f.denote, .eos⟩ := by
  obtain ⟨s, checked, bytes, footer, md, bs, binds, pos⟩ := opened f.toOrigin
  obtain ⟨size, lookup⟩ := Snapshot.check_groups checked
  rw [md] at size lookup
  have all := reads f.toOrigin bytes footer pos lookup size.le (done := f.groups)
    (by rw [size, List.take_length]; exact f.ordered)
  have fit : Fits l f.schema s.metadata := by rw [md]; exact admit.2
  simp only [readAll, Nat.not_lt.mpr admit.1, checked, ite_eq_left fit, ↓reduceIte, binds]
  refine ⟨?_, s.collect_readAll_success _ _ all⟩
  rw [Snapshot.Checked.readAll, Reader.readAll_opened]
  simp [Snapshot.Checked.source, through_eos all, List.map_map, Function.comp_def]

public theorem budgets (admit : f.admitted) :
    f.bytes.length ≤ l.maxFileBytes ∧ f.groups.length ≤ l.maxGroups ∧
      f.denote.rows.length ≤ l.maxRows ∧ f.denote.rows.length * f.schema.width ≤ l.maxCells := by
  simpa only [File.admitted, Fits, f.ordered.length_eq, (counts f).2, Int.toNat_natCast] using admit

public theorem over_budget (other : Limits) (same : other.snapshot = l.snapshot)
    (short : ¬(f.bytes.length ≤ other.maxFileBytes ∧ Fits other f.schema f.metadata)) :
    readAll other f.schema f.bytes = .error (.input .budget) := by
  by_cases h : other.maxFileBytes < f.bytes.length
  · simp [readAll, h]
  obtain ⟨s, checked, _, _, md, _⟩ := opened f.toOrigin
  have no : ¬ Fits other f.schema s.metadata := fun ok => short ⟨Nat.le_of_not_gt h, md ▸ ok⟩
  simp only [readAll, h, same, checked, no, ↓reduceIte]

public theorem required (g : Scan.Columns f.schema Cell) (mem : g ∈ f.groups)
    (i : Fin f.schema.width) (req : (f.schema.kind i).2 = .required)
    (v : Option Int64) (hv : v ∈ g.values i) : v.isSome := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem mem
  have group := f.ordered.get (f.ordered.length_eq.symm ▸ hn) hn
  obtain ⟨_, _, chunk⟩ := group.2.2 i
  obtain ⟨_, _, _, slots, _, eq⟩ := chunk.pages
  erw [eq] at hv
  obtain ⟨xs, page, hx⟩ := List.mem_flatten.mp hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem page
  exact List.all_eq_true.mp (required_mask (slots.get (slots.length_eq.symm ▸ hj) hj) req) v hx

public theorem empty (admit : f.admitted) :
    (readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨[], .eos⟩⟩ ↔ f.metadata.rowGroups = []) ∧
    (f.denote.rows = [] ↔ f.metadata.numRows = 0) := by
  rw [(events f admit).1, (counts f).2]
  have size := f.ordered.length_eq
  simp [← List.length_eq_zero_iff, size]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw

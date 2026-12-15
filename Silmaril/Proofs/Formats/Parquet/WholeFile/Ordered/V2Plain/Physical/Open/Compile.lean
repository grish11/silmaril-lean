module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Items
import all Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Defs
import all Silmaril.Formats.Parquet.RecursiveSchema.Tree.Defs
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open

open Silmaril.Relational Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open
open RecursiveSchema
open RecursiveSchema.Repeated (entryAt readField readFields readRoot)

variable {s : Scan.Schema String WholeFile.Kind} {original : Array Entry}
  {r : ThriftCompact.Traversal.Reader} {depth : Nat}

private theorem entryAt_ok {n : Nat} {entry : Entry} (found : original[n]? = some entry)
    (err : Repeated.Error) : entryAt original n err = .ok ⟨entry, found⟩ := by
  unfold entryAt
  generalize original[n]? = o at *
  cases found
  rfl

private theorem primitive {i : Fin s.width} {item : Footer.ColumnOrder.Item}
    (found : original[i.val + 1]? = some (leaf (s.kind i), item))
    (bare : Unannotated (leaf (s.kind i), item)) :
    ∃ result, readField Tree.Physical.Kind r original (depth + 1) { allowNested := true } (i.val + 1) = .ok result ∧
      result.field = .leaf (Physical.Batch.primitive s i) ∧ result.next = i.val + 2 := by
  -- Expose only the positive-depth branch of the recursive field reader.
  delta readField
  dsimp only [Repeated.readField._f]
  simp only [entryAt_ok found]
  simp only [bind, Except.bind]
  unfold Physical.Batch.primitive
  generalize s.kind i = field at *
  obtain ⟨name, k⟩ := field
  cases k <;> rename_i layout <;> cases layout
  all_goals
    simp only [Repeated.checkRepetition, leaf, WholeFile.Kind.layout, WholeFile.Kind.physical,
      FlatColumn.Layout.repetition] at bare ⊢
    simp only [bare, ↓reduceDIte, Option.getD_none]
    exact ⟨_, rfl, rfl, rfl⟩

private theorem ordered
    (leaves : ∀ i : Fin s.width, ∃ item, original[i.val + 1]? = some (leaf (s.kind i), item) ∧
      Unannotated (leaf (s.kind i), item)) (count pos : Nat) (len : pos + count = s.width) :
    ∃ result, readFields (readField Tree.Physical.Kind r original (depth + 1) { allowNested := true })
      count (pos + 1) = .ok result ∧ result.fields = (Physical.Batch.fields s).drop pos ∧
      result.next = s.width + 1 := by
  induction count generalizing pos with
  | zero =>
    have endAt : pos = (Physical.Batch.fields s).length := by simpa [Physical.Batch.fields] using len
    exact ⟨_, rfl, by simp [endAt], by simp_all⟩
  | succ n ih =>
    let i : Fin s.width := ⟨pos, by omega⟩
    obtain ⟨item, atItem, bare⟩ := leaves i
    obtain ⟨⟨field, next, proof⟩, head, value, step⟩ := primitive (depth := depth) (r := r) atItem bare
    change next = pos + 2 at step
    subst next
    obtain ⟨tail, read, fields, finish⟩ := ih (pos + 1) (by omega)
    simp only [i] at head
    simp only [readFields, head, bind, Except.bind, read, pure, Except.pure]
    refine ⟨_, rfl, ?_, finish⟩
    change field :: tail.fields = _
    change field = _ at value
    rw [value, fields, List.drop_eq_getElem_cons (show pos < (Physical.Batch.fields s).length by
      simp only [Physical.Batch.fields, List.length_map, List.length_ofFn]; exact i.isLt)]
    simp [Physical.Batch.fields, i]

private theorem root_complete {root : Footer.SchemaElement} {item : Footer.ColumnOrder.Item}
    (found : original[0]? = some (root, item)) (bare : Unannotated (root, item))
    (group : root.physicalType = none ∧ root.typeLength = none)
    (rep : root.repetition = none ∨ root.repetition = some .required)
    (children : root.numChildren = some (s.width : Int)) (positive : 0 < s.width)
    (length : original.size = s.width + 1)
    (leaves : ∀ i : Fin s.width, ∃ item, original[i.val + 1]? = some (leaf (s.kind i), item) ∧
      Unannotated (leaf (s.kind i), item)) :
    ∃ result, readRoot Tree.Physical.Kind r original (depth + 1) true = .ok result ∧
      result.val.2 = Physical.Batch.fields s := by
  obtain ⟨parsed, read, values, next⟩ := ordered (depth := depth) (r := r) leaves s.width 0 (by simp)
  obtain ⟨ty, size, repetition, name, arity⟩ := root
  change arity = _ at children
  subst arity
  change ty = none ∧ size = none at group
  rw [List.drop_zero] at values
  have pos : (0 : Int) < s.width := by omega
  have last : parsed.next = original.size := next.trans length.symm
  simp only [readRoot, entryAt_ok found, bind, Except.bind, bare, ↓reduceDIte]
  simp only [group, rep, ↓reduceDIte, pos,
    Int.toNat_natCast, read, last, pure, Except.pure]
  exact ⟨_, rfl, values⟩

variable {limits : Int32ByteArrayGroup.Limits} {file : File limits} {snapshot : Snapshot.Checked}

public theorem compile_complete (bytes : snapshot.bytes = file.bytes) (span : snapshot.footer = file.footer)
    (md : snapshot.metadata = file.metadata) (plain : UnannotatedSchema file) :
    ∃ compiled, Tree.Physical.compile limits.snapshot snapshot = .ok compiled ∧
      compiled.schema.fields = Physical.Batch.fields file.schema := by
  obtain ⟨container, raw, items, len, bare⟩ := readItems_complete bytes span plain
  obtain ⟨root, ls, schema, ty, size, rep, children, pos, _⟩ := file.validated.schema
  have leaves : ls = List.ofFn (fun i => leaf (file.schema.kind i)) := by simpa [schema] using file.leaves
  have width : ls.length = file.schema.width := by simp [leaves]
  have aligned : snapshot.metadata.schema.length = raw.length := by rw [md, len]
  let original := entries snapshot raw
  have rawLen : raw.length = file.schema.width + 1 := by rw [len, schema, List.length_cons, width]
  have extent : original.size = file.schema.width + 1 := by simp [original, entries, aligned, rawLen]
  have entry (n : Nat) (h : n < raw.length) :
      original[n]? = some (snapshot.metadata.schema[n]'(aligned.symm ▸ h), raw[n]) := by
    simp [original, entries, aligned, h]
  have first : original[0]? = some (root, raw[0]'(by omega)) := by
    simpa [md, schema] using entry 0 (by omega)
  have columns : ∀ i : Fin file.schema.width, ∃ item, original[i.val + 1]? = some (leaf (file.schema.kind i), item) ∧
      Unannotated (leaf (file.schema.kind i), item) := by
    intro i
    have h : i.val + 1 < raw.length := by omega
    exact ⟨raw[i.val + 1], by simpa [md, schema, leaves] using entry (i.val + 1) h, bare _ (List.getElem_mem h)⟩
  have depth := file.validated.depthFits
  obtain ⟨d, hd⟩ : ∃ d, limits.snapshot.maxSchemaDepth - 1 = d + 1 := ⟨limits.snapshot.maxSchemaDepth - 2, by omega⟩
  have parsed : ∃ result, readRoot Tree.Physical.Kind (Footer.ColumnOrder.footerReader limits.snapshot.footer snapshot)
      original (limits.snapshot.maxSchemaDepth - 1) true = .ok result ∧ result.val.2 = Physical.Batch.fields file.schema := by
    rw [hd]
    exact root_complete first (bare _ (List.getElem_mem _)) ⟨ty, size⟩ rep (by rwa [width] at children)
      (by omega) extent columns
  obtain ⟨⟨⟨head, fields⟩, proof⟩, read, eq⟩ := parsed
  have inner : ∃ result, Repeated.compileFor Tree.Physical.Kind limits.snapshot snapshot true = .ok result ∧
      result.fields = Physical.Batch.fields file.schema := by
    unfold Repeated.compileFor
    split
    · rename_i cause failed
      rw [items] at failed
      contradiction
    · rename_i field list ok
      cases Except.ok.inj (items.symm.trans ok)
      dsimp only [original] at read
      simp only [aligned, ↓reduceDIte, read, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl, eq⟩
  obtain ⟨result, checked, fields⟩ := inner
  simp only [Tree.Physical.compile, Tree.compileFor, checked, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl, fields⟩

public theorem openFile_complete (plain : UnannotatedSchema file) :
    ∃ opened, Tree.Physical.openFile limits.snapshot file.bytes = .ok opened ∧
      opened.schema.schema.fields = Physical.Batch.fields file.schema := by
  obtain ⟨snap, check, bytes, span, md⟩ := snapshot_complete file
  obtain ⟨compiled, compile, fields⟩ := compile_complete bytes span md plain
  unfold Tree.Physical.openFile Tree.openFileFor
  split
  · rename_i cause failed
    rw [check] at failed
    contradiction
  · rename_i cause failed
    rw [check] at failed
    contradiction
  · rename_i original ok
    cases Except.ok.inj (check.symm.trans ok)
    unfold Tree.Physical.compile at compile
    simp only [compile, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl, fields⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open

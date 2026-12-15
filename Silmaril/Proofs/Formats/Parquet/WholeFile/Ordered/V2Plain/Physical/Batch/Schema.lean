module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Defs
import Mathlib.Data.List.FinRange

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch

open Silmaril.Relational Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch
open RecursiveSchema
open Arrow.RecursiveSchema.Stream.Events (declarations fieldName)
open Arrow.RecursiveSchema.Stream.Events.ToIpc (schemaOfFor)

variable {s : Scan.Schema String WholeFile.Kind} {sl : Snapshot.Limits} {snapshot : Snapshot.Checked}
  {compiled : Tree.Physical.Compiled sl snapshot}

private def path (l : Repeated.Leaf Tree.Physical.Kind) : Tree.LeafPath Tree.Physical.Kind :=
  ⟨l.site, l.kind, []⟩

private def plan (s : Scan.Schema String WholeFile.Kind) (i : Fin s.width) : Tree.LeafPlan Tree.Physical.Kind :=
  ⟨i.val, path (primitive s i)⟩

private theorem preorder (ls : List (Repeated.Leaf Tree.Physical.Kind)) :
    let ds := (ls.map Repeated.Field.leaf).flatMap (Tree.nodes [])
    ds.length = ls.length ∧ ds.filterMap Tree.Node.leaf? = ls.map path := by
  induction ls with
  | nil => simp
  | cons l ls ih => simpa [Tree.nodes, Tree.Node.leaf?, path] using ih

private theorem plans (flat : compiled.schema.fields = fields s) :
    compiled.declarations.length = s.width ∧ compiled.leaves = (List.ofFn (plan s)).toArray := by
  obtain ⟨len, paths⟩ := preorder (List.ofFn (primitive s))
  change ((fields s).flatMap (Tree.nodes [])).length = _ at len
  change ((fields s).flatMap (Tree.nodes [])).filterMap Tree.Node.leaf? = _ at paths
  rw [compiled.ordered, compiled.preorder, flat, len, List.length_ofFn, Tree.columns, paths]
  refine ⟨rfl, congrArg List.toArray ?_⟩
  apply List.ext_getElem (by simp)
  intro i left right
  simp [plan]

private theorem increments {n : Nat} (xs : List (Fin n)) (i : Fin n) {acc : Array Nat} {v : Nat}
    (initial : acc[i.val + 1]? = some v) :
    (xs.foldl (fun a j => a.modify (j.val + 1) (· + 1)) acc)[i.val + 1]? = some (v + xs.count i) := by
  induction xs generalizing acc v with
  | nil => simpa using initial
  | cons j js ih =>
    rw [List.foldl_cons]
    by_cases eq : j = i
    · subst j
      have inc : (acc.modify (i.val + 1) (· + 1))[i.val + 1]? = some (v + 1) := by
        simp [Array.getElem?_modify, initial]
      simp [ih inc, Nat.add_assoc, Nat.add_comm 1]
    · have diff : j.val ≠ i.val := fun h => eq (Fin.ext h)
      have keep : (acc.modify (j.val + 1) (· + 1))[i.val + 1]? = some v := by
        simp [Array.getElem?_modify, diff, initial]
      simp [ih keep, eq]

public theorem flat_layout (flat : compiled.schema.fields = fields s) :
    compiled.leaves.size = s.width ∧
      (∀ i : Fin s.width, ∀ l, compiled.leaves[i.val]? = some l → Physical.Matches l (s.kind i)) ∧
      ∀ l ∈ List.ofFn (primitive s),
        Tree.Occurrences.width (Tree.Physical.Rows.schemaWidths compiled) (.leaf l) = 1 := by
  obtain ⟨len, leaves⟩ := plans flat
  refine ⟨by simp [leaves], ?_, ?_⟩
  · intro i l selected
    have eq : plan s i = l := by simpa [leaves] using selected
    subst l
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro l mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    have order : List.ofFn (plan s) = (List.finRange s.width).map (plan s) := by
      simp [List.finRange, List.map_ofFn, Function.comp_def]
    unfold Tree.Occurrences.width Tree.Physical.Rows.schemaWidths Tree.Occurrences.widths
    rw [leaves, len, order, List.foldl_toArray, List.foldl_map]
    change (((List.finRange s.width).foldl (fun a j => a.modify (j.val + 1) (· + 1))
      (Array.replicate (s.width + 1) 0))[i.val + 1]?).getD 0 = 1
    rw [increments (v := 0) _ i (by simp), List.count_finRange]
    rfl

private theorem declaration (i : Fin s.width) :
    let f := (Repeated.Field.leaf (primitive s i)).arrowFor Tree.Physical.Rows.Events.leafKind
    (fieldName f, f) = (signature s).kind i := by
  simp only [Repeated.Field.arrowFor, primitive, signature, fieldName]
  obtain ⟨n, fn⟩ := s
  cases h : fn i with
  | mk name k => simp only [h]; cases k <;> rfl

public theorem source_signature (flat : compiled.schema.fields = fields s)
    {source : Tree.Physical.Rows.Events.Signature}
    (original : declarations source = (Tree.Physical.Rows.Events.fields compiled).map (fun f => (fieldName f, f))) :
    source = signature s := by
  have eq : declarations source = declarations (signature s) := by
    rw [original, Tree.Physical.Rows.Events.fields, flat]
    simp only [fields, declarations, List.map_ofFn, Function.comp_def]
    exact congrArg List.ofFn (funext declaration)
  obtain ⟨n, f⟩ := source
  have len : n = s.width := by simpa [declarations, signature] using congrArg List.length eq
  subst n
  have kinds : f = (signature s).kind := by
    funext i
    simpa [declarations, signature] using congrArg (fun xs : List _ => xs[i.val]?) eq
  rw [kinds]
  rfl

public theorem schema_eq (p : Scan.Projection (signature s)) :
    schemaOfFor p.schema = Binary.schema (request p) := by
  unfold schemaOfFor declarations
  rw [List.map_ofFn]
  rfl

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch

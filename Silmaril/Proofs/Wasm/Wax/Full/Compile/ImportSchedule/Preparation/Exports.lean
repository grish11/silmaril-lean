module

public import Silmaril.Wasm.Wax.Full.Compile.ImportSchedule.Preparation.Defs

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.ImportSchedule.Preparation

open Silmaril.Wasm.Wax.Full Target ImportSchedule ImportSchedule.Preparation

theorem layout_group (host : String) (rs : List Item) :
    layout (ordinary host rs) = layout (compact host rs) := by
  have sib (r : Item) : layout r.siblings = [] := by
    simp [layout, Item.siblings, declarations, List.flatMap_map]
  unfold layout at sib
  simp [layout, ordinary, compact, List.flatMap_assoc, sib, Item.single, Item.entry,
    declarations, List.flatMap_map, ← List.map_eq_flatMap, Function.comp_def]

private def put (a : Cursor) (r : Item) := emit a (Resolve.textKind r.desc) r.names

private theorem run_ordinary (env : Resolve.Env) (host : String) (rs : List Item) (a : Cursor) :
    (ordinary host rs).foldlM (advance env) a = .ok (rs.foldl put a) := by
  unfold ordinary
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.foldlM_cons, List.foldl_cons]
    exact ih (put a r)

private theorem group_counts (rs : List Item) (es : List Target.Export) (a : Cursor) :
    ((rs.map Item.entry).map fun (_, id, d) => (id, d, ([] : List String))).foldl
      (fun c (_, d, ex) => emit c (Resolve.textKind d) ex) (es, a.2) =
      (es, (rs.foldl put a).2) := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih => exact ih (put a r)

private theorem run_item (env : Resolve.Env) (r : Item) (a : Cursor)
    (cs : List (ExternKind × Nat))
    (bound : r.names ≠ [] → (space env (Resolve.textKind r.desc)).resolve
      "export target" (.id r.binding) = .ok (Resolve.count a.2 (Resolve.textKind r.desc))) :
    r.siblings.foldlM (advance env) (a.1, cs) = .ok ((put a r).1, cs) := by
  simp only [Item.siblings, put, emit]
  by_cases h : r.names = []
  · rw [h]; rfl
  have slot := bound h
  generalize r.names = ns
  generalize a.1 = es
  induction ns generalizing es with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.map_cons, List.foldlM_cons, advance, Resolve.fieldImports,
      List.foldl_nil, slot, List.foldl_cons]
    exact ih _

private theorem run_siblings (env : Resolve.Env) (rs : List Item) (a : Cursor)
    (cs : List (ExternKind × Nat)) (bound : Bound env a.2 rs) :
    (rs.flatMap Item.siblings).foldlM (advance env) (a.1, cs) =
      .ok ((rs.foldl put a).1, cs) := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons, List.foldlM_append, run_item env r a cs bound.1]
    exact ih (put a r) bound.2

theorem scan_group (env : Resolve.Env) (host : String) (rs : List Item) (a : Cursor)
    (bound : Bound env a.2 rs) :
    (compact host rs).foldlM (advance env) a = (ordinary host rs).foldlM (advance env) a := by
  rw [run_ordinary]
  have group : advance env a (.importGroup1 host (rs.map Item.entry)) =
      .ok (a.1, (rs.foldl put a).2) := by
    simp only [advance, Resolve.fieldImports]
    exact congrArg Except.ok (group_counts rs a.1 a)
  rw [compact, List.foldlM_cons, group]
  exact run_siblings env rs a _ bound

theorem scheduled (host : String) (rs : List Item) (env : Resolve.Env)
    (bound : Bound env [] rs) :
    Scheduled env (ordinary host rs) (expected rs) ∧
      Scheduled env (compact host rs) (expected rs) := by
  have ha := run_ordinary env host rs ([], [])
  have hb := (scan_group env host rs ([], []) bound).trans ha
  exact ⟨⟨_, ha⟩, ⟨_, hb⟩⟩

end Silmaril.Proofs.Wasm.Wax.Full.ImportSchedule.Preparation

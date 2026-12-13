module

public import Silmaril.Wasm.Wax.Full.Compile.ImportSchedule.Defs

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.ImportSchedule

open Silmaril.Wasm.Wax.Full Target Silmaril.Wasm.Wax.Full.ImportSchedule

/-- Compare iterations with arbitrary initial state and continuation. This also
covers a step that throws or exits the loop early. -/
theorem forIn_expand {α β : Type} {m : Type → Type} [Monad m]
    (expand : α → List α) (fs : List α) (b : β) (step : α → β → m (ForInStep β))
    (one : ∀ f tail acc,
      forIn (expand f ++ tail) acc step = forIn (f :: tail) acc step) :
    forIn (fs.flatMap expand) b step = forIn fs b step := by
  induction fs generalizing b with
  | nil => rfl
  | cons f fs ih =>
    rw [List.flatMap_cons, one, List.forIn_cons, List.forIn_cons]
    simp only [ih]

theorem imports_layout (fs : List Text.ModuleField) :
    imports (layout fs) = imports fs := by
  unfold imports layout
  rw [List.flatMap_assoc]
  congr 1
  funext f
  cases f <;> simp [declarations, List.flatMap_map, ← List.map_eq_flatMap]

theorem funcDecls_layout (fs : List Text.ModuleField) :
    Resolve.funcDecls (layout fs) = Resolve.funcDecls fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    unfold layout Resolve.funcDecls at *
    rw [List.flatMap_cons, List.filterMap_append, ih]
    cases f <;> simp [declarations, List.filterMap_map]

private theorem absent (xs : List (Option String)) (s : String) (i : Nat)
    (h : some s ∉ xs) :
    (xs.zipIdx i).filter (·.1 == some s) = [] := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    simp [List.zipIdx_cons, Ne.symm h.1, ih _ h.2]

theorem resolve_slot (sp : Resolve.Space) (what s : String) (pre post : List (Option String))
    (h : sp.toList = pre ++ some s :: post) (hl : some s ∉ pre) (hr : some s ∉ post) :
    sp.resolve what (.id s) = .ok pre.length := by
  simp [Resolve.Space.resolve, h, List.zipIdx_append, List.filter_append,
    absent pre s _ hl, absent post s _ hr]
  rfl

theorem spaces_layout (fs : List Text.ModuleField) :
    Resolve.spaces (layout fs) = Resolve.spaces fs := by
  simp only [Resolve.spaces, layout, bind_pure]
  apply forIn_expand
  intro f tail env
  cases f <;> simp only [declarations, List.singleton_append, List.nil_append]

  case importGroup1 items =>
    induction items generalizing env with
    | nil => simp [Resolve.fieldImports]
    | cons x xs ih =>
      rcases x with ⟨n, id, d⟩
      rw [List.map_cons, List.cons_append, List.forIn_cons]
      simp only [ih]
      simp only [List.map_cons, List.forIn_cons, Resolve.fieldImports,
        List.forIn_nil, bind_assoc, pure_bind]
      cases Resolve.textKind d <;> simp only [pure_bind]
  case importGroup2 host d names =>
    induction names generalizing env with
    | nil => simp [Resolve.fieldImports]
    | cons x xs ih =>
      rw [List.map_cons, List.cons_append, List.forIn_cons]
      simp only [ih]
      simp only [List.map_cons, List.forIn_cons, Resolve.fieldImports,
        List.forIn_nil, bind_assoc, pure_bind]
      cases Resolve.textKind d <;> simp only [pure_bind]
  all_goals simp only [List.forIn_cons, Resolve.fieldImports, List.forIn_nil, pure_bind]

theorem explicitTypes_layout (env : Resolve.Env) (fs : List Text.ModuleField) :
    Resolve.explicitTypes env (layout fs) = Resolve.explicitTypes env fs := by
  simp only [Resolve.explicitTypes, layout]
  congr 1
  apply forIn_expand
  intro f tail acc
  cases f <;> simp only [declarations, List.singleton_append, List.nil_append]
  case importGroup1 items =>
    induction items <;> simp_all [List.forIn_cons]
  case importGroup2 names =>
    induction names <;> simp_all [List.forIn_cons]
  all_goals simp only [List.forIn_cons, pure_bind]

end Silmaril.Proofs.Wasm.Wax.Full.ImportSchedule

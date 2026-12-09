module

public import Silmaril.Semantics.SQLite.Relational.SelectWhere.Defs

/-!
# Commuting diagrams for the executable SELECT-WHERE fragment

The headline results are `eval_lift1N` and `eval_lift2N`. They are
parameterized by scalar meanings, compare whole answers (ordered labels plus
bag rows) and defined evaluator errors, and do not assert native CLI or
byte/catalog adequacy.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.SelectWhere

open Silmaril.SQLite.Relational (SqlValue)

namespace Expr

variable {Ref Ref' : Type}

theorem eval_mapRef (meanings : FunctionMeanings) (lookup : Ref' → SqlValue)
    (f : Ref → Ref') (expr : Expr Ref) :
    (expr.mapRef f).eval meanings lookup = expr.eval meanings (lookup ∘ f) := by
  induction expr with
  | lit value => rfl
  | col ref => rfl
  | eq left right left_ih right_ih => simp [Expr.mapRef, Expr.eval, left_ih, right_ih]
  | not inner ih => simp [Expr.mapRef, Expr.eval, ih]
  | and left right left_ih right_ih => simp [Expr.mapRef, Expr.eval, left_ih, right_ih]
  | or left right left_ih right_ih => simp [Expr.mapRef, Expr.eval, left_ih, right_ih]
  | typeof1 arg ih => simp [Expr.mapRef, Expr.eval, ih]
  | ifnull2 first second first_ih second_ih => simp [Expr.mapRef, Expr.eval, first_ih, second_ih]
  | length1 arg ih => simp [Expr.mapRef, Expr.eval, ih]

end Expr

section Projection

variable {Ref Ref' : Type}

theorem evalProjection_mapRef (meanings : FunctionMeanings) (lookup : Ref' → SqlValue)
    (f : Ref → Ref') (projection : List (Expr Ref)) :
    evalProjection meanings lookup (projection.map (Expr.mapRef f)) =
      evalProjection meanings (lookup ∘ f) projection := by
  induction projection with
  | nil => rfl
  | cons head tail ih => simp [evalProjection, Expr.eval_mapRef, ih]

end Projection

section Lookup

variable {width leftWidth rightWidth : Nat}

theorem lookupQualified_ref1N (row : List SqlValue) (col : Fin width) :
    lookupQualified [row] [width] (ref1N col) = lookupSingle row col := by
  simp [lookupQualified, lookupSingle, ref1N]

theorem lookupQualified_ref2N_left (leftRow rightRow : List SqlValue) (col : Fin leftWidth) :
    lookupQualified [leftRow, rightRow] [leftWidth, rightWidth] (ref2N (.inl col)) =
      lookupTwo leftRow rightRow (.inl col) := by
  simp [lookupQualified, lookupTwo, ref2N]

theorem lookupQualified_ref2N_right (leftRow rightRow : List SqlValue) (col : Fin rightWidth) :
    lookupQualified [leftRow, rightRow] [leftWidth, rightWidth] (ref2N (.inr col)) =
      lookupTwo leftRow rightRow (.inr col) := by
  simp [lookupQualified, lookupTwo, ref2N]

theorem lookupQualified_ref2N (leftRow rightRow : List SqlValue) :
    lookupQualified [leftRow, rightRow] [leftWidth, rightWidth] ∘ ref2N =
      lookupTwo leftRow rightRow := by
  funext ref
  cases ref with
  | inl col => exact lookupQualified_ref2N_left leftRow rightRow col
  | inr col => exact lookupQualified_ref2N_right leftRow rightRow col

end Lookup

section EvalEnvs

variable {Ref Ref' : Type}

theorem evalEnvs_mapRef (meanings : FunctionMeanings)
    (projection : List (Expr Ref)) (predicate : Expr Ref) (f : Ref → Ref')
    (lookups : List (Ref' → SqlValue)) :
    evalEnvs meanings (projection.map (Expr.mapRef f)) (predicate.mapRef f) lookups =
      evalEnvs meanings projection predicate (lookups.map fun lookup => lookup ∘ f) := by
  induction lookups with
  | nil => rfl
  | cons lookup rest ih =>
      simp [evalEnvs, Expr.eval_mapRef meanings lookup f predicate,
        evalProjection_mapRef meanings lookup f projection, ih]

end EvalEnvs

section Diagrams

/-- **Single-table commuting diagram.** The direct one-table evaluator and the
general footprint evaluator agree after `lift1N`, for any stable scalar
meanings. -/
theorem eval_lift1N {width : Nat} (meanings : FunctionMeanings)
    (q : Select1 width) (table : List (List SqlValue)) :
    evalSelectN meanings (lift1N q) (table.map fun row => [row]) =
      evalSelect1 meanings q table := by
  unfold evalSelectN evalSelect1 lift1N
  simp only [List.map_map]
  rw [evalEnvs_mapRef]
  congr 1
  apply List.map_congr_left
  intro row _
  funext col
  exact lookupQualified_ref1N row col

/-- **Two-table commuting diagram.** The direct two-table evaluator and the
general footprint evaluator agree after `lift2N` and the two-table product
footprint. Duplicate rows are retained by the bag answer; this theorem makes no
order guarantee. -/
theorem eval_lift2N {leftWidth rightWidth : Nat} (meanings : FunctionMeanings)
    (q : Select2 leftWidth rightWidth) (left right : List (List SqlValue)) :
    evalSelectN meanings (lift2N q) (productRows2 left right) =
      evalSelect2 meanings q left right := by
  unfold evalSelectN evalSelect2 lift2N productRows2
  simp only [List.map_map]
  rw [evalEnvs_mapRef]
  congr 1
  apply List.map_congr_left
  intro pair _
  funext ref
  exact congrFun (lookupQualified_ref2N (leftWidth := leftWidth) (rightWidth := rightWidth)
    pair.1 pair.2) ref

end Diagrams

end Silmaril.SQLite.Relational.SelectWhere

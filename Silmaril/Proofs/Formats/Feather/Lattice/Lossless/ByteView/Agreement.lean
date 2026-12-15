module

public import Silmaril.Formats.Feather.Lattice.Lossless.ByteView.Defs
import Silmaril.Semantics.Relational.Scan.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ByteView

open Silmaril.Relational
open Silmaril.Formats.Arrow.BinaryView.Schema
open Silmaril.Formats.Feather.V2.ByteView
open Silmaril.Formats.Feather.Lattice.Lossless.ByteView

public theorem height (out : File.Observed) : (observe out).rowCount = (flat out).length :=
  Scan.Observation.rowCount_ofColumns ..

public theorem slots (out : File.Observed) (i : Fin (observe out).schema.width) :
    (AlignedColumns.ofRows (observe out).rows).values i = flat out := by
  change (AlignedColumns.rowsEquiv (AlignedColumns.rowsEquiv.symm (columns out))).values i = _
  rw [Equiv.apply_symm_apply]
  rfl

private def copies (f : Field) (n : Nat) (xs : List (Option (Value f.kind))) :
    Scan.Columns (schema f n) Value :=
  ⟨xs.length, fun _ => xs, fun _ => rfl⟩

private theorem empty_eq {s t : Scan.Schema Label Kind} (a : Scan.Columns s Value)
    (b : Scan.Columns t Value) (eq : s = t) (empty : s.width = 0) (count : a.rowCount = b.rowCount) :
    Scan.Observation.ofColumns s a = Scan.Observation.ofColumns t b := by
  subst t
  apply congrArg (Scan.Observation.ofColumns s)
  refine AlignedColumns.ext count ?_
  funext i
  exact (Nat.not_lt_zero _ (i.isLt.trans_eq empty)).elim

private theorem copies_eq (f g : Field) (n m : Nat)
    (xs : List (Option (Value f.kind))) (ys : List (Option (Value g.kind))) :
    Scan.Observation.ofColumns (schema f n) (copies f n xs) =
      Scan.Observation.ofColumns (schema g m) (copies g m ys) ↔
        n = m ∧ xs.length = ys.length ∧ (n = 0 ∨ f = g ∧ HEq xs ys) := by
  constructor
  · intro eq
    have sch := congrArg Scan.Observation.schema eq
    have width : n = m := congrArg PositionalSchema.width sch
    subst m
    have count := congrArg Scan.Observation.rowCount eq
    simp only [Scan.Observation.rowCount_ofColumns] at count
    refine ⟨rfl, count, ?_⟩
    cases n with
    | zero => exact .inl rfl
    | succ n =>
      right
      have label := congrFun (eq_of_heq (PositionalSchema.mk.inj sch).2) (0 : Fin (n + 1))
      have fields : f = g := by
        cases f; cases g
        simpa [schema, and_assoc] using label
      subst g
      have rows := eq_of_heq (Scan.Observation.mk.inj eq).2
      have cols := AlignedColumns.rowsEquiv.symm.injective rows
      have slots : xs = ys :=
        congrArg (fun c : Scan.Columns (schema f (n + 1)) Value => c.values ⟨0, by simp [schema]⟩) cols
      exact ⟨rfl, heq_of_eq slots⟩
  · rintro ⟨rfl, count, empty | ⟨rfl, slots⟩⟩
    · subst n
      have sch : schema f 0 = schema g 0 := by
        unfold schema
        congr 1
        funext i
        exact i.elim0
      exact empty_eq _ _ sch rfl count
    · rw [eq_of_heq slots]

public theorem same_iff (a b : File.Observed) :
    observe a = observe b ↔ a.field = b.field ∧
      (flat a).length = (flat b).length ∧ HEq (flat a) (flat b) := by
  have eq := copies_eq a.field b.field 1 1 (flat a) (flat b)
  simp only [true_and, Nat.one_ne_zero, false_or] at eq
  exact eq.trans and_left_comm

public theorem projection (out : File.Observed) (p : Scan.Projection (schema out.field)) :
    (project out p).schema = schema out.field p.width ∧
    (project out p).rowCount = (observe out).rowCount ∧
    ∀ i, (AlignedColumns.ofRows (project out p).rows).values i = flat out := by
  refine ⟨rfl, p.length_project _, fun i => ?_⟩
  change (AlignedColumns.rowsEquiv (p.project (AlignedColumns.rowsEquiv.symm (columns out)))).values i = _
  rw [← p.rowsEquiv_projectColumns, Equiv.apply_symm_apply]
  rfl

public theorem project_iff (a b : File.Observed)
    (p : Scan.Projection (schema a.field)) (q : Scan.Projection (schema b.field)) :
    project a p = project b q ↔ p.width = q.width ∧
      (observe a).rowCount = (observe b).rowCount ∧ (p.width = 0 ∨ observe a = observe b) := by
  have eq := copies_eq a.field b.field p.width q.width (flat a) (flat b)
  unfold project
  rw [← p.observe_projectColumns, ← q.observe_projectColumns, same_iff, height, height]
  refine eq.trans ?_
  tauto

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ByteView

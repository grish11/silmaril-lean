module

public import Silmaril.Formats.Feather.Lattice.Lossless.MapInt32.Defs
import Silmaril.Semantics.Relational.Scan.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.MapInt32

open Silmaril.Relational hiding Row
open Silmaril.Formats.Feather.V2.MapInt32
open Silmaril.Formats.Feather.V2.MapInt32.File (parents)
open Silmaril.Formats.Feather.Lattice.Lossless.MapInt32

public theorem schema_ne_list (out : File.Observed) (f : Silmaril.Formats.Arrow.ListInt32.Field) :
    mapSchema (observe out).schema ≠ listSchema f := by
  intro eq
  have label := congrFun (eq_of_heq (PositionalSchema.mk.inj eq).2) (0 : Fin 1)
  cases congrArg Prod.snd label

public theorem schema_ne_struct (out : File.Observed) (f : Silmaril.Formats.Arrow.StructInt32.Field) :
    mapSchema (observe out).schema ≠ structSchema f := by
  intro eq
  have label := congrFun (eq_of_heq (PositionalSchema.mk.inj eq).2) (0 : Fin 1)
  cases congrArg Prod.snd label

private theorem flat_length (out : File.Observed) :
    (flat out).length = parents out.batches := by
  simp [flat, parents, List.length_flatMap]

public theorem height (out : File.Observed) : (observe out).rowCount = parents out.batches := by
  rw [observe, Scan.Observation.rowCount_ofColumns]
  exact flat_length out

private def copies (s : Scan.Schema String Kind) (xs : List Row) : Scan.Columns s Value :=
  ⟨xs.length, fun _ => xs, fun _ => rfl⟩

private theorem copies_eq (f g : Field) (n m : Nat) (xs ys : List Row) :
    Scan.Observation.ofColumns (schema f n) (copies _ xs) =
      Scan.Observation.ofColumns (schema g m) (copies _ ys) ↔
        n = m ∧ xs.length = ys.length ∧ (n = 0 ∨ f = g ∧ xs = ys) := by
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
        simpa [schema] using label
      subst g
      have rows := eq_of_heq (Scan.Observation.mk.inj eq).2
      have cols := AlignedColumns.rowsEquiv.symm.injective rows
      exact ⟨rfl, congrArg (fun c : Scan.Columns (schema f (n + 1)) Value => c.values ⟨0, by simp [schema]⟩) cols⟩
  · rintro ⟨rfl, count, empty | ⟨rfl, rfl⟩⟩
    · subst n
      have sch : schema f 0 = schema g 0 := by
        unfold schema
        congr 1
        funext i
        exact i.elim0
      rw [sch]
      apply congrArg (Scan.Observation.ofColumns _)
      refine AlignedColumns.ext count ?_
      funext i
      exact Fin.elim0 i
    · rfl

public theorem same_iff (a b : File.Observed) :
    observe a = observe b ↔ a.field = b.field ∧
      parents a.batches = parents b.batches ∧ flat a = flat b := by
  have eq := copies_eq a.field b.field 1 1 (flat a) (flat b)
  simp only [true_and, Nat.one_ne_zero, false_or, flat_length] at eq
  exact eq.trans and_left_comm

public theorem projection (out : File.Observed) (p : Scan.Projection (schema out.field)) :
    (project out p).schema = schema out.field p.width ∧
    (project out p).rowCount = parents out.batches ∧
    ∀ i, (AlignedColumns.ofRows (project out p).rows).values i = flat out := by
  refine ⟨rfl, (p.length_project _).trans (height out), fun i => ?_⟩
  change (AlignedColumns.rowsEquiv (p.project (AlignedColumns.rowsEquiv.symm (columns out)))).values i = _
  rw [← p.rowsEquiv_projectColumns, Equiv.apply_symm_apply]
  rfl

public theorem project_iff (a b : File.Observed)
    (p : Scan.Projection (schema a.field)) (q : Scan.Projection (schema b.field)) :
    project a p = project b q ↔ p.width = q.width ∧
      parents a.batches = parents b.batches ∧ (p.width = 0 ∨ observe a = observe b) := by
  have eq := copies_eq a.field b.field p.width q.width (flat a) (flat b)
  rw [flat_length, flat_length] at eq
  unfold project
  rw [← p.observe_projectColumns, ← q.observe_projectColumns, same_iff]
  refine eq.trans ?_
  tauto

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.MapInt32

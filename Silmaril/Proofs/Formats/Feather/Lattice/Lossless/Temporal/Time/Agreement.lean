module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time.Defs
public import Silmaril.Formats.Feather.V1.Physical.Defs
import Silmaril.Semantics.Relational.Scan.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Time

open Silmaril.Relational
open Silmaril.Formats.Feather
open Silmaril.Formats.Feather.V2.Temporal.Time.Mixed (Field Kind)
open Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.File (Batch)
open Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time

variable {fs gs : List Field} {bs ds : List Batch} {x y : Observation}

private theorem flat_length (h : ∀ b ∈ bs, List.Forall₂ (Fits b.rows) fs b.values)
    (i : Fin fs.length) : (flat fs bs i).length = height bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have w := h b (by simp)
    have pos := i.isLt.trans_eq w.length_eq
    obtain ⟨xs, slots, len⟩ := w.get i.isLt pos
    change slots? fs[i].kind b.values[i.val] = some xs at slots
    change ((b.values[i.val]?.bind (slots? fs[i].kind)).getD [] ++ flat fs bs i).length =
      b.rows + height bs
    rw [List.getElem?_eq_getElem pos, Option.bind_some, slots, Option.getD_some,
      List.length_append, len, ih (fun a ha => h a (.tail _ ha))]

public theorem representable (shape : ∀ b ∈ bs, List.Forall₂ (Fits b.rows) fs b.values ∧ b.valid) :
    ∃! x, Represents fs bs x := by
  let c : Scan.Columns (schema fs) Value :=
    ⟨height bs, flat fs bs, flat_length (fun b hb => (shape b hb).1)⟩
  refine ⟨_, ⟨shape, c, rfl, rfl, rfl⟩, ?_⟩
  rintro _ ⟨_, d, count, values, rfl⟩
  exact congrArg (Scan.Observation.ofColumns _) (AlignedColumns.ext count values : d = c)

private theorem fields_eq (eq : schema fs = schema gs) : fs = gs := by
  let fields (s : Scan.Schema String Kind) :=
    List.ofFn fun i => Field.mk (s.kind i).1 (s.kind i).2
  have rebuild (ls : List Field) : fields (schema ls) = ls := List.ofFn_get ls
  exact (rebuild fs).symm.trans ((congrArg fields eq).trans (rebuild gs))

public theorem same_iff (a : Represents fs bs x) (b : Represents gs ds y) :
    x = y ↔ fs = gs ∧ height bs = height ds ∧ flat fs bs = flat fs ds := by
  obtain ⟨_, c, hc, vc, rfl⟩ := a
  obtain ⟨_, d, hd, vd, rfl⟩ := b
  constructor
  · intro eq
    have fields := fields_eq (congrArg Scan.Observation.schema eq)
    subst gs
    have rows : c.toRows = d.toRows := eq_of_heq (Scan.Observation.mk.inj eq).2
    have cols : c = d := AlignedColumns.rowsEquiv.symm.injective rows
    subst d
    exact ⟨rfl, hc.symm.trans hd, vc.symm.trans vd⟩
  · rintro ⟨rfl, count, values⟩
    exact congrArg (Scan.Observation.ofColumns _) (AlignedColumns.ext
      (hc.trans (count.trans hd.symm)) (vc.trans (values.trans vd.symm)))

public theorem projection {rows : Scan.Table (schema fs) Value}
    (h : Represents fs bs ⟨schema fs, rows⟩) (p : Scan.Projection (schema fs)) :
    (p.project rows).length = height bs ∧
      ∀ i, (AlignedColumns.ofRows (p.project rows)).values i = flat fs bs (p.index i) := by
  obtain ⟨_, c, count, vals, eq⟩ := h
  have rowsEq : rows = c.toRows := eq_of_heq (Scan.Observation.mk.inj eq).2
  subst rows
  refine ⟨(p.length_project _).trans ((AlignedColumns.length_toRows c).trans count), fun i => ?_⟩
  change (AlignedColumns.rowsEquiv (p.project (AlignedColumns.rowsEquiv.symm c))).values i = _
  rw [← p.rowsEquiv_projectColumns c, Equiv.apply_symm_apply]
  exact congrFun vals (p.index i)

public theorem project_eq {x y : Observation} (same : x = y)
    (p : Scan.Projection x.schema) (q : Scan.Projection y.schema)
    (positions : List.ofFn (fun i => (p.index i).val) = List.ofFn (fun i => (q.index i).val)) :
    (⟨p.schema, p.project x.rows⟩ : Observation) = ⟨q.schema, q.project y.rows⟩ := by
  subst y
  rcases p with ⟨n, f⟩
  rcases q with ⟨m, g⟩
  have width : n = m := by simpa using congrArg List.length positions
  subst m
  have eq : f = g := by
    funext i
    apply Fin.ext
    simpa [i.isLt] using congrArg (fun xs : List Nat => xs[i.val]?) positions
  subst g
  rfl

public theorem time32_distinct :
    ∃ x y, Represents [⟨"t", .time .second⟩] [⟨1, [.time .second [some 1]]⟩] x ∧
      Represents [⟨"t", .time .millisecond⟩] [⟨1, [.time .millisecond [some 1]]⟩] y ∧ x ≠ y := by
  have single (u : V2.Temporal.Time.TimeUnit) :
      ∃! x, Represents [⟨"t", .time u⟩] [⟨1, [.time u [some 1]]⟩] x := by
    apply representable
    simp only [List.forall_mem_singleton]
    refine ⟨.cons ⟨[some (1 : Int)], ite_eq_left rfl, rfl⟩ .nil, ?_⟩
    simp only [Batch.valid, V2.Temporal.Time.Mixed.Valid,
      V2.Temporal.Time.Valid, List.mem_singleton, Option.some.injEq, forall_eq]
    cases u <;> decide
  obtain ⟨x, hx, _⟩ := single .second
  obtain ⟨y, hy, _⟩ := single .millisecond
  exact ⟨x, y, hx, hy, fun eq => by cases ((same_iff hx hy).mp eq).1⟩

public theorem v1_time32_only {input : KBytes} {rows start : Nat} {col : V1.Column}
    {cells : List (Option V1.Fixed.Scalar)} {u : V2.Temporal.Time.TimeUnit}
    (w : V1.Physical.ColumnWire input rows start col (.temporal (.time u.code) cells)) :
    col.values.type = .int32 ∧ (u = .second ∨ u = .millisecond) := by
  cases w with
  | temporal ty written _ =>
    refine ⟨ty, ?_⟩
    cases u <;> simp [V1.Category.Temporal.written, Silmaril.Formats.Arrow.SchemaReader.TimestampUnit.code] at *

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Time

module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Date64.Defs
import Silmaril.Semantics.Relational.Scan.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Date64

open Silmaril.Relational
open Silmaril.Formats.Arrow.SchemaReader (Field)
open Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed (Aligned)
open Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.File (Batch)
open Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Date64

variable {fs gs : List Field} {bs ds : List Batch} {x y : Observation}

private theorem flat_length (h : ∀ b ∈ bs, List.Forall₂ (Fits b.rows) fs b.values)
    (i : Fin fs.length) : (flat fs bs i).length = height bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have w := h b (by simp)
    have pos := i.isLt.trans_eq w.length_eq
    obtain ⟨xs, slots, len⟩ := w.get i.isLt pos
    change slots? fs[i].type b.values[i.val] = some xs at slots
    change ((b.values[i.val]?.bind (slots? fs[i].type)).getD [] ++ flat fs bs i).length =
      b.rows + height bs
    rw [List.getElem?_eq_getElem pos, Option.bind_some, slots, Option.getD_some,
      List.length_append, len, ih (fun a ha => h a (.tail _ ha))]

public theorem representable (nullable : ∀ f ∈ fs, f.nullable = true)
    (shape : ∀ b ∈ bs, List.Forall₂ (Fits b.rows) fs b.values ∧ Aligned b.values) :
    ∃! x, Represents fs bs x := by
  let c : Scan.Columns (schema fs) Value :=
    ⟨height bs, flat fs bs, flat_length (fun b hb => (shape b hb).1)⟩
  refine ⟨_, ⟨nullable, shape, c, rfl, rfl, rfl⟩, ?_⟩
  rintro _ ⟨_, _, d, count, values, rfl⟩
  exact congrArg (Scan.Observation.ofColumns _) (AlignedColumns.ext count values : d = c)

private theorem fields_eq (nf : ∀ f ∈ fs, f.nullable = true) (ng : ∀ g ∈ gs, g.nullable = true)
    (eq : schema fs = schema gs) : fs = gs := by
  let fields (s : Scan.Schema String Silmaril.Formats.Arrow.SchemaReader.FieldType) :=
    List.ofFn fun i => Field.mk (s.kind i).1 true (s.kind i).2
  have rebuild (ls : List Field) (h : ∀ f ∈ ls, f.nullable = true) : fields (schema ls) = ls := by
    change (List.ofFn fun i : Fin ls.length => Field.mk ls[i].name true ls[i].type) = ls
    refine (congrArg List.ofFn ?_).trans (List.ofFn_get ls)
    funext i
    rw [← h ls[i] (List.get_mem ls i)]
    rfl
  exact (rebuild fs nf).symm.trans ((congrArg fields eq).trans (rebuild gs ng))

public theorem same_iff (a : Represents fs bs x) (b : Represents gs ds y) :
    x = y ↔ fs = gs ∧ height bs = height ds ∧ flat fs bs = flat fs ds := by
  obtain ⟨nf, _, c, hc, vc, rfl⟩ := a
  obtain ⟨ng, _, d, hd, vd, rfl⟩ := b
  constructor
  · intro eq
    have fields := fields_eq nf ng (congrArg Scan.Observation.schema eq)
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
  obtain ⟨_, _, c, count, vals, eq⟩ := h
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

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Date64

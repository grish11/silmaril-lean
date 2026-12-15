module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Duration.Defs
import Silmaril.Semantics.Relational.Scan.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Duration

open Silmaril.Relational
open Silmaril.Formats.Feather
open Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed (Field Kind)
open Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.File (Batch)
open Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Duration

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

public theorem duration_slots_iff (u : V2.Temporal.Duration.TimeUnit) (raw : V2.Temporal.Duration.Mixed.Raw) (xs : V2.Temporal.Duration.Counts) :
    slots? (.duration u) raw = some xs ↔ raw = .duration u xs := by
  constructor
  · intro h
    cases raw with
    | other _ => cases h
    | duration v ys =>
      change (if u = v then some ys else none) = some xs at h
      split at h
      · subst v
        cases Option.some.inj h
        rfl
      · cases h
  · rintro rfl
    exact ite_eq_left rfl

public theorem duration_distinct (name : String) {u v : V2.Temporal.Duration.TimeUnit} (units : u ≠ v)
    (xs : V2.Temporal.Duration.Counts) :
    ∃ x y, Represents [⟨name, .duration u⟩] [⟨xs.length, [.duration u xs]⟩] x ∧
      Represents [⟨name, .duration v⟩] [⟨xs.length, [.duration v xs]⟩] y ∧ x ≠ y := by
  have single (k : V2.Temporal.Duration.TimeUnit) :
      ∃! x, Represents [⟨name, .duration k⟩] [⟨xs.length, [.duration k xs]⟩] x := by
    apply representable
    simp only [List.forall_mem_singleton]
    exact ⟨.cons ⟨xs, ite_eq_left rfl, rfl⟩ .nil, by simp [Batch.valid, V2.Temporal.Duration.Mixed.Valid]⟩
  obtain ⟨x, hx, _⟩ := single u
  obtain ⟨y, hy, _⟩ := single v
  refine ⟨x, y, hx, hy, fun eq => units ?_⟩
  simpa using ((same_iff hx hy).mp eq).1

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Duration

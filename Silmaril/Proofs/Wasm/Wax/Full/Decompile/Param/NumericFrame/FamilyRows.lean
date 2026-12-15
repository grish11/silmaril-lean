module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Module
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyDefs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

open Silmaril.Wasm.Wax.Full Decompile Decompile.Param NumericBody

/-- One position, retaining the parser locations of both its type and function. -/
structure Row where
  key : (String × Member) × Nat
  T : TyAt
  L : FnAt
  ty : At false 0 (key.1.2.frame.params key.1.2.frame.result) T.params
  fn : At true 0 (key.1.2.frame.params key.1.2.frame.result) L.params
  body : relocInstrs Loc.dummy L.body = declsOf (key.1.2.frame.params key.1.2.frame.result).length
    (key.1.2.frame.locals.map Wasm.NumType.int) ++ key.1.2.stmts

abbrev Row.i (r : Row) := r.key.2
abbrev Row.F (r : Row) := r.key.1.2.frame
abbrev Row.name (r : Row) := r.key.1.1
def Row.typeField (r : Row) := tyAt r.F.result r.T r.i
def Row.fnField (r : Row) := fnAt r.F.result r.name r.L r.i r.i
def Row.typeOut (r : Row) := typeT r.F r.F.result r.i
def Row.fnOut (code : Row → List Target.TInstr) (r : Row) := funcT r.F r.name (code r) r.i r.i

def located (rs : List Row) := rs.map Row.typeField ++ rs.map Row.fnField

def text (rs : List Row) (code : Row → List Target.TInstr) : Target.Text.Module :=
  { name := none, fields := rs.map Row.typeOut ++ rs.map (Row.fnOut code) }

def Ordered (rs : List Row) := rs.map Row.i = List.range rs.length

private theorem recover (ks : List ((String × Member) × Nat)) (ts us : Module Loc)
    (ht : ts.map (relocLocatedField Loc.dummy) = ks.map fun x => sigTypeField x.2 x.1.2.sig)
    (hu : us.map (relocLocatedField Loc.dummy) =
      ks.map fun x => x.1.2.frame.fieldAt x.2 x.2 x.1.1 x.1.2.stmts) :
    ∃ rs : List Row, rs.map Row.key = ks ∧ rs.map Row.typeField = ts ∧ rs.map Row.fnField = us := by
  induction ks generalizing ts us with
  | nil => simp at ht hu; exact ⟨[], rfl, ht.symm, hu.symm⟩
  | cons x ks ih =>
    cases ts with
    | nil => simp at ht
    | cons t ts =>
      cases us with
      | nil => simp at hu
      | cons u us =>
        simp only [List.map_cons, List.cons.injEq] at ht hu
        obtain ⟨T, et, a⟩ := ty_invSlot x.1.2.frame x.2 _ t ht.1
        obtain ⟨L, eu, b, c⟩ := fn_invSlot x.1.2.frame x.2 x.2 _ _ u hu.1
        obtain ⟨rs, h, f, g⟩ := ih ts us ht.2 hu.2
        exact ⟨⟨x, T, L, a, b, c⟩ :: rs, by simp [h], by simp [Row.typeField, f, et],
          by simp [Row.fnField, g, eu]⟩

theorem locate {fs : Family} {p} (h : relocModule Loc.dummy p = fs.ast) :
    ∃ rs : List Row, rs.map Row.key = fs.zipIdx ∧ p = located rs := by
  have e : relocModule Loc.dummy p = p.map (relocLocatedField Loc.dummy) := by
    clear h
    unfold relocModule
    induction p <;> simp_all [relocLocatedFields]
  rw [e, Family.ast, List.map_eq_append_iff] at h
  obtain ⟨ts, us, rfl, ht, hu⟩ := h
  obtain ⟨rs, hk, rfl, rfl⟩ := recover _ ts us ht hu
  exact ⟨rs, hk, rfl⟩

theorem order {fs : Family} {rs : List Row} (hk : rs.map Row.key = fs.zipIdx) :
    Ordered rs ∧ rs.map (fun r => r.key.1) = fs := by
  have len : rs.length = fs.length := by simpa using congrArg List.length hk
  constructor
  · unfold Ordered
    rw [len, List.range_eq_range', ← List.zipIdx_map_snd 0 fs, ← hk, List.map_map]
    rfl
  · simpa [Function.comp_def] using congrArg (List.map Prod.fst) hk

theorem Ordered.index {rs : List Row} (h : Ordered rs) (j) (hj : j < rs.length) : rs[j].i = j := by
  simpa [hj] using congrArg (fun l : List Nat => l[j]?) h

theorem Ordered.at {rs : List Row} (h : Ordered rs) {r} (hr : r ∈ rs) : rs[r.i]? = some r := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  simp [h.index j hj, hj]

theorem Ordered.unique {rs : List Row} (h : Ordered rs) {r x} (hr : r ∈ rs) (hx : x ∈ rs)
    (e : x.i = r.i) : x = r := by
  have a := h.at hx
  rw [e, h.at hr] at a
  exact (Option.some.inj a).symm

theorem lookup {α β : Type} [BEq α] [LawfulBEq α] (f : Nat → α) (inj : Function.Injective f)
    (g : Row → β) {rs : List Row} (h : Ordered rs) {r} (hr : r ∈ rs) :
    (rs.map fun x => (f x.i, g x)).lookup (f r.i) = some (g r) := by
  have same : ∀ x ∈ rs, f x.i = f r.i → x = r := by
    exact fun x hx e => h.unique hr hx (inj e)
  clear h
  induction rs with
  | nil => simp at hr
  | cons x rs ih =>
    by_cases e : f r.i = f x.i
    · have := same x (by simp) e.symm
      subst x; simp
    · have ne : r ≠ x := fun u => e (by rw [u])
      simp only [List.map_cons, List.lookup_cons, beq_false_of_ne e]
      apply ih (by simpa [ne] using hr)
      exact fun y hy => same y (by simp [hy])

def Row.sig (r : Row) := (Convert.funcName r.i, signature r.F)

theorem signatures {rs : List Row} (h : Ordered rs) {E : Elab.ModuleEnv}
    (hf : E.functions = rs.map Row.sig) : Signatures (rs.map Row.F) E := by
  intro j G hg
  have hj : j < rs.length := by simpa using (List.getElem?_eq_some_iff.mp hg).1
  have eg : rs[j].F = G := by simpa [hj] using hg
  rw [hf, ← eg]
  have v := lookup Convert.funcName (fun _ _ => funcName_inj) (fun r => signature r.F) h (List.getElem_mem hj)
  rw [h.index j hj] at v
  exact v

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

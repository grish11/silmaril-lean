module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyPrepared
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Validate
import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSection.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

open Silmaril.Wasm.Wax.Full Decompile Decompile.Param Validate

variable (rs : List Row) (v : Row → List Target.BInstr) (cd : Bool)

private theorem select (ord : Ordered rs) {r} (hr : r ∈ rs) :
    (moduleCtx (resolved rs v) cd).funcType? r.i =
      some ((r.F.params r.F.result).map bval, [bval r.F.result]) := by
  simp [Ctx.funcType?, moduleCtx, TypeEnv.ofGroups, resolved, Row.group, groupB, eraseRec, eraseSub,
    sigB, sigOf, Function.comp_def, List.flatMap_map, singles, ord.at hr]

private def entry (r : Row) : Ctx :=
  { moduleCtx (resolved rs v) cd with
    locals := ((r.F.params r.F.result).map bval ++ r.F.locals.map bval).toArray, returns := [bval r.F.result] }

private theorem slots (ord : Ordered rs) (r : Row) : BSlots r.F (rs.map Row.F) (entry rs v cd r) := by
  constructor
  · intro k u hk
    simp only [entry, ← List.map_append, List.getElem?_toArray, List.getElem?_map]
    exact congrArg (Option.map bval) hk
  · intro j G hj
    have hi : j < rs.length := by simpa using (List.getElem?_eq_some_iff.mp hj).1
    have e : rs[j].F = G := by simpa [hi] using hj
    subst G
    have sel := select rs v cd ord (List.getElem_mem hi)
    have f : (entry rs v cd r).funcs[j]? = some rs[j].i := by
      change (rs.map Row.i).toArray[j]? = _
      simp [hi]
    simp only [Ctx.funcSig?, f, Option.bind_eq_bind, Option.bind_some]
    exact sel

private theorem skip {α : Type} (xs : List α) (f : α → PUnit → Except String (ForInStep PUnit))
    (h : ∀ x ∈ xs, f x .unit = .ok (.yield .unit)) : forIn xs .unit f = .ok .unit := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, h x List.mem_cons_self]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem declarations (ord : Ordered rs) (hn : (rs.map Row.name).Nodup) :
    checkDecls (resolved rs v) (moduleCtx (resolved rs v) cd) = .ok () := by
  let m := resolved rs v
  let C := moduleCtx m cd
  change checkDecls m C = _
  unfold checkDecls
  rw [skip m.functions _ ?func, skip m.exports _ ?exp]
  · have nd : (m.exports.map Target.Export.name).Nodup := by
      simpa [m, resolved, Row.exp, Function.comp_def] using hn
    have len : m.code.length = m.functions.length := by simp [m, resolved]
    simp only [len, beq_self_eq_true, nd, ↓reduceIte]; with_unfolding_all rfl
  case func =>
    intro j hj
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
    have sel : C.funcType? r.i = _ := select rs v cd ord hr
    simp [sel]; rfl
  case exp =>
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have lt := (List.getElem?_eq_some_iff.mp (ord.at hr)).1
    have e : m.spaceSize .func = rs.length := by change (rs.map Row.i).length = _; simp
    simp only [Row.exp, e, lt, ↓reduceIte]; rfl

private theorem types (E) (k) : GroupsOk E k ((rs.map Row.group).map eraseRec) := by
  induction rs generalizing k with
  | nil => trivial
  | cons r rs ih => exact group_ok r.F E k r.F.result _ (ih _)

theorem validate {u} (ord : Ordered rs) (hn : (rs.map Row.name).Nodup) (res : Resolved rs u v)
    (typed : ∀ r ∈ rs, ∃ is, Stmts r.F (rs.map Row.F) is (u r)) :
    checkModule (resolved rs v) cd = .ok := by
  let m := resolved rs v
  have body (r) (hr : r ∈ rs) :
      Flat (v r) ∧ BodyB (entry rs v cd r) ((r.F.params r.F.result).map bval).length (v r) := by
    obtain ⟨_, h⟩ := typed r hr
    exact body_valid (slots rs v cd ord r) rfl h (by simpa using res r hr) _
  have hf : ∀ c ∈ m.code, fragF2T c.body = true := by
    intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact (body r hr).1.fragment
  have props : m.proposals = [] := by
    simp [m, Target.Module.proposals, resolved, Row.group, Row.code, groupB, sigB, Target.SubType.proposals,
      Target.CompType.proposals, List.flatMap_map, (scalar _).2]
    intro a _ r hr; simp [(body r hr).1.proposals]
  apply (checkModule_ok_iff_bodyB hf).mpr
  refine ⟨.inr (by rw [props]; simp), (checkTypes_ok_iff _).mpr (types rs _ 0),
    declarations rs v cd ord hn, ?_⟩
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  have hi : j < rs.length := by simpa [m, resolved] using hj
  have e : m.code.zipIdx[j] = (Row.code v rs[j], j) := by simp [m, resolved]
  rw [e]
  have hr := List.getElem_mem hi
  have eq : m.functions[j]! = rs[j].i := by simp [m, resolved, hi]
  refine ⟨_, _, ?_, ?_, (body _ hr).2⟩
  · rw [eq]; exact select rs v cd ord hr
  · simp only [Row.code, List.all_eq_true, List.forall_mem_map]
    intro t _; cases t <;> rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyFolds

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

open Silmaril.Wasm.Wax.Full Decompile Decompile.Param Elab.GC

private def group (r : Row) : RecType :=
  [⟨(⟨Convert.typeName r.i, r.T.id⟩, subAt r.F.result r.T), r.T.entry⟩]

private theorem groups (rs : List Row) :
    ((located rs).filterMap fun f => match f.desc with | .type_ g => some g | _ => none) =
      rs.map group := by
  simp [located, Row.typeField, Row.fnField, tyAt, fnAt, Function.comp_def, group]

private theorem reserved (i : Nat) : Lower.Check.reservedTypeNames.contains (Convert.typeName i) = false := by
  have h : Lower.Check.reservedTypeNames.all (fun s => s.toList.head? != some 't') = true := by decide
  simp only [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
  intro hm
  have := List.all_eq_true.mp h _ hm
  simp [Convert.typeName, String.toList_append] at this
  exact this.1 rfl

private theorem fresh (rs : List Row) (nd : (rs.map Row.i).Nodup)
    (step : RecType → Std.HashSet String → Except String (ForInStep (Std.HashSet String)))
    (ok : ∀ r s, s.contains (Convert.typeName r.i) = false →
      step (group r) s = .ok (.yield (s.insert (Convert.typeName r.i))))
    (s : Std.HashSet String) (hs : ∀ r ∈ rs, s.contains (Convert.typeName r.i) = false) :
    ∃ s', forIn (rs.map group) s step = .ok s' := by
  induction rs generalizing s with
  | nil => exact ⟨s, rfl⟩
  | cons r rs ih =>
    obtain ⟨nn, nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.forIn_cons, ok r s (hs r (by simp))]
    apply ih nd
    intro x hx
    have ne : Convert.typeName r.i ≠ Convert.typeName x.i :=
      fun e => nn (typeName_inj e ▸ List.mem_map_of_mem hx)
    simp [Std.HashSet.contains_insert, ne, hs x (by simp [hx])]

private theorem checkNames (rs : List Row) (ord : Ordered rs) :
    Lower.Check.checkTypeNames (located rs) = .ok () := by
  unfold Lower.Check.checkTypeNames
  dsimp only
  erw [groups]
  unfold located
  rw [loops rs _ _ (fun s _ => s) (fun s _ => s) _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
  simp only [pure_bind]
  generalize eq : forIn (m := Except String) (rs.map group) ({} : Std.HashSet String) _ = ys
  have hh : ∃ s, ys = .ok s := by
    rw [← eq]
    apply fresh rs (ord ▸ List.nodup_range) _ _ {} (by simp)
    intro r s hr
    simp only [group, subAt, List.forIn_cons, List.forIn_nil, reserved, hr, r.ty.unique]
    rfl
  obtain ⟨_, rfl⟩ := hh
  rfl

private theorem defs (rs : List Row) : TypeTable.checkDefs (TypeTable.ofRecTypes (rs.map group)) = none := by
  have eq : TypeTable.ofRecTypes (rs.map group) = rs.zipIdx.map fun x =>
      (⟨Convert.typeName x.1.i, x.2, 0, subAt x.1.F.result x.1.T⟩ : TypeDef) := by
    simp only [TypeTable.ofRecTypes, List.zipIdx_map, List.map_map, Function.comp_def]
    exact singles _ _
  rw [eq]
  have fixed {α β : Type} (xs : List α) (b : β) : xs.foldl (fun _ _ => b) b = b := by
    induction xs <;> simp_all
  simp [TypeTable.checkDefs, List.zipIdx_map, List.forIn_map, subAt, fixed]

private theorem dup (xs : List String) (nd : xs.Nodup) : Lower.Check.checkModule.dup xs = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Lower.Check.checkModule.dup, (List.nodup_cons.mp nd).1, ih (List.nodup_cons.mp nd).2]

private theorem names (rs : List Row) {α} (v : List String × α) :
    rs.foldl (fun b r => (b.1 ++ [r.name], b.2)) v = (v.1 ++ rs.map Row.name, v.2) := by
  induction rs generalizing v <;> simp_all

theorem check (rs : List Row) (ord : Ordered rs) (hn : (rs.map Row.name).Nodup) :
    Lower.Check.checkModule (located rs) = .ok () := by
  have ds : Lower.Check.declaredSigs (located rs) = rs.map fun r => ⟨r.L.params, [vt r.F.result]⟩ := by
    simp [Lower.Check.declaredSigs, List.flatMap_map, located, Row.typeField, Row.fnField, tyAt, fnAt, singles]
  unfold Lower.Check.checkModule
  rw [checkNames rs ord, ds]
  simp only [ok_bind, List.forIn_map, At.unique (Row.fn _), pure_bind,
    List.forIn_pure_yield_eq_foldl, keep]
  erw [groups, defs]
  unfold located
  rw [loops rs _ _ (fun b _ => b) (fun b r => (b.1 ++ [r.name], b.2)) _ _ ?ty ?fn]
  · simp [names, dup _ hn]; rfl
  · intro r _ b
    simp only [Row.typeField, tyAt, List.forIn_cons, List.forIn_nil, subAt, reserved]; rfl
  · intro r _ b
    have attrs : Lower.Check.checkAttrs ["export", "start", "priority", "optimization", "run_once"]
        [attr r.name r.L] = .ok () := by with_unfolding_all rfl
    have prio : Lower.Check.checkPriority [attr r.name r.L] = .ok () := by with_unfolding_all rfl
    simp only [Row.fnField, fnAt, Lower.Check.allowedAttrs, attrs, prio, ok_bind]
    simp only [attr, exports_kfnAt]; rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

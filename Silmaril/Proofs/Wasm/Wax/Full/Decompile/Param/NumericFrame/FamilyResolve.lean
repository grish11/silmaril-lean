module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyPrepared

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

open Silmaril.Wasm.Wax.Full Decompile Decompile.Param

variable (rs : List Row) (u : Row → List Target.TInstr)

private theorem scan {β : Type} (g : Target.Text.ModuleField → Option β)
    (ht : ∀ r : Row, g r.typeOut = none) (hf : ∀ r, g (Row.fnOut u r) = none) :
    (text rs u).fields.filterMap g = [] := by
  simp [text, ht, hf]

private theorem imports {β : Type} (g : Target.Text.ModuleField → List β)
    (ht : ∀ r : Row, g r.typeOut = []) (hf : ∀ r, g (Row.fnOut u r) = []) :
    (text rs u).fields.flatMap g = [] := by
  simp [text, List.flatMap_map, ht, hf]

private theorem start {β : Type} (g : Target.Text.ModuleField → Option β)
    (ht : ∀ r : Row, g r.typeOut = none) (hf : ∀ r, g (Row.fnOut u r) = none) :
    (text rs u).fields.findSome? g = none := by
  rw [List.findSome?_eq_none_iff]
  intro x hx
  simp only [text, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
  · exact ht r
  · exact hf r

private theorem select {β : Type} (g : Target.Text.ModuleField → Option β) (f : Row → β)
    (ht : ∀ r : Row, g r.typeOut = none) (hf : ∀ r, g (Row.fnOut u r) = some (f r)) :
    (text rs u).fields.filterMap g = rs.map f := by
  simp [text, ht, hf]

private theorem pass {β : Type} (g : β → Row → β)
    (f : Target.Text.ModuleField → β → Resolve.MM (ForInStep β))
    (ht : ∀ (r : Row) b, f r.typeOut b = pure (.yield b))
    (hf : ∀ r b, f (Row.fnOut u r) b = pure (.yield (g b r))) (b : β) (s) :
    forIn (text rs u).fields b f s = .ok (rs.foldl g b, s) := by
  simp only [text, loops rs _ _ (fun b _ => b) g f b (fun r _ => ht r) (fun r _ => hf r), keep]
  rfl

private def defn (r : Row) : Target.TTypeUse × List (Option String × Target.TValType) ×
    List Target.TInstr × Option Target.Priority :=
  (r.use, bindings r.F.locals (r.F.params r.F.result).length, u r, none)

private abbrev Acc := List Target.Code × List (Nat × Target.CodeMetadata) ×
  List (Nat × List (Nat × String)) × List (Nat × List (Nat × String))

private def step (v : Row → List Target.BInstr) (b : Acc) (r : Row) : Acc :=
  let ns := Resolve.named (dSpace r.F.slots.length).toArray
  (b.1 ++ [Row.code v r], b.2.1, if ns.isEmpty then b.2.2.1 else b.2.2.1 ++ [(r.i, ns)], b.2.2.2)

private theorem bodies {α : Type} (d : Row → α) (v) (ord : Ordered rs)
    (f : α × Nat → Acc → Resolve.MM (ForInStep Acc))
    (hf : ∀ r ∈ rs, ∀ b s, (f (d r, r.i) b).run s = .ok (.yield (step v b r), s)) (b : Acc) (s) :
    forIn (rs.map d).zipIdx b f s = .ok (rs.foldl (step v) b, s) := by
  have e : (rs.map d).zipIdx = rs.map fun r => (d r, r.i) := by
    apply List.ext_getElem (by simp)
    intro j h₁ h₂
    simp [ord.index j (by simpa using h₂)]
  rw [e, ← List.append_nil (rs.map _), loop rs _ (step v) _ ?ok, List.forIn_nil]
  · rfl
  · intro r hr b
    funext s; exact hf r hr b s

private theorem codes (v) (b : Acc) :
    (rs.foldl (step v) b).1 = b.1 ++ rs.map (Row.code v) := by
  induction rs generalizing b <;> simp_all [step]

theorem resolve (v) (ord : Ordered rs) (h : Resolved rs u v) :
    ∃ out, Resolve.module_ {} (text rs u) = .ok out ∧ out.payload = resolved rs v := by
  have hd : Resolve.funcDecls (text rs u).fields = rs.map Row.use :=
    select rs u _ _ (fun _ => rfl) (fun _ => rfl)
  unfold Resolve.module_
  simp only [sugar h, prepared h, spaces rs u ord, explicit rs u ord, bind, Except.bind]
  rw [imports rs u _ (fun _ => rfl) (fun _ => rfl)]
  simp only [List.mapM_nil, hd, StateT.run_pure]
  simp only [pure, Except.pure]
  erw [decls rs ord]
  simp only []
  rw [select rs u _ (defn u) (fun _ => rfl) (fun _ => rfl)]
  simp only [StateT.run, StateT.bind]
  rw [bodies rs (defn u) v ord _ ?body]
  case body =>
    intro r hr b s
    have hb := h r hr
    have exec := hb.resolve { resolver rs with locals := (dSpace r.F.slots.length).toArray } [] s rfl rfl
    simp only [StateT.run] at exec
    simp only [defn, Row.use, useT, sigT, ↓reduceIte, List.replicate_zero, List.nil_append,
      space, local_types, StateT.run, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      Resolve.lift, StateT.lift, pure, Except.pure, bind, Except.bind]
    erw [exec]
    simp only [hb.detachHints, hb.labelNames, step, List.isEmpty_nil, Option.isNone_none,
      Bool.and_self, List.filter_nil, List.length_nil, Nat.zero_add]
    cases (Resolve.named (dSpace r.F.slots.length).toArray).isEmpty <;> rfl
  simp only [bind, Except.bind]
  rw [scan rs u _ (fun _ => rfl) (fun _ => rfl)]
  simp only [List.mapM_nil, pure, StateT.pure]
  rw [scan rs u _ (fun _ => rfl) (fun _ => rfl)]
  simp only [List.mapM_nil, pure, StateT.pure, Except.pure]
  rw [pass rs u addExport _ (fun _ _ => rfl) (fun _ _ => rfl)]
  simp only []
  rw [start rs u _ (fun _ => rfl) (fun _ => rfl)]
  simp only [StateT.bind, pure, StateT.pure, Except.pure, bind, Except.bind]
  rw [pass rs u (fun b _ => b) _ (fun _ _ => rfl) (fun _ _ => rfl), keep]
  simp only []
  rw [pass rs u (fun b _ => b) _ (fun _ _ => rfl) (fun _ _ => rfl), keep]
  simp only []
  rw [scan rs u _ (fun _ => rfl) (fun _ => rfl)]
  simp only [List.mapM_nil, pure, StateT.pure, Except.pure]
  rw [scan rs u _ (fun _ => rfl) (fun _ => rfl)]
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure]
  refine ⟨_, rfl, ?_⟩
  simp [resolved, codes, exports ord, Resolve.TypeUses.ofTypes, Row.group, erase, Function.comp_def]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

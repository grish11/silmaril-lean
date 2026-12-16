module

public import Silmaril.SSA.RuleCorrespondence.HeapRules

/-!
# Overwriting an owned cell in a fixed frame

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions.md`
§4.8. See `NOTICES/KrishnaswamiSSA`. Values may contain names.
The temporary release does not interleave with another thread.
-/

public section

namespace SSA.RuleCorrespondence.Proofs

open Nom SepAlg Ref SSA.Std
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {X : Type} [Nominal 𝔸 X]
  {w : Heap 𝔸} {l : 𝔸} {v : Val 𝔸} {s : Finset 𝔸} {t : (model 𝔸).T X}

omit [Infinite 𝔸] in
private theorem update_join (w : Heap 𝔸) (l : 𝔸) (v : Val 𝔸) :
    Join (w.erase l) (Heap.single l v) (w.set l v) := by
  have h : (w.set l v).val l = some v := by simp [Heap.set_val]
  simpa only [erase_set_eq] using join_erase_single h

private theorem write_step (hl : l ∈ w.dom) :
    (model 𝔸).M.step (writeA l v) w = some {Res.mk ∅ (PUnit.unit, w.set l v)} := by
  change (mach 𝔸).step ⟨SEOp.write, (l, v)⟩ w = _
  rw [SSA.Std.step_write, ite_eq_left hl]
  rfl

private theorem exhale_step (hl : l ∈ w.dom) :
    (model 𝔸).M.step (exhaleA .unit (ptAnyF l)) w = some {Res.mk ∅ (PUnit.unit, w.erase l)} := by
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp ((w.hdom l).mp hl)
  have h := exhaleSet_eq (ptAnyF_determinate l) (join_erase_single hu)
    (e := PUnit.unit) ⟨u, rfl⟩ Heap.w1
  change orFault (exhaleSet (ptAnyF l) w) = _
  rw [h]
  simp only [orFault, Set.singleton_ne_empty, ↓reduceIte]
  rfl

private theorem inhale_step (w : Heap 𝔸) (l : 𝔸) (v : Val 𝔸) :
    (model 𝔸).M.step (inhaleA .unit (ptF l v)) (w.erase l) =
      some {Res.mk ∅ (PUnit.unit, w.set l v)} := by
  have h : supp (𝔸 := 𝔸) (PUnit.unit, Heap.single l v) \ supp (ptF l v) = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset, supp_prod, supp_punit, Finset.empty_union]
    exact supp_single_subset l v
  change some (inhaleSet (ptF l v) (w.erase l)) = _
  congr 1
  ext o
  constructor
  · rintro ⟨⟨⟩, _, _, rfl, hj, _, rfl⟩
    rw [h, join_func hj (update_join w l v)]
    rfl
  · rintro rfl
    refine ⟨PUnit.unit, _, _, rfl, update_join w l v, ?_, ?_⟩
    · rw [h]
      exact Finset.disjoint_empty_left _
    · rw [h]
      rfl

private theorem hE : (model 𝔸).M.Equivariant := Machine.withGhost_equivariant equivariant
private theorem hI : (model 𝔸).M.NoInvent := Machine.withGhost_noInvent noInvent Heap.w1

private theorem followed {a : (model 𝔸).sig.Act} (ht : Supports (↑s : Set 𝔸) t) :
    Supports (↑(supp a ∪ s) : Set 𝔸) (Tree.bind (Tree.op a) fun _ => t) := by
  rw [Finset.coe_union]
  exact Tree.supports_bind (Tree.supports_op (fun _ hp => smul_eq_of_fixes_supp hp)) (fun π h _ => ht π h)

/-- The whole heap is updated exactly once under either prefix, even if the
continuation faults or diverges. -/
theorem write_refill (hl : l ∈ w.dom) (ht : Supports (↑s : Set 𝔸) t) :
    (model 𝔸).M.out (Tree.bind ((model 𝔸).act SEOp.write (l, v)) fun _ => t) w =
      (model 𝔸).M.out (Tree.bind ((model 𝔸).exhale .unit (ptAnyF l)) fun _ =>
        Tree.bind ((model 𝔸).inhale .unit (ptF l v)) fun _ => t) w := by
  have h := followed (a := inhaleA .unit (ptF l v)) ht
  exact (Machine.out_op_bind_uniq hE hI (fun π hp _ => ht π hp) (write_step hl)).trans
    ((Machine.out_op_bind_uniq hE hI (fun π hp _ => h π hp) (exhale_step hl)).trans
      (Machine.out_op_bind_uniq hE hI (fun π hp _ => ht π hp) (inhale_step w l v))).symm

/-- A pointer invented by an arbitrary refill is private and disappears
after overwriting the very same cell. -/
private theorem after_inhale (w : Heap 𝔸) (l : 𝔸) (v : Val 𝔸) :
    (model 𝔸).M.OutIs (Tree.bind ((model 𝔸).inhale .unit (ptAnyF l)) fun _ =>
      (model 𝔸).act SEOp.write (l, v)) (w.erase l) {Res.mk ∅ (PUnit.unit, w.set l v)} := by
  let a := inhaleA .unit (ptAnyF l)
  let b := writeA l v
  let y : PUnit × Heap 𝔸 := (PUnit.unit, w.set l v)
  let D := supp (𝔸 := 𝔸) b ∪ supp y
  have ha : (model 𝔸).M.step a (w.erase l) = some (inhaleSet (ptAnyF l) (w.erase l)) := rfl
  have hc := Machine.outIs_op ha
  have s₁ := Tree.supports_op (𝔸 := 𝔸) (a := a) (s := ↑(supp (𝔸 := 𝔸) a))
    (fun _ hp => smul_eq_of_fixes_supp hp)
  have s₂ := Tree.supports_op (𝔸 := 𝔸) (a := b) (s := ↑(supp (𝔸 := 𝔸) b))
    (fun _ hp => smul_eq_of_fixes_supp hp)
  have hw : ∀ B x u, (model 𝔸).M.Exits (Tree.op a) (w.erase l) B x u → Disjoint B D →
      (model 𝔸).M.OutIs (Tree.op b) u {Res.mk ∅ y} := by
    intro B x u hx _
    obtain ⟨O, he, ho, hb, hd, hu⟩ := Machine.exits_op_iff.mp hx
    obtain rfl := Option.some.inj (he.symm.trans ha)
    rw [ActSig.supp_act] at hd
    obtain ⟨_, ⟨v', rfl⟩, hj, _⟩ := inhaleSet_mk (A := (model 𝔸).ty .unit)
      Heap.w1 ho hb (Finset.disjoint_union_right.mpr ⟨hu, hd⟩)
    obtain rfl := join_func hj (update_join w l v')
    have hv := Heap.mem_dom_of_eq_some (show (w.set l v').val l = some v' by simp [Heap.set_val])
    have hh := Machine.outIs_op (write_step (v := v) hv)
    rw [SSA.Std.set_set] at hh
    exact hh
  have h := Machine.OutIs.bind hE hI s₁ (d := fun _ => Tree.op b)
    (fun π hp _ => s₂ π hp) hc D Finset.subset_union_left (O' := fun _ _ _ => {Res.mk ∅ y}) hw
  have hide : ∀ B, Disjoint B D → Res.nu B (Res.mk ∅ y) = Res.mk ∅ y := by
    intro B hb
    rw [Res.nu_mk, Finset.union_empty]
    exact Res.mk_congr fun a ha => iff_of_false
      (fun h => Finset.disjoint_left.mp hb h (Finset.mem_union_right _ ha)) (by simp)
  apply h.congr
  ext o
  constructor
  · rintro ⟨B, _, _, _, _, hd, rfl, rfl⟩
    exact hide B hd
  · rintro rfl
    obtain ⟨o, ho⟩ := inhaleSet_nonempty SSA.Std.w2 (ptAnyF l) (a := PUnit.unit)
      ⟨v, rfl⟩ ⟨_, update_join w l v⟩
    obtain ⟨_, _, _, hx, _⟩ := (hc.2.2 o).mpr ho
    obtain ⟨B, x, u, hB, _⟩ := hx.avoiding hE D
    exact ⟨B, x, u, _, hB.exits, hB.disjoint, rfl, (hide B hB.disjoint).symm⟩

/-- An arbitrary refill immediately before an overwrite has no observable
effect on any supported continuation in the fixed-frame model. -/
theorem havoc_write (hl : l ∈ w.dom) (ht : Supports (↑s : Set 𝔸) t) :
    (model 𝔸).M.out (Tree.bind ((model 𝔸).havocT (ptAnyF l)) fun _ =>
        Tree.bind ((model 𝔸).act SEOp.write (l, v)) fun _ => t) w =
      (model 𝔸).M.out (Tree.bind ((model 𝔸).act SEOp.write (l, v)) fun _ => t) w := by
  have sw := Tree.supports_op (𝔸 := 𝔸) (a := writeA l v) (s := ↑(supp (𝔸 := 𝔸) (writeA l v)))
    (fun _ hp => smul_eq_of_fixes_supp hp)
  have si := followed (a := inhaleA .unit (ptAnyF l)) sw
  have st := followed (a := inhaleA .unit (ptAnyF l)) (followed (a := writeA l v) ht)
  have eq := Machine.out_op_bind_uniq hE hI (fun π hp _ => st π hp) (exhale_step hl)
  have h := after_inhale w l v
  have eq' := Machine.out_bind_uniq hE hI si (fun π hp _ => ht π hp) h.1 h.2.1
    ((h.2.2 _).mpr rfl) (fun o ho => (h.2.2 o).mp ho)
  rw [Tree.bind_assoc] at eq'
  rw [Model.havocT, Tree.bind_assoc]
  exact eq.trans (eq'.trans
    (Machine.out_op_bind_uniq hE hI (fun π hp _ => ht π hp) (write_step hl)).symm)

end SSA.RuleCorrespondence.Proofs

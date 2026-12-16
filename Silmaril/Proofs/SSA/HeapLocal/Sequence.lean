module

public import Silmaril.SSA.HeapLocal.Sequence.Defs

public section

namespace Silmaril.SSA.HeapLocal.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A H U V W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Nominal A U] [Nominal A V] [Nominal A W]

theorem seq_ok {t : U → V → W} (ht : ∀ (π : FinPerm A) x y, π • t x y = t (π • x) (π • y))
    {c : Global A U H} {d : Global A V H} {B D s : Finset A} {u v w : H} {x : U} {y : V}
    (hs : FunSupports (↑s : Set A) d.val) (hb : Disjoint B s) (hd : Disjoint D (supp x))
    (ex : c.val u = Out.ok B (v, x)) (ey : d.val v = Out.ok D (w, y)) :
    (seq c d t ht).val u = Out.ok (B ∪ D) (w, t x y) := by
  change Out.bind (c.val u) (next d t) = _
  rw [ex, Out.bind_ok (next_support ht hs) hb, next, ey,
    Out.bind_ok (collect_support (H := H) ht x) hd, collect, Out.hide_ok, Finset.union_empty, Out.hide_ok]

variable [Store A H] {X Y : Family A H} {b : Bool}

omit [Store A H] in
private theorem forgetPair_smul (π : FinPerm A) (w : H × tensor X Y) :
    π • forgetPair w = forgetPair (π • w) := by
  rw [forgetPair, Out.smul_ok, Finset.map_empty]; rfl

private theorem union_support (h g : H) :
    supp (𝔸 := A) (Store.union A h g) ⊆ supp h ∪ supp g := by
  rw [← supp_prod]
  exact supp_map_subset (fun z : H × H => Store.union A z.1 z.2)
    (fun π p => (Store.smul_union π p.1 p.2).symm) (h, g)

omit [Infinite A] in
private theorem union_sep {x y z : H} (h : Disjoint (domain A x) (domain A y))
    (k : Disjoint (domain A x) (domain A z)) : Disjoint (domain A x) (domain A (Store.union A y z)) := by
  simp only [domain, Store.union_dom, Finset.disjoint_union_right]
  exact ⟨h, k⟩

omit [Infinite A] in
private theorem shuffle {u v : H} (h : Disjoint (domain A u) (domain A v)) (w : H) :
    Store.union A u (Store.union A v w) = Store.union A v (Store.union A u w) := by
  rw [← Store.union_assoc, Store.union_comm h, Store.union_assoc]

private theorem seq_local {t : X → Y → W} (ht : ∀ (π : FinPerm A) x y, π • t x y = t (π • x) (π • y))
    {c : Global A X H} {d : Global A Y H} {a : T b X} {r : T b Y} (hc : Realises c a) (hd : Realises d r)
    {B D : Finset A} {x : X} {y : Y} (ex : a.run = Out.ok B x) (ey : r.run = Out.ok D y)
    {g : H} (h : Disjoint (domain A a.heap) (domain A r.heap))
    (hg : Disjoint (domain A a.heap ∪ domain A r.heap) (domain A g))
    (hb : Disjoint B (supp r.heap)) (hb' : Disjoint B (supp g)) (hs : Disjoint B d.property.choose)
    (hx : Disjoint D (supp x)) (hy : Disjoint D (supp g)) :
    (seq c d t ht).val (Store.union A (Store.union A a.heap r.heap) g) =
      Out.ok (B ∪ D) (Store.union A (Store.union A (Y.fp y) (X.fp x)) g, t x y) := by
  obtain ⟨ha, hr⟩ := Finset.disjoint_union_left.mp hg
  have h₁ := hc (Store.union A r.heap g) (union_sep h ha)
  have hu := (Finset.disjoint_union_right.mpr ⟨hb, hb'⟩).mono_right (union_support _ _)
  rw [ex, frame_ok x _ hu, ← Store.union_assoc] at h₁
  have hf := fresh_sep h.symm ex (hb.mono_right (Store.dom_subset_supp _))
  have h₂ := hd (Store.union A (X.fp x) g) (union_sep hf hr)
  have hv := (Finset.disjoint_union_right.mpr ⟨hx.mono_right (supp_map_subset X.fp X.fp_smul x), hy⟩)
    |>.mono_right (union_support _ _)
  rw [ey, frame_ok y _ hv, shuffle hf, ← Store.union_assoc (Y.fp y)] at h₂
  exact seq_ok ht d.property.choose_spec hs hx h₁ h₂

private theorem seq_bottom {t : X → Y → W} (ht : ∀ (π : FinPerm A) x y, π • t x y = t (π • x) (π • y))
    {c : Global A X H} {d : Global A Y H} {a : T b X} {r : T b Y} (hc : Realises c a) (hd : Realises d r)
    {g : H} (h : Disjoint (domain A a.heap) (domain A r.heap))
    (hg : Disjoint (domain A a.heap ∪ domain A r.heap) (domain A g))
    (e : a.run = Out.fail ∨ r.run = Out.fail) :
    (seq c d t ht).val (Store.union A (Store.union A a.heap r.heap) g) = Out.fail := by
  obtain ⟨ha, hr⟩ := Finset.disjoint_union_left.mp hg
  change Out.bind (c.val _) (next d t) = _
  rw [Store.union_assoc, hc _ (union_sep h ha)]
  rcases Out.fresh a.run (supp r.heap ∪ supp g ∪ d.property.choose) with e' | ⟨B, x, ex, hb⟩
  · rw [e', frame_fail, Out.fail_bind]
  · have ey := e.resolve_left (by rw [ex]; intro he; cases he)
    obtain ⟨hb, hs⟩ := Finset.disjoint_union_right.mp hb
    have hf := fresh_sep h.symm ex ((hb.mono_right Finset.subset_union_left).mono_right (Store.dom_subset_supp _))
    rw [ex, frame_ok x _ (hb.mono_right (union_support _ _)),
      Out.bind_ok (next_support ht d.property.choose_spec) hs, next, shuffle hf.symm,
      hd _ (union_sep hf hr), ey, frame_fail, Out.fail_bind, Out.hide_fail]

/-- Both global orders produce exactly the framed parallel outcome on every extension. -/
theorem separate (p : tensor (T b X) (T b Y)) {c : Global A X H} {d : Global A Y H}
    (hc : Realises c p.fst) (hd : Realises d p.snd) (g : H) (hg : Disjoint (domain A p.fp) (domain A g)) :
    (leftFirst c d).val (Store.union A p.fp g) = framePair (parallel b X Y p).run g ∧
    (rightFirst c d).val (Store.union A p.fp g) = framePair (parallel b X Y p).run g := by
  have h : Disjoint (domain A p.fst.heap) (domain A p.snd.heap) := separate_inputs p
  have hp : p.fp = Store.union A p.fst.heap p.snd.heap := (Store.join_iff.mp p.join).2
  rw [hp] at hg ⊢
  rw [show domain A _ = _ from Store.union_dom _ _] at hg
  have hg' : Disjoint (domain A p.snd.heap ∪ domain A p.fst.heap) (domain A g) := by rw [Finset.union_comm]; exact hg
  have fail (e : p.fst.run = Out.fail ∨ p.snd.run = Out.fail) :
      (leftFirst c d).val (Store.union A (Store.union A p.fst.heap p.snd.heap) g) = framePair (parallel b X Y p).run g ∧
      (rightFirst c d).val (Store.union A (Store.union A p.fst.heap p.snd.heap) g) =
        framePair (parallel b X Y p).run g := by
    rw [(parallel_fail p e).1, framePair, frame_fail, Out.fail_bind]
    refine ⟨seq_bottom _ hc hd h hg e, ?_⟩
    rw [Store.union_comm h]
    exact seq_bottom _ hd hc h.symm hg' e.symm
  rcases apart_runs p.fst p.snd (supp g ∪ c.property.choose ∪ d.property.choose)
    with e | e | ⟨B, x, D, y, ex, ey, hy, hx, hb, hd', hbs, hds⟩
  · exact fail (.inl e)
  · exact fail (.inr e)
  · simp only [Finset.disjoint_union_right] at hbs hds
    obtain ⟨he, hl, _⟩ := parallel_ok p ex ey hy hx hb hd'
    rw [hl, framePair, frame_ok _ g (Finset.disjoint_union_left.mpr ⟨hbs.1.1, hds.1.1⟩),
      Out.equivariant_bind_ok forgetPair_smul, forgetPair, Out.hide_ok, Finset.union_empty]
    change _ = Out.ok (B ∪ D) (Store.union A (Store.union A (X.fp x) (Y.fp y)) g, (x, y)) ∧
      _ = Out.ok (B ∪ D) (Store.union A (Store.union A (X.fp x) (Y.fp y)) g, (x, y))
    constructor
    · rw [Store.union_comm he]
      exact seq_local _ hc hd ex ey h hg hb hbs.1.1 hbs.2 hx hds.1.1
    · rw [Store.union_comm h, Finset.union_comm B D]
      exact seq_local _ hd hc ey ex h.symm hg' hd' hds.1.1 hds.1.2 hy hbs.1.1

theorem separate_total (p : tensor (T false X) (T false Y)) {c : Global A X H} {d : Global A Y H}
    (hc : Realises c p.fst) (hd : Realises d p.snd) (g : H) (hg : Disjoint (domain A p.fp) (domain A g)) :
    (leftFirst c d).val (Store.union A p.fp g) = (rightFirst c d).val (Store.union A p.fp g) ∧
    (leftFirst c d).val (Store.union A p.fp g) ≠ Out.fail := by
  obtain ⟨l, r⟩ := separate p hc hd g hg
  refine ⟨l.trans r.symm, ?_⟩
  rw [l]
  let a := parallel false X Y p
  change framePair a.run g ≠ _
  rcases Out.fresh a.run (supp g) with e | ⟨B, w, e, he⟩
  · cases failure_iff.mp (e ▸ a.valid)
  · rw [e, framePair, frame_ok w g he, Out.equivariant_bind_ok forgetPair_smul,
      forgetPair, Out.hide_ok]
    intro eq; cases eq

end Silmaril.SSA.HeapLocal.Proofs

module

public import Silmaril.SSA.RALockTranslation.Reacquire.Defs

/-! A private deallocation and a guarded read across two sections in
Neel Krishnaswami's heap and RA thread models. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]

private theorem support_back (v : Val A) : Supports (↑(supp (𝔸 := A) v) : Set A) (readBack v) := by
  refine supports_set fun π hf q h => ?_
  change π • q.1 = _ ∧ π • q.2 = _
  rw [h.1, h.2]
  exact ⟨supp_supports v π hf, NomSepAlg.smul_emp π⟩

private theorem read_fixed (h : Heap A) (y : A) (v : Val A) (hy : h.val y = some v) :
    (heapThreads A).Triple (heapSection (heapFamily (fixedHeap h)) (headRead y)) {Heap.empty} (readBack v) := by
  have hs := Tree.supports_op (supp_supports (𝔸 := A) (⟨.read, y⟩ : (heapSig A).Act))
  have ht := support_back v
  refine (section_iff (heapFamily_determinate _) hs ht).mpr ?_
  have hq : Supports (↑(supp v ∪ (fixedHeap h).s) : Set A) (starPost (readBack v) (guard (fixedHeap h))) := by
    rw [Finset.coe_union]
    exact supports_starPost ht (supports_guard _)
  refine LocalAct.triple Heap.w1 (heap_localAct _) hq ?_
  rintro w ⟨p, k, hp, hk, hj⟩
  have he := Heap.join_val (join_comm hj) (show k.val y = some v from (congrFun hk y).trans hy)
  refine ⟨by rw [SSA.step_read, he]; exact Option.some_ne_none _, ?_⟩
  intro O B b z ho hm hb _ _
  obtain ⟨_, rfl, rfl⟩ := SSA.read_mem he ho hm hb
  exact ⟨p, k, ⟨rfl, hp⟩, hk, hj⟩

/-- The second section gets the guarded value, keeping its private
zero histories. Fits and disjoint domains are enforced by separation. -/
theorem free_then_read (l τ x y : A) (h : Heap A) (u v : Val A) (hy : h.val y = some v) :
    (raLockM A (Val A) One).Thread (Registered (fixedRegistry l h)) (freeThenRead l τ x y h)
      (pre τ (star {Heap.single x u} (zeros A))) (result (starPost (readBack v) (zeros A))) := by
  let g := fixedRegistry l h
  have hs := Tree.supports_op (supp_supports (𝔸 := A) (⟨.free, x⟩ : (heapSig A).Act))
  have ht := Tree.supports_op (supp_supports (𝔸 := A) (⟨.read, y⟩ : (heapSig A).Act))
  have hq : Supports (↑(∅ : Finset A) : Set A) {q : Tick × Heap A | q.2 = Heap.empty} :=
    supports_snd_mem (supports_emp (𝔸 := A) (W := Heap A))
  have hf := (section_iff (heapFamily_determinate (fixedHeap h)) hs hq).mpr
    (Triple.frame hq (supports_guard (fixedHeap h)) (heap_free x u))
  have fr := registered_retired g () τ hs hq hf
  have hr := support_back v
  refine sequence fr (fun p => registered_retired g () p.2 ht hr (read_fixed h y v hy))
    (supports_locked (g.family ()) l (k := fun _ : Tick => headRead y) (fun π hp _ => ht π hp))
    (supports_retired hr)

/-- Both clients regain the same guarded value under every interleaving. -/
theorem parallel_reacquire (l τ ρ x z y : A) (h : Heap A) (u b v : Val A) (hy : h.val y = some v) :
    let g := fixedRegistry l h
    let Q := result (starPost (readBack v) (zeros A))
    (lockMachine g.locks).Triple
      (g.sched.inter (freeThenRead l τ x y h) (freeThenRead l ρ z y h))
      (star (up Unit (star (pre τ (star {Heap.single x u} (zeros A)))
        (pre ρ (star {Heap.single z b} (zeros A))))) (LockInv g.locks))
      (starPost (upPost Unit (parPost A Q Q)) (LockInv g.locks)) := by
  let g := fixedRegistry l h
  exact parallel g (K := supp (g.family ())) (fun _ => Finset.Subset.refl _) (fun _ _ _ => rfl)
    (free_then_read l τ x y h u v hy) (free_then_read l ρ z y h b v hy)

/-- Initialize both private heaps and one free lock with zero views.
Only keys must be disjoint. Stored pointers can name the other parts. -/
theorem parallel_initial {L Srt : Type} {El : Srt → Type} [∀ i, Nominal A (El i)] [DecidableEq L]
    (g : Registry A L El) (i : L) (τ ρ : A) {P T : Set (Heap A)} {p q k : Heap A}
    (hp : p ∈ P) (hq : q ∈ T) (hk : k ∈ guard (g.inv i))
    (ht : p.val τ = none) (hr : q.val ρ = none) (hl : k.val (g.key i) = none)
    (hpair : Disjoint (insert τ p.dom) (insert ρ q.dom))
    (hall : Disjoint ({τ, ρ} ∪ (p.union q).dom) (insert (g.key i) k.dom)) :
    ∃ w, (w, Free.some {i}) ∈ star (up L (star (pre τ P) (pre ρ T))) (LockInv g.locks) := by
  let seed (D : Finset A) (h : Heap A) : WStore A (Val A) := ⟨initial D h, initial_wf D h⟩
  let a := seed {τ} p
  let b := seed {ρ} q
  let c := seed {g.key i} k
  let u := seed ({τ} ∪ {ρ}) (p.union q)
  let w := seed (({τ} ∪ {ρ}) ∪ {g.key i}) ((p.union q).union k)
  have hab : Join a b u := initial_join {τ} {ρ} p q (by simpa only [Finset.singleton_union] using hpair)
  have huc : Join u c w := initial_join ({τ} ∪ {ρ}) {g.key i} _ _
    (by simpa only [Finset.singleton_union] using hall)
  have hc : c ∈ g.locks.R i := ⟨rfl, k.val, hk, initial_sc _ _ hl⟩
  exact ⟨w, (u, .none), (c, .some {i}),
    ⟨⟨a, b, ⟨p, hp, initial_sc τ p ht⟩, ⟨q, hq, initial_sc ρ q hr⟩, hab⟩, rfl⟩,
    ⟨{i}, c, emp, rfl, BigStar.cons (Finset.notMem_empty _) hc BigStar.nil (join_emp _), join_emp _⟩,
    huc, Or.inl ⟨rfl, rfl⟩⟩

end SSA.RALockTranslation.Proofs

module

public import Silmaril.SSA.RALockTranslation.Aware.Defs

/-! Relating entire §8.8 heap threads to Neel Krishnaswami's §8.7
take and exhale actions. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {F : Fam A Unit (Heap A)} {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (trackedSig A).R X} {s t K D : Finset A} {alloc : Bool}

omit [Infinite A] in
theorem supports_plain (hs : Supports (↑s : Set A) c) : Supports (↑s : Set A) (plain c) := by
  refine Tree.mapSig_supports ?_ ?_ hs
  · rintro π ⟨k | (i | i), v⟩ <;> rfl
  rintro π ⟨k | (i | i), v⟩ r <;> rfl

private theorem covered_typed {a : (trackedSig A).Act} (ha : coveredAct alloc D a) :
    TAct One (heapMachine A) (plainAct a) := by
  obtain ⟨k | (i | i), v⟩ := a
  · exact TAct.base _ (GAct.loc (GLocal.base _ (heap_localAct _)))
  · exact TAct.take _
  · exact TAct.base _ (GAct.loc (GLocal.exhale _ ha))

private theorem empty_binder {h h' : Heap A} {a : (heapSig A).Act} {b : (heapSig A).R a}
    {O : Set (Res A ((heapSig A).R a × Heap A))} {B : Finset A}
    (hn : a.kind ≠ .alloc) (ho : (heapMachine A).step a h = some O)
    (hm : Res.mk B (b, h') ∈ O) (hb : B ⊆ supp (b, h')) : B = ∅ := by
  have enabled := Option.ne_none_iff_exists'.mpr ⟨_, ho⟩
  obtain ⟨k, v⟩ := a
  cases k with
  | alloc => exact (hn rfl).elim
  | read =>
    obtain ⟨_, hv⟩ := SSA.read_ne_none enabled
    exact (SSA.read_mem hv ho hm hb).1
  | write =>
    obtain ⟨_, _⟩ := v
    exact (SSA.write_mem (SSA.write_ne_none enabled) ho hm hb).1
  | free => exact (SSA.free_mem (SSA.free_ne_none enabled) ho hm hb).1
  | ch =>
    rw [SSA.step_ch] at ho
    obtain rfl := Option.some.inj ho
    rcases hm with e | e <;>
      exact Finset.eq_empty_iff_forall_notMem.mpr fun a ha =>
        Finset.disjoint_left.mp (Res.eq_of_mk_eq_mk_empty e).2 ha (hb ha)

private theorem plain_enabled {a : (trackedSig A).Act} {h : Heap A}
    (hn : (tracked A).step a (h, Kn.some K) ≠ none) :
    (heapThreads A).step (plainAct a) h ≠ none := by
  obtain ⟨k | (i | i), v⟩ := a
  · intro e
    change (heapMachine A).step ⟨k, v⟩ h = none at e
    apply hn
    change ((heapMachine A).step ⟨k, v⟩ h).map _ = none
    rw [e]
    rfl
  · exact Option.some_ne_none _
  change orFault (giveKSet v h K) ≠ none at hn
  obtain ⟨_, b, p, k, hj, hk, _⟩ := orFault_ne_none hn
  have H : (exhaleSet v h).Nonempty := ⟨_, b, p, k, hj, hk, rfl⟩
  intro bad
  change orFault (exhaleSet v h) = none at bad
  rw [orFault, ite_eq_right H.ne_empty] at bad
  cases bad

private theorem replay {J B : Finset A} {a : (trackedSig A).Act}
    {κ : (trackedSig A).R a → Tree (trackedSig A).R X}
    {r : (sourceSig A).R (plainAct a)} {h h' : Heap A}
    {O : Set (Res A ((sourceSig A).R (plainAct a) × Heap A))}
    (ha : coveredAct alloc D a) (hs : Supports (↑J : Set A) (Tree.node a κ))
    (hJ : supp h ⊆ J) (hK : K ⊆ J) (hD : D ⊆ K) (hall : alloc = false → J ⊆ K)
    (ho : (heapThreads A).step (plainAct a) h = some O) (hm : Res.mk B (r, h') ∈ O)
    (hb : B ⊆ supp (r, h')) (hd : Disjoint B J) :
    ∃ C K', (tracked A).Step (Tree.node a κ) (h, Kn.some K) C
        (κ (plainReply a r)) (h', Kn.some K') ∧
      K ⊆ K' ∧ Disjoint C J ∧ C ⊆ B ∪ supp h' ∧ (alloc = false → C ⊆ K') := by
  obtain ⟨k | (i | i), v⟩ := a
  · have hdK := hd.mono_right ((supp_subset (Kn.supports_some K)).trans hK)
    refine ⟨B, K, ?_, Finset.Subset.refl _, hd, Finset.subset_union_left, fun ea => ?_⟩
    · change (heapMachine A).step ⟨k, v⟩ h = some O at ho
      refine ⟨⟨.inl k, v⟩, κ, keepSet O (Kn.some K), r, rfl, ?_, ⟨B, r, h', hm, hdK, rfl⟩,
        ?_, ⟨J, hs, hd⟩, ?_, rfl⟩
      · change ((heapMachine A).step ⟨k, v⟩ h).map _ = _
        rw [ho]
        rfl
      · change B ⊆ supp (r, h', Kn.some K)
        rw [supp_prod, supp_prod, ← Finset.union_assoc, ← supp_prod]
        exact hb.trans Finset.subset_union_left
      rw [supp_knownState]
      exact hd.mono_right (Finset.union_subset hJ hK)
    rw [empty_binder (a := ⟨k, v⟩) (ha ea) ho hm hb]
    exact Finset.empty_subset _
  · cases i
    cases r
    change Fam A Unit (Heap A) at v
    change some (takeSet v h) = some O at ho
    obtain rfl := Option.some.inj ho
    obtain ⟨⟨⟩, p, u, hp, hj, he⟩ := hm
    obtain rfl := congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty he).1
    let L : Silmaril.SSA.RetainedNames.Context A One (Heap A) :=
      ⟨fun _ => v, fun _ => (), fun _ _ _ _ => rfl, fun _ => supp_unit ()⟩
    have dis : Disjoint (J \ (K ∪ supp v)) (supp p) := by
      refine Finset.disjoint_left.mpr fun a h₁ h₂ => ?_
      obtain ⟨hj, hn⟩ := Finset.mem_sdiff.mp h₁
      cases alloc
      · exact hn (Finset.mem_union_left _ (hall rfl hj))
      exact hn (Finset.union_subset_union_left hD (ha rfl p hp h₂))
    have st := Silmaril.SSA.RetainedNames.take_step (heapMachine A) L () κ hs hJ dis hp hj
    refine ⟨_, _, st, Finset.subset_union_left, ?_, ?_,
      fun _ => Finset.sdiff_subset.trans Finset.subset_union_right⟩
    · refine Finset.disjoint_left.mpr fun a ha hz => ?_
      exact Finset.disjoint_left.mp dis (Finset.mem_sdiff.mpr ⟨hz, (Finset.mem_sdiff.mp ha).2⟩)
        (Finset.mem_sdiff.mp ha).1
    rw [Heap.w1 _ _ _ hj]
    exact Finset.sdiff_subset.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  cases i
  cases r
  change Fam A Unit (Heap A) at v
  change orFault (exhaleSet v h) = some O at ho
  rw [← orFault_eq_some ho] at hm
  obtain ⟨⟨⟩, u, p, hj, hp, he⟩ := hm
  erw [supp_unit, Finset.empty_sdiff] at he
  obtain rfl := congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty he).1
  let L : Silmaril.SSA.RetainedNames.Context A One (Heap A) :=
    ⟨fun _ => v, fun _ => (), fun _ _ _ _ => rfl, fun _ => supp_unit ()⟩
  exact ⟨_, _, Silmaril.SSA.RetainedNames.give_step (heapMachine A) L () κ hs hp hj,
    Finset.subset_union_left, Finset.disjoint_empty_left _, Finset.empty_subset _, fun _ => Finset.empty_subset _⟩

private theorem plain_safe {p : Heap A} {J : Finset A}
    (ha : Acts (coveredAct alloc D) c) (hs : Supports (↑J : Set A) c)
    (hw : supp p ⊆ J) (hk : K ⊆ J) (hd : D ⊆ K) (hall : alloc = false → J ⊆ K)
    (hg : (tracked A).Good emp (knPost Q) J c (p, Kn.some K)) :
    (heapThreads A).Safe {emp} J (plain c) p (fun _ => Q) := by
  refine ⟨fun E u h => ∃ t, ∃ J K : Finset A, u = plain t ∧ Acts (coveredAct alloc D) t ∧
    Supports (↑J : Set A) t ∧ supp h ⊆ J ∧ K ⊆ J ∧ D ⊆ K ∧ (alloc = false → J ⊆ K) ∧
    J ⊆ E ∧ (tracked A).Good emp (knPost Q) J t (h, Kn.some K),
    ⟨c, J, K, rfl, ha, hs, hw, hk, hd, hall, Finset.Subset.refl _, hg⟩, ?_⟩
  rintro E u h ⟨t, J, K, rfl, act, sup, hJ, hK, hD, covers, sub, good⟩
  have hu := supports_mono sub (supports_plain sup)
  refine ⟨hu, ?_, ?_⟩
  · intro x hx
    obtain rfl := Tree.mapSig_eq_ret_iff.mp hx
    obtain ⟨_, he, hp⟩ := good.2 ∅ x _ (.ret _ _) (Finset.disjoint_empty_left _)
    obtain rfl := join_func (join_emp _) he
    exact hp.1
  rintro _ _ f w rfl hj hfw
  obtain rfl := join_func (join_emp h) hj
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · erw [plain, Tree.mapSig_bot]
    exact ⟨fun _ _ he => (Tree.bot_ne_node _ _ he).elim,
      fun _ _ _ _ ⟨_, _, _, _, he, _⟩ => (Tree.bot_ne_node _ _ he).elim⟩
  · erw [plain, Tree.mapSig_ret]
    exact ⟨fun _ _ he => (Tree.ret_ne_node _ _ _ he).elim,
      fun _ _ _ _ ⟨_, _, _, _, he, _⟩ => (Tree.ret_ne_node _ _ _ he).elim⟩
  have enabled : (tracked A).step a (h, Kn.some K) ≠ none :=
    fun e => good.1 ⟨_, _, _, _, .refl _ _, rfl, e⟩
  have hn := plain_enabled enabled
  have hl := TAct.persAct Heap.w1 (covered_typed act.node.1)
  erw [plain, Tree.mapSig_node] at hu ⊢
  refine ⟨fun _ _ he => by rw [← Tree.node_act_inj he]; exact hl.safe hn hfw, ?_⟩
  intro B N u' w' st fresh
  obtain ⟨_, _, ho, hm, hb, _, hfr, _⟩ := st.step.node_inv
  have hd' := fresh.mono_right (supp_subset (Tree.supports_node_act hu))
  obtain ⟨p', hj'⟩ := hl.frame hn hfw ho hm hb hd' hfr
  have alone := hl.step_move Heap.w1 hn hfw st.step hj' (join_emp h) (join_emp p')
    (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)
  obtain ⟨O, b, ho, hm, hb, _, _, rfl⟩ := alone.node_inv
  obtain ⟨C, K', step, old, avoid, hC, clean⟩ :=
    replay act.node.1 sup hJ hK hD covers ho hm hb (fresh.mono_right sub)
  have hstate : supp (𝔸 := A) (h, Kn.some K) ⊆ J := by
    rw [supp_knownState]; exact Finset.union_subset hJ hK
  obtain ⟨sup', hstate'⟩ := step.supports (withKnown_noInvent heap_noInvent Heap.w1) sup
  rw [Finset.union_eq_left.mpr hstate] at sup' hstate'
  rw [supp_knownState, Finset.union_subset_iff] at hstate'
  have hz : supp p' ⊆ N := by
    have hw' := st.supp_state
    rw [Heap.w1 _ _ _ hj'] at hw'
    exact Finset.subset_union_left.trans hw'
  refine ⟨p', emp, p', rfl, join_emp _, hj', _, J ∪ C, K', rfl, act.node.2 _, sup',
    hstate'.1, hstate'.2, hD.trans old, ?_, ?_, (good.step step avoid).mono Finset.subset_union_left⟩
  · exact fun he => Finset.union_subset ((covers he).trans old) (clean he)
  exact Finset.union_subset_union (sub.trans Finset.subset_union_left)
    (hC.trans (Finset.union_subset st.subset hz))

/-- Recover the unrestricted triple from one sufficiently informed
initial knowledge set per private heap. -/
theorem covered_elim (ha : Acts (coveredAct alloc D) c) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q)
    (hk : ∀ p ∈ P, ∃ K, D ⊆ K ∧ (alloc = false → s ∪ t ∪ supp p ⊆ K) ∧
      (tracked A).Triple c {(p, Kn.some K)} (knPost Q)) :
    (heapThreads A).Triple (plain c) P Q := by
  refine Safe.triple₀ source_equivariant ht fun p hp => ?_
  obtain ⟨K, hd, hcov, good⟩ := hk p hp
  let J := (s ∪ t ∪ supp p) ∪ K
  have h₁ : s ⊆ J := fun a ha => by simp [J, ha]
  have h₂ : t ⊆ J := fun a ha => by simp [J, ha]
  have h₃ : supp p ⊆ J := Finset.subset_union_right.trans Finset.subset_union_left
  refine ⟨J, plain_safe ha (supports_mono h₁ hs) h₃ Finset.subset_union_right hd
    (fun e => Finset.union_subset (hcov e) (Finset.Subset.refl _)) ?_⟩
  exact good.good (supports_knPost ht) rfl (join_emp _)
    (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact h₂)

/-- In particular, checking all initial known sets suffices. -/
theorem covered_all (ha : Acts (coveredAct alloc D) c) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (tr : (tracked A).Triple c (kn P) (knPost Q)) :
    (heapThreads A).Triple (plain c) P Q := by
  refine covered_elim ha hs ht fun p hp => ⟨D ∪ (s ∪ t ∪ supp p), Finset.subset_union_left,
    fun _ => Finset.subset_union_right, ?_⟩
  rintro _ rfl
  exact tr _ ⟨hp, _, rfl⟩

/-- Compile a whole known-name contract into the fixed-key RA
protocol. The target preserves the observation of the reply and
heap. Its state has no knowledge component. -/
theorem covered_plan {L Srt : Type} [DecidableEq L] {El : Srt → Type} [∀ i, Nominal A (El i)]
    {g : Registry A L El} {τ : A} {r : Bool} {held : Finset L} {out : X → Finset L}
    {d : Tree (raLockSig A (Val A) El).R X} {u : Finset A}
    (ha : Acts (coveredAct alloc D) c) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (plan : Plan g τ r held out (plain c) d)
    (hr : FunSupports (↑u : Set A) (fun x => reserves g (out x)))
    (tr : (tracked A).Triple c (kn P) (knPost Q)) :
    (raLockM A (Val A) El).Thread (Registered g) d (carry g τ r P held) (carried g τ r Q out) := by
  exact plan_thread plan hr ht (covered_all ha hs ht tr)

omit [Nominal A X] in
/-- The unrestricted thread obeys the pinned action discipline. -/
theorem covered_plain (ha : Acts (coveredAct alloc D) c) : Acts (TAct One (heapMachine A)) (plain c) := by
  refine ⟨fun u => ∃ t, Acts (coveredAct alloc D) t ∧ u = plain t, ⟨c, ha, rfl⟩, ?_⟩
  rintro _ a κ ⟨t, ht, rfl⟩ e
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨b, f, rfl⟩
  · erw [plain, Tree.mapSig_bot] at e
    exact (Tree.bot_ne_node _ _ e).elim
  · erw [plain, Tree.mapSig_ret] at e
    exact (Tree.ret_ne_node _ _ _ e).elim
  erw [plain, Tree.mapSig_node] at e
  obtain rfl := Tree.node_act_inj e
  obtain rfl := Tree.node_inj e
  exact ⟨covered_typed ht.node.1, fun r => ⟨f (plainReply b r), ht.node.2 _, rfl⟩⟩

end SSA.RALockTranslation.Proofs

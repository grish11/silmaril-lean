module

public import Silmaril.SSA.RALockTranslation.Aware.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Bisim.Thms

/-! From Neel Krishnaswami's unrestricted heap threads to the
known-name machine. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {F : Fam A Unit (Heap A)} {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (trackedSig A).R X} {s t K D : Finset A} {alloc : Bool}

omit [Infinite A] [Nominal A X] in
theorem plain_body (b : Tree (heapSig A).R X) : plain (trackedBody b) = embed A (Heap A) One b := by
  refine Tree.eq_of_bisim (fun t t' => ∃ u, t = plain (trackedBody u) ∧ t' = embed A (Heap A) One u)
    ?_ ⟨b, rfl, rfl⟩
  rintro _ _ ⟨u, rfl, rfl⟩
  rcases Tree.cases u with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
  · left; erw [plain, trackedBody, embed, Tree.mapSig_bot, Tree.mapSig_bot, Tree.mapSig_bot]
  · left; erw [plain, trackedBody, embed, Tree.mapSig_ret, Tree.mapSig_ret, Tree.mapSig_ret]
  right; right; right
  erw [plain, trackedBody, embed, Tree.mapSig_node, Tree.mapSig_node, Tree.mapSig_node]
  exact ⟨_, _, _, rfl, rfl, fun r => ⟨κ r, rfl, rfl⟩⟩

omit [Infinite A] [Nominal A X] in
theorem plain_section (b : Tree (heapSig A).R X) (F : Fam A Unit (Heap A)) :
    plain (trackedSection F b) = heapSection F b := by
  unfold trackedSection heapSection plain
  erw [Tree.mapSig_node]
  refine Tree.node_congr rfl fun _ _ _ => ?_
  erw [Tree.mapSig_bind]
  change (plain (trackedBody b)).bind _ = _
  rw [plain_body]
  congr 1
  funext x
  unfold trackedGive release
  erw [Tree.mapSig_node]
  exact Tree.node_congr rfl fun _ _ _ => Tree.mapSig_ret _ _ _

private theorem tracked_enabled {a : (trackedSig A).Act} {w : Heap A}
    (hn : (heapThreads A).step (plainAct a) w ≠ none) :
    (tracked A).step a (w, Kn.some K) ≠ none := by
  obtain ⟨k | (i | i), v⟩ := a
  · change (heapMachine A).step ⟨k, v⟩ w ≠ none at hn
    obtain ⟨O, ho⟩ := Option.ne_none_iff_exists'.mp hn
    change ((heapMachine A).step ⟨k, v⟩ w).map _ ≠ none
    rw [ho]
    exact Option.some_ne_none _
  · exact Option.some_ne_none _
  change orFault (exhaleSet v w) ≠ none at hn
  obtain ⟨_, b, p, k, hj, hk, _⟩ := orFault_ne_none hn
  have H : (giveKSet v w K).Nonempty := ⟨_, b, p, k, hj, hk, rfl⟩
  change orFault (giveKSet v w K) ≠ none
  rw [orFault, ite_eq_right H.ne_empty]
  exact Option.some_ne_none _

private theorem project {a : (trackedSig A).Act} {w w' : Heap A} {k' : Kn A}
    {r : (trackedSig A).R a} {O : Set (Res A ((trackedSig A).R a × (Heap A × Kn A)))}
    {U : Set (Res A ((sourceSig A).R (plainAct a) × Heap A))} {B : Finset A}
    (hu : (heapThreads A).step (plainAct a) w = some U)
    (ho : (tracked A).step a (w, Kn.some K) = some O)
    (hm : Res.mk B (r, w', k') ∈ O) (hb : B ⊆ supp (r, w', k'))
    (hd : Disjoint B (supp w ∪ K)) (ha : Disjoint B (supp a)) :
    ∃ K' C, k' = Kn.some K' ∧ C ⊆ B ∧ Res.mk C ((plainReply a).symm r, w') ∈ U ∧
      C ⊆ supp ((plainReply a).symm r, w') := by
  obtain ⟨k | (i | i), v⟩ := a
  · change (heapMachine A).step ⟨k, v⟩ w = some U at hu
    change ((heapMachine A).step ⟨k, v⟩ w).map _ = some O at ho
    rw [hu] at ho
    obtain rfl := Option.some.inj ho
    obtain ⟨hh, rfl⟩ := keep_project hm
    refine ⟨K, B, rfl, Finset.Subset.refl _, hh, ?_⟩
    rw [supp_prod, supp_knownState, ← Finset.union_assoc, ← supp_prod] at hb
    exact fun a he => (Finset.mem_union.mp (hb he)).resolve_right
      (Finset.disjoint_left.mp (hd.mono_right Finset.subset_union_right) he)
  · cases i
    change Fam A Unit (Heap A) at v
    change some (takeKSet v w K) = some O at ho
    change some (takeSet v w) = some U at hu
    obtain rfl := Option.some.inj ho
    obtain rfl := Option.some.inj hu
    rw [ActSig.supp_act] at ha
    have hh := takeKSet_take hm ha (hd.mono_right Finset.subset_union_left) (hd.mono_right Finset.subset_union_right)
    obtain ⟨_, _, _, _, _, _, he⟩ := hm
    obtain ⟨π, he, _⟩ := Res.mk_eq_mk.mp he.symm
    have hk := congrArg (fun z => z.2.2) he
    exact ⟨_, ∅, hk.symm, Finset.empty_subset _, hh, Finset.empty_subset _⟩
  cases i
  cases r
  change Fam A Unit (Heap A) at v
  change orFault (giveKSet v w K) = some O at ho
  change orFault (exhaleSet v w) = some U at hu
  rw [← orFault_eq_some ho] at hm
  rw [← orFault_eq_some hu]
  obtain ⟨⟨⟩, y, h, hj, hk, eq⟩ := hm
  erw [supp_unit, Finset.empty_sdiff] at eq
  have eq' := (Res.eq_of_mk_eq_mk_empty eq).1
  obtain rfl := congrArg (fun z => z.2.1) eq'
  refine ⟨_, ∅, congrArg (fun z => z.2.2) eq', Finset.empty_subset _, ⟨(), _, h, hj, hk, ?_⟩,
    Finset.empty_subset _⟩
  erw [supp_unit, Finset.empty_sdiff]
  rfl

private theorem tracked_of_safe {p : Heap A} (hs : Supports (↑D : Set A) c)
    (h : (heapThreads A).Safe {emp} D (plain c) p (fun _ => Q)) :
    (tracked A).Safe {emp} D c (p, Kn.some K) (fun _ => knPost Q) := by
  refine ⟨fun E t w => Supports (↑E : Set A) t ∧
    (heapThreads A).Safe {emp} E (plain t) w.1 (fun _ => Q) ∧ ∃ H, w.2 = Kn.some H,
    ⟨hs, h, K, rfl⟩, ?_⟩
  rintro E t ⟨p, _⟩ ⟨sup, safe, K, rfl⟩
  refine ⟨sup, ?_, ?_⟩
  · rintro x rfl
    erw [plain, Tree.mapSig_ret] at safe
    exact ⟨safe.ret_mem, K, rfl⟩
  rintro _ _ ⟨f, _⟩ ⟨w, _⟩ rfl hj hf
  obtain rfl := join_func (join_emp _) hj
  obtain ⟨hj, rfl, rfl⟩ := known_join_some.mp hf
  constructor
  · rintro a κ rfl
    erw [plain, Tree.mapSig_node] at safe
    exact tracked_enabled ((safe.unfold.2.2 emp p f w rfl (join_emp _) hj).1 _ _ rfl)
  intro B N t' w' st dis
  have hs' := supports_mono (t := E ∪ supp (w, Kn.some K) ∪ N)
    (Finset.union_subset_union_left Finset.subset_union_left) (st.supports sup)
  obtain ⟨z, k'⟩ := w'
  obtain ⟨a, κ, O, b, rfl, ho, hm, hb, _, hz, rfl, rfl⟩ := st
  erw [plain, Tree.mapSig_node] at safe
  obtain ⟨hn, next⟩ := safe.unfold.2.2 emp p f w rfl (join_emp p) hj
  obtain ⟨U, hu⟩ := Option.ne_none_iff_exists'.mp (hn _ _ rfl)
  rw [supp_knownState] at hz
  obtain ⟨K', C, rfl, hC, hm', hb'⟩ :=
    project hu ho hm hb hz (dis.mono_right (supp_subset (Tree.supports_node_act sup)))
  let b' := (plainReply a).symm b
  have step : (heapThreads A).StepN
      (Tree.node (plainAct a) (fun r => plain (κ (plainReply a r)))) w C (supp (b', z)) (plain (κ b)) z :=
    ⟨plainAct a, _, U, b', rfl, hu, hm', hb', ⟨E, safe.supports, dis.mono_left hC⟩,
      (hz.mono_left hC).mono_right Finset.subset_union_left, by simp [b'], rfl⟩
  obtain ⟨r, _, _, rfl, ha, hj', safe'⟩ := next _ _ _ _ step (dis.mono_left hC)
  obtain rfl := join_func (join_emp _) ha
  refine ⟨(r, Kn.some K'), emp, _, rfl, join_emp _, known_join_some.mpr ⟨hj', rfl, rfl⟩,
    hs', Safe.mono (fun _ _ _ => Set.Subset.rfl) safe' ?_, _, rfl⟩
  have he : supp (𝔸 := A) b' = supp b := by obtain ⟨k | (i | i), v⟩ := a <;> rfl
  rw [supp_knownState, supp_prod, supp_prod, supp_knownState, he]
  exact Finset.union_subset_union (Finset.union_subset_union_right Finset.subset_union_left)
    (Finset.union_subset_union_right Finset.subset_union_left)

/-- Projection of arbitrary `withKnown` steps into unrestricted
steps. Allocation and hidden names can occur together. -/
theorem plain_implies_tracked (ha : Acts (TAct One (heapMachine A)) (plain c))
    (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q)
    (tr : (heapThreads A).Triple (plain c) P Q) :
    (tracked A).Triple c (kn P) (knPost Q) := by
  refine Safe.triple₀ (withKnown_equivariant heap_equivariant) (supports_knPost ht) ?_
  rintro ⟨p, _⟩ ⟨hp, K, rfl⟩
  have hc := supports_mono (t := s ∪ t) Finset.subset_union_left hs
  exact ⟨_, tracked_of_safe hc (tr.safe Heap.w1 (fun _ he => TAct.persAct Heap.w1 he)
    ha ht (supports_plain hc) Finset.subset_union_right hp)⟩

/-- Exact agreement on supported partial contracts under either
coverage condition, including loops and unbalanced transfers. -/
theorem covered_iff (ha : Acts (coveredAct alloc D) c) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) :
    (tracked A).Triple c (kn P) (knPost Q) ↔ (heapThreads A).Triple (plain c) P Q := by
  exact ⟨covered_all ha hs ht, plain_implies_tracked (covered_plain ha) hs ht⟩

/-- Support of the §8.8 section. It need not bound all pointer
values that the protected heap can store. -/
theorem supports_trackedSection (F : Fam A Unit (Heap A)) {b : Tree (heapSig A).R X}
    (hs : Supports (↑s : Set A) b) :
    Supports (↑(supp F ∪ s) : Set A) (trackedSection F b) := by
  have ht : Supports (↑s : Set A) (trackedBody b) :=
    Tree.mapSig_supports (fun _ _ => rfl) (fun _ _ _ => HEq.rfl) hs
  intro π hp
  have hf := supp_supports F π (fun a ha => hp a (Finset.mem_union_left _ ha))
  unfold trackedSection
  rw [Tree.smul_node]
  refine Tree.node_congr (by change (⟨.inr (.take ()), π • F⟩ : (trackedSig A).Act) = _; rw [hf])
    fun _ _ _ => ?_
  erw [Tree.smul_bind, ht π (fun a ha => hp a (Finset.mem_union_right _ ha))]
  congr 1
  funext x
  unfold trackedGive
  rw [Tree.smul_node]
  refine Tree.node_congr (by change (⟨.inr (.give ()), π • F⟩ : (trackedSig A).Act) = _; rw [hf])
    fun _ _ _ => ?_
  rw [Tree.smul_ret, smul_inv_smul]

omit [Nominal A X] in
/-- Check a bracketed section once. Use `Acts.bind` and
`Acts.dagger` to combine sections under the same discipline. -/
theorem covered_section {b : Tree (heapSig A).R X} (hf : F.Determinate)
    (hb : alloc = false → Acts (fun a : (heapSig A).Act => a.kind ≠ .alloc) b)
    (hd : alloc = true → ∀ p ∈ F.sat (), supp p ⊆ D ∪ supp F) :
    Acts (coveredAct alloc D) (trackedSection F b) := by
  refine Acts.node_intro hd fun _ => Acts.bind ?_ (fun x => Acts.node_intro hf (fun _ => Acts.ret _ x))
  refine ⟨fun u => ∃ v : Tree (heapSig A).R X, u = trackedBody v ∧
    (alloc = false → Acts (fun a : (heapSig A).Act => a.kind ≠ .alloc) v), ⟨b, rfl, hb⟩, ?_⟩
  rintro _ a κ ⟨v, rfl, hv⟩ e
  rcases Tree.cases v with rfl | ⟨x, rfl⟩ | ⟨⟨k, w⟩, f, rfl⟩
  · erw [trackedBody, Tree.mapSig_bot] at e
    exact (Tree.bot_ne_node _ _ e).elim
  · erw [trackedBody, Tree.mapSig_ret] at e
    exact (Tree.ret_ne_node _ _ _ e).elim
  erw [trackedBody, Tree.mapSig_node] at e
  obtain rfl := Tree.node_act_inj e
  obtain rfl := Tree.node_inj e
  exact ⟨fun he => (hv he).node.1, fun r => ⟨f r, rfl, fun he => (hv he).node.2 r⟩⟩

end SSA.RALockTranslation.Proofs

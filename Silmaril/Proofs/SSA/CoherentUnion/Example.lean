module

public import Silmaril.SSA.CoherentUnion.Example.Defs
public import Silmaril.SSA.CoherentUnion.Lock.Thms
public import Silmaril.SSA.UniformTotal.Invariant.Thms
public import Silmaril.SSA.KrishnaswamiPoolTotLevels.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
public import Silmaril.SSA.RunEffectStarts.Lock.Thms

/-! Independent Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §4 (O1)(c) at
`95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.CoherentUnion.Example.Proofs

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open scoped Pointwise ProdAlg

noncomputable section

variable {D : Finset ℕ} {ℓ : ℕ} {Post : PostL T K}

private theorem ret_supported : Supports (↑D : Set ℕ) (Tree.ret () : T.Tr ((model ℕ).lab K)) := by
  intro π _
  rw [Tree.smul_ret]

/-- The subject is also the denotation of the standard N1 region.
This uses only its term, independently of N1's assertions. -/
theorem subject_den (ℓ a : ℕ) : (n1L (𝔸 := ℕ)).den (((), a), ℓ) = cycle ℓ := by
  unfold n1L
  rw [CTm.den_acquire, CTm.den_release, Interpretation.val_lg, Designated.SC.Std.val_var_z]
  rfl

/-- Both physical entries are compatible with every allowed lockset
and admit a fitting start above any finite reservation. -/
theorem entries (ℓ : ℕ) (D : Finset ℕ) (q : LPart ℕ (Heap ℕ) T.Fml)
    (mem : q ∈ post ℓ ()) :
    (∀ m O, q.2.Allows m O → HeldInv T.lvl q.1 O) ∧
      HasStart (model ℕ).sig ((model ℕ).lab K) T.sem D q.1 := by
  rcases mem with h | h
  · obtain rfl : q = whole ℓ := h
    exact ⟨fun _ _ _ => (noHeld_cell_iff.mpr rfl).heldInv,
      RunEffects.Starts.hasStart_withLock (thr_precise R) (v := emp) rfl (join_emp emp)⟩
  · obtain rfl : q = share ℓ := h
    let U := D ∪ insert ℓ (supp R)
    have key : ℓ ∈ U := Finset.mem_union_right _ (Finset.mem_insert_self ..)
    have st := start_held (X := (model ℕ).lab K) (W := Heap ℕ) key key
      ((Finset.subset_insert ℓ (supp R)).trans Finset.subset_union_right)
    exact ⟨fun _ _ _ => (noHeld_cell_iff.mpr rfl).heldInv,
      HasStart.of_start Finset.subset_union_left st ⟨_, fitsAt_held (thr_precise R) (cycle ℓ)⟩⟩

/-- At ceiling zero a bare return bounds the cycle at the whole lock. -/
theorem whole_bound (key : ℓ ∈ D) (mem : whole ℓ ∈ Post ()) :
    Bounds Post D (cycle ℓ) (Tree.ret ()) (whole ℓ) := by
  have ret : (model ℕ).Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.ret () : T.Tr ((model ℕ).lab K)) (whole ℓ).1 :=
    Machine.safeD_retRev ret_supported trivial
  have full := RunEffects.Starts.withLock_join (emp : Heap ℕ) ℓ R
  have lower := SSA.SC.Pool.safeD_acquire_release (R := R) rfl (fun _ h => h) full key ret
  exact bound_return (EquivR.acquire_release Heap.w1 mt_equivariant T.sem_smul
    (fun _ _ _ => subset_rfl) full lower ret).1 mem

/-- At ceiling one the cycle is its own total upper bound on the half. -/
theorem share_bound (key : ℓ ∈ D) (mem : share ℓ ∈ Post ()) :
    Bounds Post D (cycle ℓ) (cycle ℓ) (share ℓ) := by
  have low : Below (T.lvl R) 1 ∅ := by change Below 0 1 ∅; simp [Below]
  have total : SafePT Post D (cycle ℓ) (share ℓ) 1 ∅ :=
    cycle_total (cl := halfCell false R) rfl rfl key ret_supported low ⟨mem, fun _ => rfl⟩
  have valid := (project total).conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)
  refine ⟨LeR.refl valid, fun m O allowed => ?_⟩
  obtain ⟨rfl, rfl⟩ := Obs.allows_obs.mp allowed
  exact total

/-- No tree works on both, even at a single reservation and for an arbitrary post. -/
theorem no_common (ℓ : ℕ) (D : Finset ℕ) (Post : PostL T K) (b : T.Tr ((model ℕ).lab K)) :
    ¬ (Bounds Post D (cycle ℓ) b (whole ℓ) ∧ Bounds Post D (cycle ℓ) b (share ℓ)) := by
  rintro ⟨wholeOk, shareOk⟩
  exact acquire_obstruction Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    mt_equivariant mt_noInvent mt_not_blocked T.sem_smul (thr_precise R) shareOk.1
    (wholeOk.2 0 ∅ (Obs.allows_self ..))

/-- Krishnaswami's A∪ fails in the standard heap. Each singleton has
a uniform witness, and their union has only pointwise witnesses. -/
theorem counterexample (ℓ : ℕ) (s : Finset ℕ) :
    Uniform (post ℓ) s (cycle ℓ) {whole ℓ} ∧
    Uniform (post ℓ) s (cycle ℓ) {share ℓ} ∧
    Pointwise (post ℓ) s (cycle ℓ) ({whole ℓ} ∪ {share ℓ}) ∧
    ¬ Uniform (post ℓ) s (cycle ℓ) ({whole ℓ} ∪ {share ℓ}) := by
  have key (cl : LCell T.Fml) : ℓ ∈ supp (cell (Heap ℕ) ℓ cl) := by
    rw [supp_cell]
    exact Finset.mem_insert_self ..
  have left : Uniform (post ℓ) s (cycle ℓ) {whole ℓ} := by
    refine ⟨Tree.ret (), fun q h D _ sub => ?_⟩
    obtain rfl : q = whole ℓ := h
    exact whole_bound (sub (key _)) (.inl rfl)
  have right : Uniform (post ℓ) s (cycle ℓ) {share ℓ} := by
    refine ⟨cycle ℓ, fun q h D _ sub => ?_⟩
    obtain rfl : q = share ℓ := h
    exact share_bound (sub (key _)) (.inr rfl)
  refine ⟨left, right, ?_, ?_⟩
  · rintro q (h | h)
    · obtain ⟨b, ok⟩ := left
      exact ⟨b, ok q h⟩
    · obtain ⟨b, ok⟩ := right
      exact ⟨b, ok q h⟩
  · rintro ⟨b, ok⟩
    let D := s ∪ (supp (whole ℓ).1 ∪ supp (share ℓ).1)
    exact no_common ℓ D (post ℓ) b
      ⟨ok _ (.inl rfl) D Finset.subset_union_left (Finset.subset_union_left.trans Finset.subset_union_right),
       ok _ (.inr rfl) D Finset.subset_union_left (Finset.subset_union_right.trans Finset.subset_union_right)⟩

end
end SSA.Pool.CoherentUnion.Example.Proofs

module

public import Silmaril.SSA.CoherentUnion.Progress.Defs
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRCut.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolForkJoin.Thms

/-! Independent Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §4 (O1)(c) at
`95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
The step analysis adapts Krishnaswami's `Step.safeDTF` in
`lean/SSA/SC/Thread/PoolTotDiv.lean`. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.CoherentUnion.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}
  {O : Finset ℕ}

variable {f g pf : Part A W F} {Q : PostT A W F X} {t : A} {σ σ' : Cfg A S W F X}

omit [DecidableEq A] [Infinite A] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
private theorem beforeReturn_node {a : (thrSigF A F S).Act} {κ : (thrSigF A F S).R a → _}
    (h : beforeReturn c = Tree.node a κ) :
    ∃ k, c = Tree.node a k ∧ κ = fun x => beforeReturn (k x) := by
  apply Tree.bind_eq_node _ h
  intro x e
  rw [beforeReturn, e, Tree.ret_bind] at h
  exact Tree.bot_ne_node _ _ h

private def Shadow (M : Machine A S W) (sem : F → Set (Part A W F)) (lvl : F → ℕ)
    (Q : PostT A W F X) (f : Part A W F) (t : A) (D : Finset A) (σ : Cfg A S W F X) : Prop :=
  ∃ c p pf D₀ O, σ.pool.val t = some (beforeReturn c, p) ∧ Join p f pf ∧ D₀ ⊆ D ∧
    M.SafeDTotRev True sem lvl Q (fun _ _ => ∅) D₀ c pf 0 O

private theorem Shadow.step {s : A} {B N : Finset A} {z : Part A W F}
    (h : Shadow M sem lvl Q f t D σ) (htD : t ∈ D)
    (hf : f.1 = emp) (compat : ∀ r, (∃ v, Join r g v) → ∃ u, Join r f u)
    (fit : FitsAt sem σ g z) (step : Step M sem σ g s B N σ') (hd : Disjoint B D) :
    Shadow M sem lvl Q f t (D ∪ N) σ' := by
  obtain ⟨c, p, pf, D₀, O, ht, jp, sub, hs⟩ := h
  by_cases he : t = s
  swap
  · have other := step.pool_val_other he (Finset.disjoint_right.mp hd htD)
    exact ⟨c, p, pf, D₀, O, other.trans ht, jp, sub.trans Finset.subset_union_left, hs⟩
  subst s
  have next : ∀ {d r}, σ'.pool.val t = some (d, r) → ∃ u, Join r f u := by
    intro d r hr
    obtain ⟨_, fit'⟩ := step.fits ⟨_, fit⟩
    exact compat r (fit'.join_env (join_comm (join_emp g)) hr)
  have inv : ∀ {a : (thrSigF A F S).Act} {κ : (thrSigF A F S).R a → _} {p₁},
      σ.pool.val t = some (Tree.node a κ, p₁) →
      ∃ k, c = Tree.node a k ∧ κ = (fun x => beforeReturn (k x)) ∧ p₁ = p := by
    intro a κ p₁ h₁
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans h₁))
    obtain ⟨k, e₁, e₂⟩ := beforeReturn_node e
    exact ⟨k, e₁, e₂, rfl⟩
  have upper := hs.unfold
  have fresh := hd.mono_right sub
  cases step with
  | ret ht' =>
    have e := (Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1
    by_cases hret : ∃ x, c = Tree.ret x
    · obtain ⟨x, rfl⟩ := hret
      rw [beforeReturn, Tree.ret_bind] at e
      exact (Tree.bot_ne_ret _ e).elim
    · exact (Tree.bind_ne_ret_of_ne (fun x ex => hret ⟨x, ex⟩) _ e).elim
  | stop ht' _ _ _ | stopRest ht' _ _ _ _ =>
    obtain ⟨k, e, _, _⟩ := inv ht'
    exact (upper.stop k e).elim
  | join ht' _ =>
    obtain ⟨k, e, _, _⟩ := inv ht'
    obtain ⟨_, _, _, below, _⟩ := upper.join _ k e
    exact (not_lt_of_ge bot_le (below trivial).1).elim
  | acquire ht' _ =>
    obtain ⟨k, e, _, _⟩ := inv ht'
    obtain ⟨_, _, _, _, below, _⟩ := upper.acquire _ k e
    exact (not_lt_of_ge bot_le (below trivial).1).elim
  | @base a v κ p₁ e z₀ B b w' h' ht' _ hpe hact hj' =>
    obtain ⟨k, ec, rfl, rfl⟩ := inv ht'
    have same : pf.1 = p₁.1 := join_func jp.1 (hf.symm ▸ join_emp _)
    obtain ⟨r, jr, rest⟩ := (upper.base a v k ec _ _ (same.symm ▸ hpe.1)).2.2 _ _ _ hact fresh
    obtain rfl := join_cancel hj' jr
    refine ⟨k b, (h', p₁.2), (h', pf.2), _, O, FMap.val_insert_self .., ⟨?_, jp.2⟩, ?_, rest⟩
    · rw [hf]
      exact join_emp _
    · rw [Finset.union_assoc]
      exact Finset.union_subset_union_left sub
  | @fork P Qf κ p₁ pc pp pp' z₀ a T' ht' hP hpc split _ _ act _ _ =>
    obtain ⟨k, ec, rfl, rfl⟩ := inv ht'
    obtain ⟨u, ju⟩ := next (FMap.val_insert_self ..)
    obtain ⟨v, jv, split'⟩ := join_assoc split jp
    obtain ⟨_, pc', pp₀, hpc', j, _, rest⟩ := upper.fork P Qf k ec
    obtain rfl := hP _ _ _ hpc hpc' (Sub.of_join_left split') (Sub.of_join_left j)
    obtain rfl := join_cancel (join_comm split') (join_comm j)
    obtain ⟨_, handle, _⟩ := (act.frame jv ju).fork_inv
    have ha := Finset.disjoint_singleton_left.mp fresh
    refine ⟨k (.inl a), pp', u, _, O, FMap.val_insert_self .., ju, ?_, (rest a ha).2 u handle⟩
    rw [Finset.union_comm, ← Finset.insert_eq]
    exact Finset.insert_subset_insert a sub
  | @detach a κ p₁ p' T' ht' act =>
    obtain ⟨k, ec, rfl, rfl⟩ := inv ht'
    obtain ⟨u, ju⟩ := next (FMap.val_insert_self ..)
    obtain ⟨q, _, hj, _, _, _, _⟩ := (act.frame jp ju).detach_inv
    obtain ⟨q', u', hj', _, rest⟩ := upper.detach a k ec
    obtain rfl : q = q' := Excl.mk.inj (Option.some.inj
      ((hdl_sub (Sub.of_join_right hj)).symm.trans (hdl_sub (Sub.of_join_right hj'))))
    obtain rfl := join_cancel hj hj'
    exact ⟨k .unit, _, _, _, O, FMap.val_insert_self .., ju, sub.trans Finset.subset_union_left, rest⟩
  | @newlock R κ p₁ r p' a T' ht' act =>
    obtain ⟨k, ec, rfl, rfl⟩ := inv ht'
    obtain ⟨u, ju⟩ := next (FMap.val_insert_self ..)
    obtain ⟨v, prec, _, mem, split, j, _⟩ := (act.frame jp ju).newlock_inv
    obtain ⟨_, r', v', mem', split', _, rest⟩ := upper.newlock R k ec
    obtain rfl := prec _ _ _ mem mem' (Sub.of_join_left split) (Sub.of_join_left split')
    obtain rfl := join_cancel (join_comm split) (join_comm split')
    have ha := Finset.disjoint_singleton_left.mp fresh
    refine ⟨k a, _, _, _, O, FMap.val_insert_self .., ju, ?_, rest a ha u j⟩
    rw [Finset.union_comm, ← Finset.insert_eq]
    exact Finset.insert_subset_insert a sub
  | @destroy a κ p₁ r p' T' ht' act =>
    obtain ⟨k, ec, rfl, rfl⟩ := inv ht'
    obtain ⟨u, ju⟩ := next (FMap.val_insert_self ..)
    obtain ⟨R, v, j, hl, j', _⟩ := (act.frame jp ju).destroy_inv
    obtain ⟨R', v', hj, rest⟩ := upper.destroy a k ec
    obtain rfl : R = R' := congrArg LCell.fml (Option.some.inj
      ((cell_full_sub (Sub.of_join_right j)).symm.trans (cell_full_sub (Sub.of_join_right hj))))
    obtain rfl := join_cancel j hj
    exact ⟨k .unit, _, _, _, O, FMap.val_insert_self .., ju, Finset.union_subset_union_left sub,
      rest r (fit.good.free a R r hl) u j'⟩
  | @release ℓ κ p₁ r p' T' ht' act =>
    -- Align the two releases as in Krishnaswami's Step.safeDTF.
    obtain ⟨k, ec, rfl, rfl⟩ := inv ht'
    obtain ⟨u, ju⟩ := next (FMap.val_insert_self ..)
    obtain ⟨cl, _, _, hh, j, hl, hr, split, j', _⟩ := (act.frame jp ju).release_inv
    obtain ⟨cl', _, r', _, hh', _, j₀, hr', split', _, rest⟩ := upper.release ℓ k ec
    obtain ⟨_, atKey, _⟩ := cell_sub (Sub.of_join_right j)
    have same : cl.fml = cl'.fml :=
      (cell_sub_fml (Sub.of_join_right j) atKey).1.symm.trans
        (cell_sub_fml (Sub.of_join_right j₀) atKey).1
    obtain rfl : r = r' := fit.good.precise ℓ _ hl _ _ _ hr (same ▸ hr')
      ((Sub.of_join_left split).trans (Sub.of_join_left j))
      ((Sub.of_join_left split').trans (Sub.of_join_left j₀))
    obtain ⟨x, hx, hrx⟩ := join_assoc split j
    obtain ⟨y, hy, hry⟩ := join_assoc split' j₀
    obtain rfl : x = y := join_cancel (join_comm hrx) (join_comm hry)
    obtain ⟨cx, hcx, _⟩ := cell_sub (Sub.of_join_right hx)
    have held : cx.held = true := (cell_sub_fml (Sub.of_join_right hx) hcx).2 hh
    obtain rfl := join_func j' (cell_flip_part hx hcx (hh.trans held.symm) false)
    exact ⟨k .unit, _, _, _, _, FMap.val_insert_self .., ju, sub.trans Finset.subset_union_left,
      rest _ (cell_flip_part hy hcx (hh'.trans held.symm) false)⟩

private theorem Shadow.mono {D' : Finset A} (h : Shadow M sem lvl Q f t D σ) (sub : D ⊆ D') :
    Shadow M sem lvl Q f t D' σ := by
  obtain ⟨c, p, pf, D₀, O, ht, jp, sub₀, hs⟩ := h
  exact ⟨c, p, pf, D₀, O, ht, jp, sub₀.trans sub, hs⟩

private theorem Shadow.reach {E : Env A W F X} {u v : Finset A × Cfg A S W F X × E.Q}
    (h : Shadow M sem lvl Q f t u.1 u.2.1) (ht : t ∈ u.1)
    (hf : f.1 = emp) (compat : ∀ q r, (∃ w, Join r (E.part q) w) → ∃ w, Join r f w)
    (run : (sys M sem E).Reach u v) :
    t ∈ v.1 ∧ Shadow M sem lvl Q f t v.1 v.2.1 := by
  induction run with
  | refl => exact ⟨ht, h⟩
  | tail _ tr ih =>
    obtain ⟨inside, old⟩ := ih
    rcases tr with step | ⟨acc, move⟩
    · cases step with
      | mk fit st hd =>
        exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ inside),
          (old.step inside hf (compat _) fit st (hd.mono_right Finset.subset_union_left)).mono
            Finset.subset_union_left⟩
    · cases move with
      | mk _ _ mv _ _ =>
        refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ inside), ?_⟩
        cases mv <;> exact old.mono (Finset.subset_union_left.trans Finset.subset_union_left)

variable {K : Finset A} {E : Env A W F X} [MulAction (FinPerm A) E.Q]
  {T : Tbl A W F} {q q' : E.Q}

/-- A ceiling-zero total proof on a larger part excludes a deadlock
before the principal return on a smaller part. Appending bottom tests
this even in the presence of children. The frame adds no base state
and must compose wherever the observer's part does. -/
theorem progress (h0 : ∀ a w, M.step a w ≠ some ∅)
    (total : M.SafeDTotRev True sem lvl Q (fun _ _ => ∅) D c pf 0 O)
    (jp : Join p f pf) (hf : f.1 = emp)
    (compat : ∀ s r, (∃ w, Join r (E.part s) w) → ∃ w, Join r f w)
    (valid : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (beforeReturn c) p)
    (sub : D ⊆ K) (st : Start E K T t p none q)
    (fit : Fits sem (Cfg.one T t (beforeReturn c) p none) (E.part q)) :
    ¬ StuckAt M sem E K (Cfg.one T t (beforeReturn c) p none) q q' := by
  rintro ⟨K', σ, run, _, dead⟩
  have first : Shadow M sem lvl Q f t K (Cfg.one T t (beforeReturn c) p none) :=
    ⟨c, p, pf, D, O, FMap.val_single_self .., jp, sub, total⟩
  obtain ⟨_, d, r, _, _, _, ht, _, _, hs⟩ := first.reach st.id hf compat run
  have ok := valid.runs E K q t T none sub st (stopOk_empty none) fit K' σ q' run
  obtain ⟨_, hf'⟩ := fits_reach run fit
  cases waits_of_dead dead hf' ok.nofault ht with
  | act _ ne impossible =>
    obtain ⟨_, _, _, step, fresh⟩ := not_waits_act h0 ne K'
    exact impossible _ _ _ step fresh
  | join e _ =>
    obtain ⟨k, ek, _⟩ := beforeReturn_node e
    obtain ⟨_, _, _, below, _⟩ := hs.unfold.join _ k ek
    exact not_lt_of_ge bot_le (below trivial).1
  | acquire e _ =>
    obtain ⟨k, ek, _⟩ := beforeReturn_node e
    obtain ⟨_, _, _, _, below, _⟩ := hs.unfold.acquire _ k ek
    exact not_lt_of_ge bot_le (below trivial).1

/-- Sequencing with bottom is monotone for the five-observation run order. -/
theorem beforeReturn_mono (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (he : M.Equivariant) (hi : M.NoInvent)
    (hs : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
    {b : Tree (thrSigF A F S).R X} (h : LeRet M sem D c b p) :
    LeRet M sem D (beforeReturn c) (beforeReturn b) p := by
  have hd : FunSupports (↑D : Set A) (fun _ : X => (⊥ : Tree (thrSigF A F S).R X)) :=
    fun π _ _ => Tree.smul_bot π
  have valid (x : Tree (thrSigF A F S).R X)
      (hx : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D x p) :
      ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (beforeReturn x) p :=
    hx.bind hw hm he hi hs hd subset_rfl (fun D' _ r _ _ _ => ValidRuns.bot _ _ D' r)
  exact LeRet.bind_left hw hm he hi hs hd subset_rfl h (valid c h.valid) (valid b h.valid')

end SSA.Pool.CoherentUnion.Proofs

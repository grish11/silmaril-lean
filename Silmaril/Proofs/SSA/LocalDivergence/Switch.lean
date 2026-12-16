module

public import Silmaril.SSA.LocalDivergence.Stationary.Defs

/-! Synchronization at a live boundary. Adapted from Neel Krishnaswami's
`lean/SSA/Thread/PoolSync.lean`. Only the scheduled thread needs the
guard. At a return the other threads cannot return on the right. -/

public section
namespace SSA.LocalDivergence.Proofs
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D B N : Finset A} {σ σ' : Cfg A S W F X} {g g' : Part A W F} {t : A}
variable {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q q' : E.Q} {p : Part A W F}
  {Y Z : Type u} [Nominal A Y] [Nominal A Z]
  {J : Finset A → Set (Y × Part A W F)} {J' : Finset A → Set (Z × Part A W F)}
  {sd : Finset A} {c : Y → Tree (thrSigF A F S).R (X ⊕ Y)}
  {c' : Z → Tree (thrSigF A F S).R (X ⊕ Z)} {τ : Y → Z} {a : Y}

variable {l r : Y → Tree (thrSigF A F S).R X} {ρ : Cfg A S W F (X ⊕ Y)}

/-- Only the scheduled thread has to avoid a right return. -/
theorem sync_actor (hj : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (h : Sync M sem l r t J D ρ σ σ' g) {s : A} {v : Cfg A S W F X}
    (hs : ∀ z p, ρ.pool.val s ≠ some (Tree.ret (Sum.inr z), p))
    (ht : Step M sem σ g s B N v) (hd : Disjoint B D) :
    ∃ ρ' v', Step M sem σ' g s B N v' ∧ Sync M sem l r t J (D ∪ N) ρ' v v' g := by
  obtain ⟨ρ', ht₀, h₀⟩ := ht.rel h.left.flip (fun u w p hu hw hub => by
    obtain ⟨u', hu', hb⟩ := h.left.thr hw
    obtain rfl : u = u' := (Prod.mk.inj (Option.some.inj (hu.symm.trans hu'))).1
    rw [show u = Tree.bind w (Sum.elim Tree.ret l) from hb] at hub ⊢
    exact (head_bnd l (fun e => hub (by rw [e, Tree.bot_bind])) fun z e => hs z p (e ▸ hw)).flip)
  obtain ⟨v', ht', h'⟩ := ht₀.rel h.right (fun w u p hw hu hwb => by
    obtain ⟨u', hu', hb⟩ := h.right.thr hw
    obtain rfl : u = u' := (Prod.mk.inj (Option.some.inj (hu.symm.trans hu'))).1
    rw [show u = Tree.bind w (Sum.elim Tree.ret r) from hb]
    exact head_bnd r hwb fun z e => hs z p (e ▸ hw))
  exact ⟨ρ', v', ht', h.shadow.step (syncPost_mono hj) ht₀ hd, h₀.flip, h', h.good.step ht hd⟩

theorem returns (h : Sync M sem l r t J D ρ σ σ' g)
    (ht : ρ.pool.val t = some (Tree.ret (Sum.inr a), p)) :
    (a, p) ∈ J D ∧ Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y) ∧
    σ.pool.val t = some (l a, p) ∧ σ'.pool.val t = some (r a, p) := by
  refine ⟨(h.no_inr ht).2, Machine.supports_ret_inr.mp (h.shadow.safe _ _ _ ht).supports, ?_, ?_⟩
  · obtain ⟨_, hu, hb⟩ := h.left.thr ht
    rwa [show _ = Tree.bind _ _ from hb, Tree.ret_bind] at hu
  obtain ⟨_, hu, hb⟩ := h.right.thr ht
  rwa [show _ = Tree.bind _ _ from hb, Tree.ret_bind] at hu

omit [DecidableEq A] [Infinite A] [Nominal A F] [Nominal A X] [Nominal A Y]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
private theorem lift_binds (v : Tree (thrSigF A F S).R X) (k : Y → Tree (thrSigF A F S).R X) :
    Bnd k (Tree.bind v fun x => Tree.ret (Sum.inl x)) v := by
  unfold Bnd
  rw [Tree.bind_assoc]
  simp only [Tree.ret_bind, Sum.elim_inl, Tree.bind_ret]

theorem switched (hw : NomSepAlg.W1 A W) (h : Sync M sem l r t J D ρ σ σ' (E.part q))
    (hk : Known E D σ q) (ht : ρ.pool.val t = some (Tree.ret (Sum.inr a), p))
    (hs : SafeRet M sem D (r a) p) :
    PoolLe M sem E D (σ.setThr t (r a) p) σ' q := by
  obtain ⟨_, _, h₁, h₂⟩ := returns h ht
  have hG := h.good.setThr h₁ hs subset_rfl (stopOk_empty _)
  have hl := h.left.setThr t (lift_binds (r a) l) p
  have hr := h.right.setThr t (lift_binds (r a) r) p
  rw [Cfg.setThr_self h₂] at hr
  refine Sync.poolLe_none hw (t := t) ⟨⟨hl.fits_iff.mp hG.fits, fun s w u hu => ?_⟩, hl, hr, hG⟩
    (hk.setThr h₁ hs.supports) (Cfg.supports_thr hk.pool h₁).1
  by_cases he : s = t
  · subst s
    change (ρ.pool.insert t _).val t = _ at hu
    rw [FMap.val_insert_self] at hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hu)
    exact (safeD_inl hs t t).conseq (fun _ => subset_rfl) (fun _ => Set.empty_subset _)
  change (ρ.pool.insert t _).val s = _ at hu
  rw [FMap.val_insert_of_ne _ he] at hu
  exact (h.shadow.safe s w u hu).conseq
    (fun _ _ hh z hz => (he (hh z hz).1).elim) (fun _ => subset_rfl)

end SSA.LocalDivergence.Proofs

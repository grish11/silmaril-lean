module

public import Silmaril.SSA.RAVLock.Defs
import Silmaril.Proofs.SSA.RAVLock.Owner
import Silmaril.Proofs.SSA.RAVLock.Transfer

/-!
Strengthening of Neel Krishnaswami's proof in `lean/SSA/RA/Forward.lean`
(`ssa-v2`, through `b387723`). The scheduler cases follow his proof of
`RInv.forward`. Silmaril additionally propagates a publication carrier.
We only retire a child when a join requires it.
-/

public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace RAV.Lock.Proofs

open Pool

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

theorem leaveChild {c : St 𝔸 S X × Views 𝔸} {m : Mem} (hI : Tracked R sem t₀ g D c m σ) {t : 𝔸}
    {tc : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (tc, p))
    (hne : t ≠ t₀) (ha : t ∈ σ.th.dom) (he : Ended (Tree.forget tc)) :
    ∃ D' σ', Tracked R sem t₀ g D' c m σ' ∧ σ'.pool = σ.pool.erase t := by
  obtain ⟨⟨hR, hC⟩, hb⟩ := hI
  obtain ⟨τ, hF⟩ := hR.whole
  have hc := hR.corr
  have hs := hR.safe t tc p ht
  have hao : t ∉ σ.out.dom := Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some ht)
  have h0 : Disjoint (∅ : Finset 𝔸) D := Finset.disjoint_empty_left _
  rcases he with ⟨x, hx⟩ | ⟨κ', hκ⟩
  · obtain rfl := Tree.forget_eq_ret hx
    have ht0 : t = t₀ := hs.unfold.ret x rfl
    exact (hne ht0).elim
  · obtain ⟨v, κ, rfl, -, -⟩ := Tree.forget_eq_node hκ
    obtain ⟨Q, htok, hp⟩ : ∃ Q, σ.tok.val t = some Q ∧ p ∈ sem Q := hs.unfold.stop κ rfl
    cases hth : σ.th.val t with
    | none => exact (FMap.not_mem_dom_iff.mpr hth ha).elim
    | some e =>
      obtain ⟨Q', e⟩ := e
      obtain rfl : e = .running := (hc.run t Q' e hth).2 (FMap.mem_dom_of_eq_some ht)
      obtain rfl : Q' = Q := by
        have h1 := hF.agree.runs t Q' hth
        rw [Cfg.tok_whole hF.prod htok] at h1
        exact (congrArg Excl.val (Option.some.inj h1)).symm
      have hst := can_stop (M := M) (g := g) ht htok hth hp
      refine ⟨_, _, ⟨⟨hR.of_step hst h0 (hst.whole hF (not_base_node ht))
        fun _ => ((hc.mono3 _ _).stop ht hao hth p).of_eq rfl rfl rfl,
        hC.leave rfl rfl fun a Qa pa h => ?_⟩, stop hb ht hth⟩, rfl⟩
      rcases FMap.insert_cases (m := σ.th) h with ⟨rfl, e⟩ | ⟨-, h'⟩
      · obtain ⟨-, e'⟩ := Prod.mk.inj e
        obtain rfl : pa = p := ThrE.stopped.inj e'
        exact Or.inr ⟨_, ht⟩
      · exact Or.inl h'

theorem forward {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (hI : Tracked R sem t₀ g D c m σ) (hs : RPoolStep R.MR c m B c' m') (hd : Disjoint B D) :
    ∃ D' σ', Tracked R sem t₀ g D' c' m' σ' := by
  obtain ⟨⟨hR, hC⟩, hb⟩ := hI
  obtain ⟨τ, hF⟩ := hR.whole
  have hc := hR.corr
  cases hs with
  | @base σs 𝒱 i k v κ _ _ _ b V' htr hact hB hB' =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : v = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hui := untid_tid hc hi
    obtain ⟨hne, e, he, hpe, hstep⟩ := can_base_parts hF hp (hR.safe _ _ _ hp)
    obtain ⟨hactE, hg⟩ := R.act_erase k v _ m B b V' m' hact
    obtain ⟨h', hj', hst, hF'⟩ := hstep B b _ hactE hd
    refine ⟨_, _, ⟨hR.of_step hst hd ⟨τ, hF'⟩ fun hsup =>
      (hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _)), ?_⟩, ?_⟩
    · have h1 := hC.base (c' := κ' b) hp he hpe.1 hne (by rw [hui]; exact hact) hj'
      rwa [hui] at h1
    · have got := base (c' := κ' b) (p' := (h', p.2)) (V := V')
        hb hp rfl (by rwa [hui])
      rwa [hui] at got
  | @fork σs 𝒱 i κ _ a htr ha ha𝒱 ham =>
    obtain ⟨v₁, κ', p, hp, -, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain ⟨P, Qf⟩ := v₁
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hui := untid_tid hc hi
    have haD : a ∉ D := Finset.disjoint_singleton_left.1 hd
    have hap : a ∉ σ.pool.dom := fun h => haD (hc.pool_sub h)
    have hao : a ∉ σ.out.dom := fun h => haD (hc.out_sub h)
    have hath : σ.th.val a = none := FMap.not_mem_dom_iff.1 fun h => haD (hc.th_sub h)
    have hta : tid t₀ i ≠ a := fun e => hap (e ▸ FMap.mem_dom_of_eq_some hp)
    have ha₀ : a ≠ t₀ := fun e => haD (by rw [e]; exact hc.main)
    obtain ⟨pc, pp, pp', hsplit, hpp', hst⟩ := can_fork_parts (a := a) hF hp (hR.safe _ _ _ hp)
      hap hao hath (fun h => haD (hR.runs τ hF h))
    refine ⟨_, _, ⟨hR.of_step hst hd (hst.whole hF (not_base_node hp)) fun hsup =>
      ((hc.mono3 _ _).fork hi hp (by simp) (fun h => haD (hc.thrD h)) ha₀ hap _ _ _ _ _
        (hsup _ _ _ (FMap.val_insert_self _ _ _))
        (hsup a _ _ ((FMap.val_insert_of_ne _ (Ne.symm hta) _).trans
          (FMap.val_insert_self _ _ _)))).of_eq rfl rfl rfl, ?_⟩, ?_⟩
    · have h1 := hC.fork (c' := κ' (Sum.inl a)) (ca := κ' (Sum.inr PUnit.unit)) hp hsplit hpp' hta
      rwa [hui, untid_of_ne ha₀] at h1
    · have got := fork (c' := κ' (Sum.inl a)) (ca := κ' (Sum.inr PUnit.unit))
        hb hp (FMap.not_mem_dom_iff.mp hap) hath hta hsplit hpp'
      rwa [hui, untid_of_ne ha₀] at got
  | @join σs 𝒱 i a κ _ htr hjr =>
    obtain ⟨hm, tr, hta, hend⟩ := St.joinReady_iff.1 hjr
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hui := untid_tid hc hi
    have ha₀ : a ≠ t₀ := fun e =>
      hc.fresh (e ▸ St.inl_mem_threads.1 (St.mem_threads.2 ⟨_, hta⟩))
    -- the child leaves the pool, if it has not
    obtain ⟨D₁, σ₁, hI₁, hap⟩ : ∃ D₁ σ₁, Tracked R sem t₀ g D₁ (σs, 𝒱) m σ₁ ∧ a ∉ σ₁.pool.dom := by
      by_cases hap : a ∈ σ.pool.dom
      · obtain ⟨⟨ca, pa⟩, hca⟩ := FMap.mem_dom_iff.1 hap
        obtain ⟨j, hj, hja, htj⟩ := hc.of_pool hca
        obtain rfl : j = Sum.inl a := hc.tid_inj hj (St.mem_threads.2 ⟨_, hta⟩) hja
        rw [hta] at htj
        obtain rfl := Option.some.inj htj
        obtain ⟨D₁, σ₁, hI₁, hp₁⟩ := leaveChild ⟨⟨hR, hC⟩, hb⟩ hca ha₀ ((hc.th a).1 hm) hend
        exact ⟨D₁, σ₁, hI₁, by rw [hp₁, FMap.dom_erase]; exact Finset.notMem_erase _ _⟩
      · exact ⟨D, σ, ⟨⟨hR, hC⟩, hb⟩, hap⟩
    obtain ⟨⟨hR₁, hC₁⟩, hb₁⟩ := hI₁
    have hc₁ := hR₁.corr
    obtain ⟨τ₁, hF₁⟩ := hR₁.whole
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc₁.node htr (fun h => nomatch h)
    obtain rfl : a = v₁ := hv.symm
    obtain ⟨⟨Qa, e⟩, hth⟩ := FMap.mem_dom_iff.1 ((hc₁.th a).1 hm)
    cases e with
    | running => exact (hap ((hc₁.run a Qa _ hth).1 rfl)).elim
    | stopped pq =>
      obtain ⟨p₀, p', hj, hp', hst⟩ := can_join_parts hF₁ hp (hR₁.safe _ _ _ hp) hth
      obtain ⟨τ', hF'⟩ := hst.whole hF₁ (not_base_node hp)
      refine ⟨_, _, ⟨hR₁.of_step hst (Finset.disjoint_empty_left _) ⟨τ', hF'⟩ fun hsup =>
        ((hc₁.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).dropThr hth,
        ?_⟩, ?_⟩
      · have h1 := hC₁.join (c' := κ' PUnit.unit) hp hj hth hp' hap ha₀
          (hF'.sub_thr (FMap.val_insert_self _ _ _))
        rwa [hui] at h1
      · have got := joinChild (c' := κ' PUnit.unit)
          hb₁ hp hth (FMap.not_mem_dom_iff.mp hap) ha₀ hj hp'
        rwa [hui] at got
  | @detach σs 𝒱 i a κ _ htr hj =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : a = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hath : a ∈ σ.th.dom := (hc.th a).1 (St.joinable_iff.1 hj)
    obtain ⟨⟨Qa, e⟩, hth⟩ := FMap.mem_dom_iff.1 hath
    obtain ⟨p', hj', hst⟩ := can_detach_parts hF hp (hR.safe _ _ _ hp) hth
    have he : ∀ Q r, σ.th.val a = some (Q, .stopped r) → r = emp := by
      intro Q r hr
      obtain ⟨Qf, p₀, hj, hQ, -⟩ := (hR.safe _ _ _ hp).unfold.detach a κ' rfl
      obtain ⟨_, _, hpe⟩ := hF.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hp))
      rw [Cfg.part_thr_of hp] at hpe
      have hh := hdl_sub ((Sub.of_join_right hj).trans (Sub.of_join_left hpe))
      rw [hF.agree.hdls, hr] at hh
      have eq : Q = Qf := Excl.mk.inj (Option.some.inj hh)
      subst Q
      exact hQ r (hF.good.stopped a Qf r hr)
    exact ⟨_, _, ⟨hR.of_step hst hd (hst.whole hF (not_base_node hp)) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).detach hath,
      hC.detach hp (Sub.of_join_left hj').fst⟩, detach hb hp he hj'⟩
  | @newlock σs 𝒱 i κ _ ℓ htr hl hl𝒱 hlm =>
    obtain ⟨Rf, κ', p, hp, -, rfl⟩ := hc.node htr (fun h => nomatch h)
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hui := untid_tid hc hi
    have hlD : ℓ ∉ D := Finset.disjoint_singleton_left.1 hd
    obtain ⟨r, p₀, p', hj, hp', hst⟩ :=
      can_newlock_parts (ℓ := ℓ) hF hp (hR.safe _ _ _ hp) (hc.lk_none hlD)
    refine ⟨_, _, ⟨hR.of_step hst hd (hst.whole hF (not_base_node hp)) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        (by simp) Rf (.free r), ?_⟩, ?_⟩
    · have e1 : p'.1 = p₀.1 := join_func hp'.1 (join_emp p₀.1)
      have h1 := hC.setLock (c' := κ' ℓ) (ℓ := ℓ) (r := r) (Rf := Rf) hp (Sub.of_join_left hj).fst
        (p' := p') (by rw [e1]; exact (Sub.of_join_right hj).fst)
      rwa [hui] at h1
    · have got := publish (c' := κ' ℓ) (R := Rf) (q := r)
        hb hp (by simp [hc.lk_none hlD]) (fun _ _ hh => (hasJoin hj).mp hh) hp'
      rwa [hui] at got
  | @acquire σs 𝒱 i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hui := untid_tid hc hi
    obtain ⟨Rf, r, hlk⟩ := hc.lk_free hl
    obtain ⟨cl, p₀, p₁, p', hj, hp₁, hp', hst⟩ :=
      can_acquire_parts hF hp (hR.safe _ _ _ hp) hlk
    obtain ⟨τ', hF'⟩ := hst.whole hF (not_base_node hp)
    refine ⟨_, _, ⟨hR.of_step hst hd ⟨τ', hF'⟩ fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.mono3 _ _).lkD (FMap.mem_dom_of_eq_some hl)) Rf .held, ?_⟩, ?_⟩
    · have e1 : p₁.1 = p₀.1 := join_func hp₁.1 (join_emp p₀.1)
      have h1 := hC.acquire (c' := κ' PUnit.unit) hp hlk (Sub.of_join_left hj).fst
        (p' := p') (by rw [← e1]; exact hp'.1) (hF'.sub_thr (FMap.val_insert_self _ _ _))
      rwa [hui] at h1
    · have got := takeLock (c' := κ' PUnit.unit) (T := σ.toTbl.lkIns ℓ (Rf, .held))
        hb hp hlk rfl (fun _ hn => FMap.val_insert_of_ne _ hn _)
        (by simp [Tbl.lkIns]) (fun _ hn hh => (hasJoin hp₁).mpr (.inl (removeCell hj hn hh))) hp'
      rwa [hui] at got
  | @release σs 𝒱 i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hui := untid_tid hc hi
    obtain ⟨Rf, hlk⟩ := hc.lk_held hl
    obtain ⟨cl, r, p₀, p₁, p', hj, hj₀, hp', hst⟩ :=
      can_release_parts hF hp (hR.safe _ _ _ hp) hlk
    refine ⟨_, _, ⟨hR.of_step hst hd (hst.whole hF (not_base_node hp)) fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock
        ((hc.mono3 _ _).lkD (FMap.mem_dom_of_eq_some hl)) Rf (.free r), ?_⟩, ?_⟩
    · have e1 : p'.1 = p₁.1 := join_func hp'.1 (join_emp p₁.1)
      have h1 := hC.setLock (c' := κ' PUnit.unit) (ℓ := ℓ) (r := r) (Rf := Rf) hp
        ((Sub.of_join_left hj₀).trans (Sub.of_join_left hj)).fst (p' := p')
        (by rw [e1]; exact ((Sub.of_join_right hj₀).trans (Sub.of_join_left hj)).fst)
      rwa [hui] at h1
    · have got := publish (c' := κ' PUnit.unit) (R := Rf) (q := r)
        hb hp (by simp [hlk]) (fun _ hn hh => (hasJoin hj₀).mp (removeCell hj hn hh)) hp'
      rwa [hui] at got
  | @destroy σs 𝒱 i ℓ κ _ htr hl =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hc.node htr (fun h => nomatch h)
    obtain rfl : ℓ = v₁ := hv.symm
    have hi := St.mem_threads.2 ⟨_, htr⟩
    have hui := untid_tid hc hi
    obtain ⟨Rf, r, hlk⟩ := hc.lk_free hl
    obtain ⟨p₀, p', hj, hp', hst⟩ := can_destroy_parts hF hp (hR.safe _ _ _ hp) hlk
    obtain ⟨τ', hF'⟩ := hst.whole hF (not_base_node hp)
    refine ⟨_, _, ⟨hR.of_step hst hd ⟨τ', hF'⟩ fun hsup =>
      ((hc.mono3 _ _).setThr hi hp _ _ (hsup _ _ _ (FMap.val_insert_self _ _ _))).dropLock ℓ,
      ?_⟩, ?_⟩
    · have h1 := hC.destroy (c' := κ' PUnit.unit) hp hlk (Sub.of_join_left hj).fst
        (p' := p') hp'.1 (hF'.sub_thr (FMap.val_insert_self _ _ _))
      rwa [hui] at h1
    · have got := takeLock (c' := κ' PUnit.unit) (T := σ.toTbl.lkDel ℓ)
        hb hp hlk rfl (fun _ hn => FMap.val_erase_of_ne _ hn)
        (by simp [Tbl.lkDel]) (fun _ hn hh => removeCell hj hn hh) hp'
      rwa [hui] at got

/-- Choose each private name fresh also for the part annotations. One
permutation at the endpoint suffices for a whole named execution. -/
theorem reach {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem}
    (h : RPoolReaches R.MR c m c' m') (π : FinPerm 𝔸)
    (hI : Tracked R sem t₀ g D (π • c) (π • m) σ) :
    ∃ ρ : FinPerm 𝔸, ∃ D' σ', Tracked R sem t₀ g D' (ρ • c') (ρ • m') σ' := by
  induction h generalizing D σ π with
  | refl => exact ⟨π, D, σ, hI⟩
  | @step src mid dst x y z B hs _ ih =>
    have hr := hs.smul R.equivariant π
    let C := π • src
    let m₀ := π • x
    let B₀ := B.map π.toEmbedding
    let F := D ∪ supp C.1 ∪ supp C.2 ∪ supp m₀
    obtain ⟨τ, hfix, hd⟩ := exists_fresh_swap B₀ F
    have fixes (b : 𝔸) (hn : b ∉ B₀) (hf : b ∈ F) : τ b = b :=
      hfix b hn (fun hh => Finset.disjoint_left.1 hd hh hf)
    have e₁ : τ • C.1 = C.1 := smul_eq_of_fixes_supp fun b hb =>
      fixes b (fun hm => Finset.disjoint_left.1 hr.disjoint_st hm hb) (by simp [F, hb])
    have e₂ : τ • C.2 = C.2 := smul_eq_of_fixes_supp fun b hb =>
      fixes b (fun hm => Finset.disjoint_left.1 hr.disjoint_views hm hb) (by simp [F, hb])
    have e₃ : τ • m₀ = m₀ := smul_eq_of_fixes_supp fun b hb =>
      fixes b (fun hm => Finset.disjoint_left.1 hr.disjoint_mem hm hb) (by simp [F, hb])
    have step := hr.smul R.equivariant τ
    have e : τ • (π • src) = π • src := Prod.ext e₁ e₂
    change τ • (π • x) = π • x at e₃
    rw [e, e₃, ← mul_smul, ← mul_smul] at step
    obtain ⟨_, _, h'⟩ := forward hI step (hd.mono_right (by intro a ha; simp [F, ha]))
    exact ih (τ * π) h'

end RAV.Lock.Proofs

end SSA

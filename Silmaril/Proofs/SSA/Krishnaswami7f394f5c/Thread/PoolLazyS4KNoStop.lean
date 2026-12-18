module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveHyp.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KNoStop
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (RoundAt.init)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_estep_q {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EStep M sem part a b) : b.2.2 = a.2.2 := by
  cases h
  rfl

theorem proof_frel_rest_thr {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) {s : 𝔸} {e : Tree (thrSigF 𝔸 Fml S).R Y × Part 𝔸 W Fml}
    (he : v.2.2.1.pool.val s = some e) : u.2.1.pool.val s = some e := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨ρ₁, -, hJ, -⟩ := h
  cases hJ with
  | mk hsp _ _ _ _ => exact hsp.pool.right he

theorem proof_frel_pool_thr {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) {s : 𝔸} {c₀ : Tree (thrSigF 𝔸 Fml S).R Z}
    {p : Part 𝔸 W Fml} (he : v.2.1.pool.val s = some (c₀, p)) :
    u.2.1.pool.val s = some (Tree.bind c₀ d, p) := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨ρ₁, hP, hJ, -⟩ := h
  obtain ⟨c', hρ, hb⟩ := hP.thr he
  cases hJ with
  | mk hsp _ _ _ _ =>
    rw [show Tree.bind c₀ d = c' from hb.symm]
    exact hsp.pool.left hρ

theorem proof_dagger_stop {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {Fml : Type u}
    [Nominal 𝔸 Fml] {Y : Type u} {A : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A]
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {x : A}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    (h : Tree.dagger c x = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) :
    ∃ (x'' : A) (κ₀ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ →
        Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)),
      Tree.Silent c x x'' ∧ c x'' = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ₀ := by
  have hne : Tree.dagger c x ≠ ⊥ := fun h0 => Tree.bot_ne_node _ _ (h0.symm.trans h)
  obtain ⟨x'', hsil, hnr, he⟩ := Tree.dagger_ne_bot hne
  rw [he, Tree.dagger_fix] at h
  rcases Tree.cases (c x'') with h0 | ⟨z, hz⟩ | ⟨a, κ₀, hn⟩
  · rw [h0, Tree.bot_bind] at h
    exact absurd h (Tree.bot_ne_node _ _)
  · rcases z with y | x₁
    · rw [hz, Tree.ret_bind] at h
      exact absurd h (Tree.ret_ne_node _ _ _)
    · exact absurd hz (hnr x₁)
  · rw [hn, Tree.bind_node] at h
    have ha := Tree.node_act_inj h
    subst ha
    exact ⟨x'', κ₀, hsil, hn⟩

theorem proof_noStop_silent {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
    {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
    {τ : A → A'} (H : UnifHypR M sem J J' sd c c' τ)
    {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q] {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Y} {q : E₀.Q} {t : 𝔸} (hsd : sd ⊆ D) (hK : Known E₀ D σ q)
    (hG : Sound M sem E₀ (D, σ, q)) {x x'' : A} (hsil : Tree.Silent c x x'')
    {κ₀ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    (hc : c x'' = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ₀) :
    ∀ {p : Part 𝔸 W Fml}, σ.pool.val t = some (Tree.dagger c x, p) →
      Supports (↑D : Set 𝔸) x → (x, p) ∈ J D → False := by
  induction hsil with
  | refl x =>
    intro p ht hs hJ
    have hsr : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R A) := fun π hπ => by
      rw [Tree.smul_ret, hs π hπ]
    have hv := H.hc D x p hsd hsr hJ
    obtain ⟨g₁, hR⟩ := RoundAt.init (F := fun _ : E₀.Q => True) H.hW H.hM H.hE H.hI H.hsem
      H.hcs (fun _ _ _ h => h) hsd hK hG ht hv (stopOk_empty _)
    have h1 : (Cfg.one σ.toTbl t (c x) p (σ.tok.val t) : Cfg 𝔸 S W Fml (Y ⊕ A)).pool.val t =
        some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ₀, p) := by
      rw [← hc]
      exact FMap.val_single_self _ _
    exact hR.valid.here.2.stop κ₀ p h1
  | @step x₀ x₁ _ h1 _ ih =>
    intro p ht hs hJ
    have hsr : Supports (↑D : Set 𝔸) (Tree.ret x₀ : Tree (thrSigF 𝔸 Fml S).R A) :=
      fun π hπ => by rw [Tree.smul_ret, hs π hπ]
    have hv := H.hc D x₀ p hsd hsr hJ
    obtain ⟨g₁, hR⟩ := RoundAt.init (F := fun _ : E₀.Q => True) H.hW H.hM H.hE H.hI H.hsem
      H.hcs (fun _ _ _ h => h) hsd hK hG ht hv (stopOk_empty _)
    have h2 : (Cfg.one σ.toTbl t (c x₀) p (σ.tok.val t) : Cfg 𝔸 S W Fml (Y ⊕ A)).pool.val t =
        some (Tree.ret (Sum.inr x₁), p) := by
      rw [← h1]
      exact FMap.val_single_self _ _
    obtain ⟨ht', -, hmid, hsup⟩ := hR.ret hK h2
    exact ih hc ht' hsup hmid

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_s4LoopNoStopOk : S4LoopNoStopOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls θ pre gh x D σr q l _hat hI κ p₀ hq
  obtain ⟨p, hp, v, hv, -, hr⟩ := hI.head
  have hqv : q = v.2.2 := congrArg Prod.snd hr
  have hq1 : q = p.1.2.2.2 := by
    rcases hv with rfl | ⟨-, -, hst⟩
    · exact hqv
    · exact hqv.trans (proof_estep_q hst)
  have hpL : p ∈ Ls := List.mem_of_mem_head? hp
  have hR := hI.rounds.rounds p.1 (List.mem_map_of_mem hpL)
  have hu : u.2.1.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p₀) :=
    proof_frel_rest_thr hR.rel (by rw [← hq1]; exact hq)
  rcases hI.colours.cover t (FMap.mem_dom_of_eq_some hu) with ⟨e, he, ht⟩ | ⟨-, y, p', hy⟩
  · have hRe := hI.rounds.rounds e he
    obtain ⟨⟨c₀, p₁⟩, hc₀⟩ := FMap.mem_dom_iff.1 ht
    have hu' := proof_frel_pool_thr hRe.rel hc₀
    rw [hu] at hu'
    obtain ⟨hb, rfl⟩ := Prod.mk.inj (Option.some.inj hu')
    rcases Tree.cases c₀ with rfl | ⟨z, rfl⟩ | ⟨a, κ₀, rfl⟩
    · rw [Tree.bot_bind] at hb
      exact Tree.bot_ne_node _ _ hb.symm
    · rcases z with y | x'
      · rw [Tree.ret_bind] at hb
        exact Tree.ret_ne_node _ _ _ hb.symm
      · rw [Tree.go_inr] at hb
        obtain ⟨hut, -, hmid, hsup⟩ := hRe.ret hI.rounds.known hc₀
        obtain ⟨x'', κ₀, hsil, hcx⟩ := proof_dagger_stop hb.symm
        exact proof_noStop_silent H.unif (hI.sdG.trans hI.rounds.base) hI.rounds.known
          hI.rounds.sound hsil hcx hut hsup hmid
    · rw [Tree.bind_node] at hb
      have ha := Tree.node_act_inj hb
      subst ha
      exact hRe.valid.here.2.stop κ₀ p₀ hc₀
  · rw [hu] at hy
    exact Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj hy)).1.symm

end

end SSA.V7f394f5c.SC.Pool

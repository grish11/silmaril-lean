module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryK.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCut.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCutK.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KRetLink.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCutK
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V76b54c82.SC.Pool (OLStartAt RdL)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd)

section

variable {L : Type*} [SepAlg L]

theorem proof_ck_grow {a b U a' U' δ : L} (h1 : Join a b U) (h2 : Join a' b U') (hU : Join δ U U') :
    Join δ a a' := by
  obtain ⟨x, hx, hxb⟩ := join_assoc' hU h1
  obtain rfl := join_cancel hxb h2
  exact hx

theorem proof_ck_grow_right {σ ρ ρ' a a' δ : L} (h1 : Join σ ρ a) (h2 : Join σ ρ' a')
    (hd : Join δ a a') : Join δ ρ ρ' := by
  obtain ⟨y, hy, hσy⟩ := join_assoc h1 (join_comm hd)
  obtain rfl := join_cancel (join_comm hσy) (join_comm h2)
  exact join_comm hy

theorem proof_ck_pair {a b a' b' δ : L} (h : Sub a b) (ha : a' = a ∨ (Join δ a a' ∧ Join δ b b'))
    (hb : b' = b ∨ Join δ b b') : Sub a' b' := by
  rcases ha with rfl | ⟨had, hbd⟩
  · rcases hb with rfl | hbd
    · exact h
    · exact Sub.trans h ⟨δ, hbd⟩
  · obtain ⟨r, hr⟩ := h
    obtain ⟨x, hx, hrx⟩ := join_assoc hr (join_comm hbd)
    obtain rfl := join_func (join_comm had) hx
    exact ⟨r, hrx⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_ck_tokIn_step {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') (hk : σ.tok.dom ⊆ σ.pool.dom ∪ σ.out.dom) :
    σ'.tok.dom ⊆ σ'.pool.dom ∪ σ'.out.dom := by
  intro a ha
  cases h with
  | base hs _ _ _ _ =>
    have := hk ha
    simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at this ⊢
    tauto
  | fork hs _ _ _ _ _ _ _ _ =>
    simp only [Cfg.setThr, Cfg.setTok, Cfg.withTbl, FMap.dom_insert, Finset.mem_union,
      Finset.mem_insert] at ha ⊢
    rcases ha with rfl | ha
    · tauto
    · have := hk ha
      simp only [Finset.mem_union] at this
      tauto
  | stop _ _ _ _ =>
    simp only [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, FMap.dom_erase, Finset.mem_union,
      Finset.mem_erase] at ha ⊢
    have := hk ha.2
    simp only [Finset.mem_union] at this
    tauto
  | stopRest _ _ _ _ _ =>
    simp only [Cfg.dropThr, Cfg.dropTok, Cfg.setRest, FMap.dom_erase, Finset.mem_union,
      Finset.mem_erase] at ha ⊢
    have := hk ha.2
    simp only [Finset.mem_union] at this
    tauto
  | ret _ =>
    have := hk ha
    simp only [Cfg.dropThr, Cfg.putOut, FMap.dom_erase, FMap.dom_insert, Finset.mem_union,
      Finset.mem_erase, Finset.mem_insert] at this ⊢
    by_cases hat : a = s
    · exact Or.inr (Or.inl hat)
    · tauto
  | join hs _ =>
    have := hk ha
    simp only [Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_union,
      Finset.mem_insert] at this ⊢
    tauto
  | detach hs _ =>
    have := hk ha
    simp only [Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_union,
      Finset.mem_insert] at this ⊢
    tauto
  | newlock hs _ =>
    have := hk ha
    simp only [Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_union,
      Finset.mem_insert] at this ⊢
    tauto
  | acquire hs _ =>
    have := hk ha
    simp only [Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_union,
      Finset.mem_insert] at this ⊢
    tauto
  | release hs _ =>
    have := hk ha
    simp only [Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_union,
      Finset.mem_insert] at this ⊢
    tauto
  | destroy hs _ =>
    have := hk ha
    simp only [Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_union,
      Finset.mem_insert] at this ⊢
    tauto

theorem proof_ck_tokIn_move {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') (hk : σ.tok.dom ⊆ σ.pool.dom ∪ σ.out.dom) :
    σ'.tok.dom ⊆ σ'.pool.dom ∪ σ'.out.dom := by
  cases h with
  | quiet _ => exact hk
  | node _ _ => exact hk
  | cont _ _ _ =>
    intro a ha
    simp only [Cfg.dropOut, Cfg.dropTok, FMap.dom_erase, Finset.mem_union,
      Finset.mem_erase] at ha ⊢
    have := hk ha.2
    simp only [Finset.mem_union] at this
    tauto

theorem proof_ck_move_rest {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') : σ'.rest = σ.rest := by
  cases h <;> rfl

theorem proof_ck_step_rest {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') : ∃ δ, Join δ σ.rest σ'.rest := by
  cases h with
  | stopRest _ _ _ _ hj => exact ⟨_, hj⟩
  | _ => exact ⟨emp, join_comm (join_emp _)⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}

theorem proof_ck_cut {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r) {p : RdL M sem E G F c τ Jr}
    (hp : p ∈ Ls) :
    ∃ a, Join p.2.r.2.1.rest p.2.r.2.2.1.rest a ∧ Join a (ckB p.2).rest u.2.1.rest := by
  have hO := hFr.i1 p hp
  have hR := (hFr.rounds.rounds p.1 (List.mem_map_of_mem hp)).rel
  obtain ⟨ρ, B, gB, hsp, -, -, hr1, hr2⟩ := hO.real
  obtain ⟨ρ₁, hP, hsp₁, -⟩ := kl_frel hR
  have h1 : Join p.2.r.2.1.rest p.1.2.2.2.1.rest u.2.1.rest := by
    rw [hr1, ← hP.rest]
    exact hsp₁.rest
  have hB : ckB p.2 = B := by
    unfold ckB
    rw [hr2]
    rfl
  have hρ : p.2.r.2.2.1 = ρ := by rw [hr2]
  obtain ⟨a, ha, hab⟩ := join_assoc' h1 hsp.rest
  exact ⟨a, by rw [hρ]; exact ha, by rw [hB]; exact hab⟩

theorem proof_ck_mvR {O O' : OLRd M sem E G F c τ Jr} (h : OLMvR own O O') :
    O'.r.2.1.rest = O.r.2.1.rest ∧ O'.r.2.2.2.2 = O.r.2.2.2.2 := by
  unfold OLMvR at h
  obtain ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, hr, hr', -, -, hmove, -, -, hK, -⟩ := h.mv
  obtain ⟨l₀, -, hbs⟩ := hK
  rw [hr, hr']
  refine ⟨proof_ck_move_rest hmove, ?_⟩
  cases hbs
  rfl

theorem proof_ck_mvE {O O' : OLRd M sem E G F c τ Jr} (h : OLMvE own O O') :
    O'.r.2.1.rest = O.r.2.1.rest ∧ O'.r.2.2.1.rest = O.r.2.2.1.rest := by
  unfold OLMvE at h
  obtain ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, hr, hr', -, -, hmove, -, -, hK, -⟩ := h.mv
  obtain ⟨⟨l₀, -, hbs⟩, -⟩ := hK
  rw [hr, hr']
  refine ⟨proof_ck_move_rest hmove, ?_⟩
  cases hbs <;> rfl

theorem proof_ck_ct {t : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (h : OLCt own t O O') :
    O'.r.2.2.2.2 = O.r.2.2.2.2 := by
  obtain ⟨O₁, hst, -, -, hc⟩ := h
  obtain ⟨B₀, N₀, z₀, -, -, -, -, hq⟩ := hst.real
  unfold OLMvC at hc
  obtain ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, hr, hr', -, hmv, -, -, -, hK, -⟩ := hc.mv
  obtain ⟨z₁, p₁, o₁, rfl⟩ := hK
  rw [← hq, hr, hr']
  rcases hmv with ⟨hrs, -⟩ | ⟨l₀, hl, -⟩
  · cases hrs with
    | thr hl _ => exact (LRel.not_cont hl).elim
    | resume _ _ _ => rfl
  · exact (LRel.not_cont hl).elim

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_ck_restCut_iff {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u} {A' : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
    {Ls : List (RdL M sem E G F c τ Jr)} :
    S4RestCut M sem E G F Jr c τ Ls ↔ Ls.Pairwise ckRC := by
  constructor
  · intro h
    induction Ls with
    | nil => exact List.Pairwise.nil
    | cons p L ih =>
      refine List.pairwise_cons.2 ⟨fun pi hpi => h [] L p rfl pi hpi, ih ?_⟩
      intro L₁ L₂ pj hL
      exact h (p :: L₁) L₂ pj (by rw [hL]; rfl)
  · intro h L₁ L₂ pj hL pi hpi
    rw [hL, List.pairwise_append] at h
    exact (List.pairwise_cons.1 h.2.1).1 pi hpi

theorem proof_ck_estep {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EStep M sem part v v') :
    ∃ (g : Part 𝔸 W Fml) (s : 𝔸) (B N : Finset 𝔸), Step M sem v.2.1 g s B N v'.2.1 :=
  estep_step h

theorem proof_ck_emove {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {mv : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Q → Prop}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EMove sem part mv v v') :
    ∃ (g g' : Part 𝔸 W Fml) (l : MvLbl 𝔸 W Fml X), Move sem v.2.1 g l v'.2.1 g' := by
  cases h with
  | mk _ _ hm _ _ => exact ⟨_, _, _, hm⟩

theorem proof_ck_rc_start {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u} {A' : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
    {t : 𝔸} (pj pi : RdL M sem E G F c τ Jr) (hS : OLStartAt t pi.1.1 pi.2) :
    ckRC pj pi := by
  refine ⟨emp, ?_, ⟨pj.2.r.2.2.1.rest, join_emp _⟩⟩
  rw [hS.real]
  exact join_emp emp

theorem proof_ck_ct_rc {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' : List (RdL M sem E G F c τ Jr)}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r)
    (hFr' : S4Fr M sem E own G F Jr J c τ sd t ot u Ls' r') {p p' : RdL M sem E G F c τ Jr}
    (hp : p ∈ Ls) (hp' : p' ∈ Ls') (hct : OLCt own t p.2 p'.2) (pj : RdL M sem E G F c τ Jr)
    (h : ckRC pj p) : ckRC pj p' := by
  obtain ⟨a, ha, haB⟩ := proof_ck_cut hFr hp
  obtain ⟨a', ha', haB'⟩ := proof_ck_cut hFr' hp'
  have hB : ckB p'.2 = ckB p.2 := by
    unfold ckB
    rw [proof_ck_ct hct]
  rw [hB] at haB'
  obtain rfl := join_cancel haB haB'
  obtain ⟨a₀, ha₀, hsub⟩ := h
  obtain rfl := join_func ha₀ ha
  exact ⟨a₀, ha', hsub⟩

theorem proof_s4CutOk : S4CutOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' ctx
  have hcut := ctx.inv.toS4Cut
  have hFr := ctx.inv.toS4Fr
  have hFr' := ctx.fr'
  have hpw := proof_ck_restCut_iff.1 hcut.restCut
  have hel := ctx.el
  cases kd with
  | ret =>
    obtain ⟨rfl, rfl⟩ := hel
    exact hcut
  | thr s n =>
    obtain ⟨hn, hstep, hlen, -, hall⟩ := hel
    obtain ⟨g, s₀, B, N, hst⟩ := proof_ck_estep hstep
    refine ⟨proof_ck_tokIn_step hst hcut.tokIn, ?_⟩
    obtain ⟨δ, hδ⟩ := proof_ck_step_rest hst
    have hrd : ∀ (k : ℕ) (hk : k < Ls.length) (hk' : k < Ls'.length),
        ∃ a a', Join Ls[k].2.r.2.1.rest Ls[k].2.r.2.2.1.rest a ∧
          Join Ls'[k].2.r.2.1.rest Ls'[k].2.r.2.2.1.rest a' ∧
          (k ≤ n → Join δ a a') ∧ (n < k → a' = a) ∧
          (k < n → Join δ Ls[k].2.r.2.2.1.rest Ls'[k].2.r.2.2.1.rest) ∧
          (n ≤ k → Ls'[k].2.r.2.2.1.rest = Ls[k].2.r.2.2.1.rest) := by
      intro k hk hk'
      obtain ⟨-, hR, hS, hE⟩ := hall k hk hk'
      obtain ⟨a, ha, haB⟩ := proof_ck_cut hFr (List.getElem_mem hk)
      obtain ⟨a', ha', haB'⟩ := proof_ck_cut hFr' (List.getElem_mem hk')
      have hgrow : k ≤ n → Join δ a a' := by
        intro hkn
        have hB : ckB Ls'[k].2 = ckB Ls[k].2 := by
          unfold ckB
          rcases Nat.lt_or_eq_of_le hkn with hkn | rfl
          · rw [(proof_ck_mvR (hR hkn)).2]
          · rw [(hS rfl).real.choose_spec.choose_spec.choose_spec.2.2.2.2]
        rw [hB] at haB'
        exact proof_ck_grow haB haB' hδ
      refine ⟨a, a', ha, ha', hgrow, fun hnk => ?_, fun hkn => ?_, fun hnk => ?_⟩
      · obtain ⟨h1, h2⟩ := proof_ck_mvE (hE hnk)
        rw [h1, h2] at ha'
        exact join_func ha' ha
      · rw [← (proof_ck_mvR (hR hkn)).1] at ha
        exact proof_ck_grow_right ha ha' (hgrow (Nat.le_of_lt hkn))
      · rcases Nat.lt_or_eq_of_le hnk with hnk | rfl
        · exact (proof_ck_mvE (hE hnk)).2
        · rw [(hS rfl).real.choose_spec.choose_spec.choose_spec.2.2.2.2]
    rw [proof_ck_restCut_iff, List.pairwise_iff_getElem]
    rw [List.pairwise_iff_getElem] at hpw
    intro j i hj hi hji
    have hj₀ : j < Ls.length := hlen ▸ hj
    have hi₀ : i < Ls.length := hlen ▸ hi
    obtain ⟨ai, ai', h1, h2, hAg, hAs, -, -⟩ := hrd i hi₀ hi
    obtain ⟨-, -, -, -, -, -, hBg, hBs⟩ := hrd j hj₀ hj
    obtain ⟨a₀, ha₀, hsub⟩ := hpw j i hj₀ hi₀ hji
    obtain rfl := join_func ha₀ h1
    refine ⟨ai', h2, proof_ck_pair (δ := δ) hsub ?_ ?_⟩
    · rcases Nat.lt_or_ge n i with hni | hin
      · exact Or.inl (hAs hni)
      · exact Or.inr ⟨hAg hin, hBg (Nat.lt_of_lt_of_le hji hin)⟩
    · rcases Nat.lt_or_ge j n with hjn | hnj
      · exact Or.inr (hBg hjn)
      · exact Or.inl (hBs hnj)
  | env =>
    obtain ⟨⟨acc, hmv⟩, hlen, hall⟩ := hel
    obtain ⟨g, g', lb, hmove⟩ := proof_ck_emove hmv
    refine ⟨proof_ck_tokIn_move hmove hcut.tokIn, ?_⟩
    rw [proof_ck_restCut_iff, List.pairwise_iff_getElem]
    rw [List.pairwise_iff_getElem] at hpw
    intro j i hj hi hji
    have hj₀ : j < Ls.length := hlen ▸ hj
    have hi₀ : i < Ls.length := hlen ▸ hi
    obtain ⟨a₀, ha₀, hsub⟩ := hpw j i hj₀ hi₀ hji
    obtain ⟨hi1, hi2⟩ := proof_ck_mvE (hall i hi₀ hi).2
    obtain ⟨-, hj2⟩ := proof_ck_mvE (hall j hj₀ hj).2
    refine ⟨a₀, ?_, ?_⟩
    · rw [hi1, hi2]
      exact ha₀
    · rw [hj2]
      exact hsub
  | cont =>
    obtain ⟨rfl, p, p', rfl, -, -, hLs'⟩ := hel
    refine ⟨hcut.tokIn, ?_⟩
    rcases hLs' with rfl | ⟨pn, rfl, hS, -⟩
    · exact s4RestCut_single p'
    · rw [proof_ck_restCut_iff, List.pairwise_pair]
      exact proof_ck_rc_start p' pn hS
  | begin =>
    obtain ⟨rfl, L₀, p, p', -, rfl, -, hct, hLs'⟩ := hel
    refine ⟨hcut.tokIn, ?_⟩
    rw [List.pairwise_append] at hpw
    obtain ⟨hL₀, -, hLp⟩ := hpw
    have hp : p ∈ L₀ ++ [p] := by simp
    rw [proof_ck_restCut_iff]
    rcases hLs' with rfl | ⟨pn, rfl, hS, -⟩
    · refine List.pairwise_append.2 ⟨hL₀, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact proof_ck_ct_rc hFr hFr' hp (by simp) hct a (hLp a ha p (by simp))
    · refine List.pairwise_append.2 ⟨hL₀, List.pairwise_pair.2 (proof_ck_rc_start p' pn hS), ?_⟩
      intro a ha b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact proof_ck_ct_rc hFr hFr' hp (by simp) hct a (hLp a ha p (by simp))
      · exact proof_ck_rc_start a b hS

end

end SSA.V7f394f5c.SC.Pool

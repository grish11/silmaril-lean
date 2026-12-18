module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KPriv.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KPriv
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt RStart)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (OLStartAt)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd roundF)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸}
  {pre pre' : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem proof_pv_theta_rest (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hag : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {a : 𝔸} (ha : a ∈ r.2.2.1.pool.dom) :
    θ' a = θ a := by
  obtain ⟨s, hsub, -, hq, himg⟩ := hat.names
  have hs1 : Supports (↑s : Set 𝔸) r.2.2.1 := fun π hπ => congrArg Prod.fst (hq π hπ)
  have has : a ∈ s := Cfg.ids_subset hs1 (Finset.mem_union_left _ ha)
  exact hag a (hsub has) (himg a has)

theorem proof_pv_mvrec {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Zr : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
    {θ : FinPerm 𝔸} {θ' : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {pre' : List (𝔸 × 𝔸)}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {start : Prop} {D Dl : Finset 𝔸} {q q' : (Env.goOn M sem E F d).Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool} {ek : Prop} {t : 𝔸}
    (h : MvRec M sem E F d θ pre x θ' pre' x' start D Dl q q' B N lb acc ek)
    (hth : ∀ a ∈ q.1.pool.dom, θ' a = θ a)
    (hpv : ∀ a ∈ q.1.pool.dom, a ≠ t → θ a ∈ x.priv)
    (hct : ∀ (a : 𝔸) (z : Zr) (p : Part 𝔸 W Fml) (o : Option Fml), lb = .cont a z p o → a = t) :
    ∀ a ∈ q'.1.pool.dom, a ≠ t → θ' a ∈ x'.priv := by
  intro a ha hat
  rcases h.thr a ha with hb | hp | ⟨z, p, o, hc⟩
  · rw [hth a hb]
    exact h.priv (hpv a hb hat)
  · exact hp
  · exact absurd (hct a z p o hc) hat

theorem proof_pv_step_env {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Zr : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml Zr} {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × L.Q}
    (h : (sys M sem L).step a b) : b.2.2 = a.2.2 := by
  cases h with
  | mk _ _ _ => rfl

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}

theorem proof_pv_olst {s t : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (h : OLSt own s O O')
    (hpv : PvPriv t O) : PvPriv t O' := by
  intro a ha hat
  obtain ⟨-, -, -, -, -, -, -, he⟩ := h.real
  have ha0 : a ∈ O.r.2.2.1.pool.dom := by rw [← he]; exact ha
  rw [h.x, proof_pv_theta_rest h.fwd.toFwdAtW h.θ ha0]
  exact hpv a ha0 hat

theorem proof_pv_olmv {t : 𝔸}
    {K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop}
    {O O' : OLRd M sem E G F c τ Jr} (h : OLMv own K O O')
    (hK : ∀ σr σr' q B N lb acc q', K σr σr' q B N lb acc q' →
      ∀ (a : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml), lb = .cont a z p o → a = t)
    (hpv : PvPriv t O) : PvPriv t O' := by
  obtain ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, hr, hr', -, -, -, -, -, hk, -, -, -, hrec⟩ :=
    h.mv
  have hth : ∀ a ∈ q.1.pool.dom, O'.θ a = O.θ a := by
    intro a ha
    have ha' : a ∈ O.r.2.2.1.pool.dom := by rw [hr]; exact ha
    exact proof_pv_theta_rest h.fwd.toFwdAtW h.θ ha'
  have hpv' : ∀ a ∈ q.1.pool.dom, a ≠ t → O.θ a ∈ O.x.priv := by
    intro a ha hat
    exact hpv a (by rw [hr]; exact ha) hat
  intro a ha hat
  have ha' : a ∈ q'.1.pool.dom := by rw [hr'] at ha; exact ha
  exact proof_pv_mvrec hrec hth hpv' (hK _ _ _ _ _ _ _ _ hk) a ha' hat

theorem proof_pv_olmvR {t : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (h : OLMvR own O O')
    (hpv : PvPriv t O) : PvPriv t O' :=
  proof_pv_olmv h (fun _ _ _ _ _ _ _ _ ⟨_, hl, _⟩ _ _ _ _ hc => by
    subst hc; exact (LRel.not_cont hl).elim) hpv

theorem proof_pv_olmvE {t : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (h : OLMvE own O O')
    (hpv : PvPriv t O) : PvPriv t O' :=
  proof_pv_olmv h (fun _ _ _ _ _ _ _ _ ⟨⟨_, hl, _⟩, _⟩ _ _ _ _ hc => by
    subst hc; exact (LRel.not_cont hl).elim) hpv

theorem proof_pv_ct {t : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (h : PvCt own t O O')
    (hpv : PvPriv t O) : PvPriv t O' := by
  obtain ⟨O₁, h1, -, -, h2⟩ := h
  refine proof_pv_olmv h2 (fun _ _ _ _ _ _ _ _ ⟨z, p, o, hc⟩ a z' p' o' hc' => ?_) (proof_pv_olst h1 hpv)
  rw [hc] at hc'
  exact (MvLbl.cont.inj hc').1.symm

theorem proof_pv_start {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u} {A' : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {t : 𝔸} {s : RStart 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {O : OLRd M sem E G F c τ Jr} (h : OLStartAt t s O) : PvPriv t O := by
  intro a ha _
  rw [h.real] at ha
  simp at ha

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_pv_stage_move {t : 𝔸} {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A)} {q q' : (Env.goOn M sem E F (Tree.go c)).Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml (Y ⊕ A)} {z : Part 𝔸 W Fml} {acc : Bool}
    {start ek : Prop}
    (hat : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l)
    (hag : ∀ a ∈ D, θ a ∈ l.1 → θ' a = θ a)
    (hrec : MvRec M sem E F (Tree.go c) θ pre x θ' pre' x' start D l.1 q q' B N lb acc ek)
    (hpv : ∀ a ∈ q.1.pool.dom, a ≠ t → θ a ∈ x.priv)
    (hct : ∀ (a : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml),
      lb = .cont a z p o → a = t) :
    ∀ a ∈ (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q').2.2.1.pool.dom, a ≠ t → θ' a ∈ x'.priv :=
  proof_pv_mvrec hrec (fun _ ha => proof_pv_theta_rest hat.toFwdAtW hag ha) hpv hct

theorem proof_pv_getLast {α : Type u} (L₀ : List α) (p : α) : (L₀ ++ [p]).getLast? = some p := by
  simp

theorem proof_pv_at_last {α : Type u} (L₀ L₁ : List α) (p p' : α) :
    (L₀ ++ p' :: L₁)[(L₀ ++ [p]).length - 1]? = some p' := by
  simp

theorem proof_s4DkPrivOk (hC : PvContAt M sem E own G Rs F Jr J J' sd c c' τ) :
    S4DkPrivOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' ctx
  have hC' := hC kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' ctx
  have hR : ∀ p ∈ Ls, PvPriv t p.2 := ctx.inv.restPrivR
  refine ⟨?_, ?_⟩
  ·
    have hpv0 := ctx.inv.restPriv
    rcases ctx.st with ⟨-, hθ, -, hx, hr, -⟩ | ⟨-, hs, -, -, -, hx, hag⟩ |
        ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, hr, hr', -, -, -, -, -, hk, -, -, -, hag, hrec⟩
    · subst hθ hx hr
      exact hpv0
    · subst hx
      intro a ha hat
      have he := proof_pv_step_env hs
      have ha0 : a ∈ r.2.2.1.pool.dom := by rw [← he]; exact ha
      rw [proof_pv_theta_rest ctx.fwd.toFwdAtW hag ha0]
      exact hpv0 a ha0 hat
    · cases kd with
      | ret => exact hk.elim
      | begin => exact hk.elim
      | thr s' n =>
        subst hr hr'
        obtain ⟨-, l₀, hl, -⟩ := hk
        exact proof_pv_stage_move ctx.fwd hag hrec hpv0 fun a z p o hc => by
          subst hc; exact (LRel.not_cont hl).elim
      | env =>
        subst hr hr'
        obtain ⟨l₀, hl, -⟩ := hk
        exact proof_pv_stage_move ctx.fwd hag hrec hpv0 fun a z p o hc => by
          subst hc; exact (LRel.not_cont hl).elim
      | cont =>
        clear hrec hag hk hr hr'
        obtain ⟨D, σr, σr', q, q', B, N, lb, z, acc, hr, hr', hag, hrec, zc, pc, oc, hlb⟩ :=
          hC'.1 rfl
        have hat := ctx.fwd
        subst hr hr'
        exact proof_pv_stage_move hat hag hrec hpv0 fun a z p o hc => by
          rw [hlb] at hc
          exact (MvLbl.cont.inj hc).1.symm
  ·
    have el := ctx.el
    cases kd with
    | ret =>
      obtain ⟨-, hL⟩ := el
      subst hL
      exact hR
    | thr s n =>
      obtain ⟨-, -, hlen, -, hi⟩ := el
      intro p hp
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hp
      have hiL : i < Ls.length := hlen ▸ hi'
      obtain ⟨-, hR', hS, hE⟩ := hi i hiL hi'
      have h0 : PvPriv t Ls[i].2 := hR _ (List.getElem_mem hiL)
      rcases lt_trichotomy i n with h | h | h
      · exact proof_pv_olmvR (hR' h) h0
      · exact proof_pv_olst (hS h) h0
      · exact proof_pv_olmvE (hE h) h0
    | env =>
      obtain ⟨-, hlen, hi⟩ := el
      intro p hp
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hp
      have hiL : i < Ls.length := hlen ▸ hi'
      exact proof_pv_olmvE (hi i hiL hi').2 (hR _ (List.getElem_mem hiL))
    | cont =>
      obtain ⟨-, p, p', hL, -, hct, hL'⟩ := el
      have hpc : PvCt own t p.2 p'.2 := by
        refine hC'.2 (Or.inl rfl) p p' (by rw [hL]; rfl) ?_ hct
        rcases hL' with hL' | ⟨pn, hL', -⟩ <;> · rw [hL, hL']; rfl
      have hp' : PvPriv t p'.2 := proof_pv_ct hpc (hR p (by rw [hL]; exact List.mem_singleton_self _))
      rcases hL' with hL' | ⟨pn, hL', hst, -⟩
      · subst hL'
        intro q hq
        rw [List.mem_singleton.1 hq]
        exact hp'
      · subst hL'
        intro q hq
        rcases List.mem_pair.1 hq with rfl | rfl
        · exact hp'
        · exact proof_pv_start hst
    | begin =>
      obtain ⟨-, L₀, p, p', -, hL, -, hct, hL'⟩ := el
      have hpc : PvCt own t p.2 p'.2 := by
        refine hC'.2 (Or.inr rfl) p p' (by rw [hL]; exact proof_pv_getLast L₀ p) ?_ hct
        rcases hL' with hL' | ⟨pn, hL', -⟩ <;> · rw [hL, hL']; exact proof_pv_at_last _ _ _ _
      have hp' : PvPriv t p'.2 := proof_pv_ct hpc (hR p (by rw [hL]; simp))
      have h0 : ∀ q ∈ L₀, PvPriv t q.2 := fun q hq => hR q (by rw [hL]; simp [hq])
      rcases hL' with hL' | ⟨pn, hL', hst, -⟩
      · subst hL'
        intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact h0 q hq
        · rw [List.mem_singleton.1 hq]
          exact hp'
      · subst hL'
        intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact h0 q hq
        · rcases List.mem_pair.1 hq with rfl | rfl
          · exact hp'
          · exact proof_pv_start hst

theorem proof_pvContAt : PvContAt M sem E own G Rs F Jr J J' sd c c' τ := by
  intro kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' ctx
  refine ⟨fun hk => ?_, fun _ _ _ _ _ hct => hct⟩
  subst hk
  rcases ctx.st with ⟨hb, -⟩ | ⟨hk, -⟩ |
      ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, hr, hr', -, -, -, -, -, hk, -, -, -, hag, hrec⟩
  · cases hb
  · rcases hk with hk | ⟨_, hk⟩ <;> cases hk
  · exact ⟨D, σr, σr', q, q', B, N, lb, z, acc, hr, hr', hag, hrec, hk⟩

theorem proof_s4DkPriv : S4DkPrivOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkPrivOk proof_pvContAt

end

end SSA.V7f394f5c.SC.Pool

module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KOpqB.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCopyEnv.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KLinkSt.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KLinks.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KRdOpq.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KSafe.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KStepFr.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KStepFr
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt LibSt.start Rd RoundAt forall₂_exists_left
  forall₂_exists_right)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V76b54c82.SC.Pool (RdL mh_rsThr_stop opqEarlyOk)
open _root_.SSA.V79f482db.SC.Pool (CopyKept Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd OpaqueRd roundF roundRs)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

theorem proof_sf_lift {α β γ : Type*} {R : α → β → Prop} {P : α → β → γ → Prop} :
    ∀ {L : List α} {L' : List β}, List.Forall₂ R L L' →
      (∀ a ∈ L, ∀ b ∈ L', R a b → ∃ g, P a b g) →
      ∃ L'' : List (β × γ), L''.map Prod.fst = L' ∧
        List.Forall₂ (fun a bg => P a bg.1 bg.2) L L''
  | _, _, .nil, _ => ⟨[], rfl, .nil⟩
  | a :: L, b :: L', .cons hab h, hP => by
    obtain ⟨g, hg⟩ := hP a List.mem_cons_self b List.mem_cons_self hab
    obtain ⟨L'', h1, h2⟩ := proof_sf_lift h fun a' ha' b' hb' =>
      hP a' (List.mem_cons_of_mem _ ha') b' (List.mem_cons_of_mem _ hb')
    exact ⟨(b, g) :: L'', by simp [h1], .cons hg h2⟩

theorem proof_sf_split {α β : Type*} {R : α → β → Prop} :
    ∀ (A : List β) {b : β} {C : List β} {L : List α} {L' : List β},
      List.Forall₂ R L L' → L' = A ++ b :: C →
      ∃ (A₀ : List α) (a : α) (C₀ : List α), L = A₀ ++ a :: C₀ ∧ R a b ∧ List.Forall₂ R C₀ C
  | [], _, _, _, _, .cons hab h, rfl => ⟨[], _, _, rfl, hab, h⟩
  | _ :: A, _, _, _, _, .cons _ h, rfl => by
    obtain ⟨A₀, a, C₀, rfl, hab, hC⟩ := proof_sf_split A h rfl
    exact ⟨_ :: A₀, a, C₀, rfl, hab, hC⟩

theorem proof_sf_ex_iff {α β : Type*} {R : α → β → Prop} {f : α → Prop} {f' : β → Prop}
    {L : List α} {L' : List β} (h : List.Forall₂ R L L') (hf : ∀ a b, R a b → (f' b ↔ f a)) :
    (∃ b ∈ L', f' b) ↔ ∃ a ∈ L, f a := by
  constructor
  · rintro ⟨b, hb, hfb⟩
    obtain ⟨a, ha, hab⟩ := forall₂_exists_right h hb
    exact ⟨a, ha, (hf a b hab).1 hfb⟩
  · rintro ⟨a, ha, hfa⟩
    obtain ⟨b, hb, hab⟩ := forall₂_exists_left h ha
    exact ⟨b, hb, (hf a b hab).2 hfa⟩

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_sf_fmap_empty {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type u} {m : FMap 𝔸 β} (h : ∀ a, m.val a = none) : m = FMap.empty :=
  FMap.ext_val (funext fun a => by rw [h a]; rfl)

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

theorem proof_sf_opq_step {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q]
    {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    (hO : OpaqueRd M sem F c v r) (hF : FitsAt sem v.2.1 v.2.2.2.1 z)
    (hst : Step M sem v.2.1 v.2.2.2.1 s B N v'.2.1) (hd : Disjoint B (v.1 ∪ supp (𝔸 := 𝔸) z.1))
    (h1 : v'.1 = v.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1) (h2 : v'.2.2 = v.2.2) :
    (sys M sem (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c))).step r
      (r.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, v'.2.1, r.2.2) ∧
    FitsAt sem r.2.1 r.2.2.2.1 z ∧ Step M sem r.2.1 r.2.2.2.1 s B N v'.2.1 ∧
    Disjoint B (r.1 ∪ supp (𝔸 := 𝔸) z.1) ∧
    OpaqueRd M sem F c v' (r.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, v'.2.1, r.2.2) := by
  obtain ⟨ρ, B₀, gB, hsp, hbj, hsub, hpool, hrest⟩ := hO
  obtain ⟨rD, rσ, rq⟩ := r
  obtain ⟨vD, vσ, vq⟩ := v
  obtain ⟨vD', vσ', vq'⟩ := v'
  simp only at hsub hpool hrest hsp hbj hF hst hd h1 h2 ⊢
  subst hpool hrest h1 h2
  have hd' : Disjoint B (rD ∪ supp (𝔸 := 𝔸) z.1) :=
    Finset.disjoint_of_subset_right (Finset.union_subset_union hsub (Finset.Subset.refl _)) hd
  exact ⟨EStep.mk (z := z) hF hst hd', hF, hst, hd', ρ, B₀, gB, hsp, hbj,
    Finset.union_subset_union (Finset.union_subset_union hsub (Finset.Subset.refl _))
      (Finset.Subset.refl _), rfl, rfl⟩

theorem proof_sfOpqEarlyOk {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q]
    (F : E.Q → Prop) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) :
    SFOpqEarlyOk sem M E F c := by
  intro hW s e e' r hO hE hs hg₁ hpo htk
  obtain ⟨ρ, B₀, gB, hsp, hbj, hsub, hpool, hrest⟩ := hO
  obtain ⟨rD, rσ, rq⟩ := r
  obtain ⟨eD, eσ, σ₂, g₁, o⟩ := e
  obtain ⟨Bn, N, z, σ₂', g₁', lb, l₀, σ', rfl, hF, hl, hst, hg₁', hMove, hfit, hd⟩ := hE
  simp only at hsub hpool hrest hsp hbj hF hst hg₁' hMove hfit hd hs hg₁ hpo htk ⊢
  subst hpool hrest
  have hsm : s ∈ σ₂.pool.dom := by
    cases hst <;> exact FMap.mem_dom_of_eq_some (by assumption)
  have hsB : s ∈ B₀.pool.dom := by
    rcases hsp.pool.mem_dom.1 hsm with h | h
    · exact absurd h hs
    · exact h
  have hBn : Disjoint Bn g₁.2.2.2.dom :=
    Finset.disjoint_of_subset_right (htk.trans Finset.subset_union_left) hd
  obtain ⟨B', gB', hsp', hgB', hbe⟩ :=
    opqEarlyOk F σ₂ ρ B₀ σ₂' gB g₁ g₁' o s Bn N l₀ false hsp hbj hg₁ hsB hst hg₁' hpo hBn
      (fun h => by cases h)
  have hd' : Disjoint Bn (rD ∪ supp (𝔸 := 𝔸) z.1) :=
    Finset.disjoint_of_subset_right (Finset.union_subset_union hsub (Finset.Subset.refl _)) hd
  exact ⟨Bn, Bn, z, lb, σ',
    (ρ, g₁', LibSt.start S Y gB' ((B', gB', o) : (Env.roundEnv M sem E F).Q)),
    hF, Or.inr ⟨l₀, hl, hbe⟩, hMove, hfit, hd', ⟨l₀, hl, hbe⟩, rfl, ρ, B', gB', hsp', hgB',
    Finset.union_subset_union (Finset.union_subset_union hsub (hst.made_subset hW))
      (Finset.Subset.refl _), rfl, rfl⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {t : 𝔸} {ot : Option Fml} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
  {Ls : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}

theorem proof_sf_round_st (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ)
    (hI : S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x r l)
    {p : RdL M sem E G F c τ Jr} (hp : p ∈ Ls)
    {e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    (hR' : RoundAt M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t e'.1 u' e'.2)
    (he1 : e'.1 = p.1.1) {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    (hF : FitsAt sem p.1.2.2.1 p.1.2.2.2.2.1 z)
    (hst : Step M sem p.1.2.2.1 p.1.2.2.2.2.1 s B N e'.2.2.1)
    (hd : Disjoint B (p.1.2.1 ∪ supp (𝔸 := 𝔸) z.1))
    (h1 : e'.2.1 = p.1.2.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1) (h2 : e'.2.2.2 = p.1.2.2.2) :
    ∃ O' : OLRd M sem E G F c τ Jr, OLSt own s p.2 O' ∧ OLOk M sem own G F c τ Jr t e' O' ∧
      O'.r.2.2 = p.2.r.2.2 := by
  have hok := hI.i1 p hp
  obtain ⟨hstep, hF', hst', hd', hO'⟩ := proof_sf_opq_step hok.real hF hst hd h1 h2
  obtain ⟨O', hO'r, hOL, hok'⟩ :=
    (frLinkStOk : FrLinkStOk sem M E own G Rs F Jr J J' sd c c' τ) H t s p.1 e' p.2 _ hok he1
      hstep ⟨B, N, z, hF', hst', hd', rfl, rfl⟩ hO' (hI.i4 p hp)
      ((s4SafeOk : S4SafeOk sem M E own G Rs F Jr J J' sd c c' τ) H t ot u Ls r hI.toS4Fr p hp)
      (fun _ => proof_sf_fmap_empty fun a => frel_out_none hR'.rel a)
  exact ⟨O', hOL, hok', by rw [hO'r]⟩

theorem proof_sf_round_mv (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ)
    (hlink : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ)
    (hopq : SFOpqEarlyOk sem M E F c)
    (hI : S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x r l)
    {p : RdL M sem E G F c τ Jr} (hp : p ∈ Ls)
    {e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    (hR' : RoundAt M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t e'.1 u' e'.2)
    (he1 : e'.1 = p.1.1) {s : 𝔸} (hE : SFEarly sem M E F s p.1.2 e'.2)
    (hs : s ∉ p.2.r.2.2.1.pool.dom) :
    ∃ O' : OLRd M sem E G F c τ Jr, OLMvE own p.2 O' ∧ OLOk M sem own G F c τ Jr t e' O' ∧
      O'.r.2.2.1 = p.2.r.2.2.1 := by
  have hok := hI.i1 p hp
  obtain ⟨-, hg₁, hpo, htk, -⟩ :=
    (s4RdOpqOk : S4RdOpqOk sem M E own G F Jr J sd c τ) t ot u Ls r hI.toS4Fr p hp
  obtain ⟨B, N, z, lb, σr', q', hF, hmE, hMv, hfit, hd, hbs, hq1, hO'⟩ :=
    hopq H.fwd.back.w1 s p.1.2 e'.2 p.2.r hok.real hE hs hg₁ hpo htk
  have hcopy : ∀ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ →
      BsEnv sem (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)) p.2.r.2.2 B N l₀
        false q' →
      CopyKept p.2.θ p.2.pre p.2.x p.2.r.2.1 σr' := fun l₀ hl hb =>
    copyEnvOk (Env.roundEnv M sem E F) own G (roundRs G c τ Jr) (roundF M sem E F)
      (Sum.map id τ) (Tree.go c) p.2.θ p.2.pre p.2.gh p.2.x p.2.r.1 p.2.r.2.1 σr' p.2.r.2.2 q'
      B N lb l₀ false p.2.l hok.fwd.toFwdAtW (hI.i4 p hp) hMv hfit hl hb
  have hstop : ∀ (a : 𝔸) (p₁ : Part 𝔸 W Fml),
      RsThr M sem (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)) (Tree.go c)
        p.2.r.2.2 B N lb q' → lb = .node (.stop a p₁) → p.2.θ a ∈ p.2.x.priv := by
    rintro a p₁ hrs rfl
    obtain ⟨κ, hκ⟩ := mh_rsThr_stop hrs
    by_cases hat : a = t
    · subst hat
      exact absurd hκ ((s4RdNoStopOk : S4RdNoStopOk sem M E own G Rs F Jr J J' sd c c' τ) H a
        ot u Ls r hI.toS4Fr p hp κ p₁)
    · exact hI.restPrivR p hp a (FMap.mem_dom_of_eq_some hκ) hat
  have hJr : ∀ (a : 𝔸) (y : Y ⊕ A) (g : Part 𝔸 W Fml), p.2.r.2.1.out.val a = some (y, g) →
      Jr y g := by
    intro a y g h
    obtain ⟨-, -, -, -, -, -, hpool, -⟩ := hok.real
    rw [hpool, frel_out_none (hI.rounds.rounds p.1 (List.mem_map_of_mem hp)).rel a] at h
    cases h
  have hσ : σr'.out = FMap.empty := by
    obtain ⟨-, -, -, -, -, -, hpool, -⟩ := hO'
    exact proof_sf_fmap_empty fun a => by
      change (σr', q').1.out.val a = none
      rw [hpool]
      exact frel_out_none hR'.rel a
  obtain ⟨O', hO'r, hmv, hok'⟩ := hlink H t p.1 e' p.2 p.2.r.1 p.2.r.2.1 σr' p.2.r.2.2 q' B N lb z
    false (fun σr σr' q B N lb acc q' => (∃ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ ∧
      BsEnv sem (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)) q B N l₀ acc q') ∧
      CopyKept p.2.θ p.2.pre p.2.x σr σr')
    ⟨hbs, by obtain ⟨l₀, hl, hb⟩ := hbs; exact hcopy l₀ hl hb⟩
    hok he1 rfl hF hmE hMv hfit hd hO' hcopy hstop hJr
    (by rw [hq1]; exact hok.fwd.restOut) (fun h => by rw [hq1]; exact h) (fun _ => hσ)
  exact ⟨O', hmv, hok', by rw [hO'r]; exact hq1⟩

theorem proof_s4StepFrOk_of (hreal : SFRealOk sem M E own G Rs F Jr J J' sd c c' τ)
    (hopq : SFOpqEarlyOk sem M E F c) (hlink : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ) :
    S4StepFrOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls θ pre gh x r r' l hat hI hs _hsafe hout
  obtain ⟨p₀, Lt, rfl⟩ : ∃ p₀ Lt, Ls = p₀ :: Lt := by
    obtain ⟨p, hp, -⟩ := hI.head
    cases Ls with
    | nil => simp at hp
    | cons p₀ Lt => exact ⟨p₀, Lt, rfl⟩
  have hp₀ : p₀ ∈ p₀ :: Lt := List.mem_cons_self
  rcases hreal H t ot u p₀ Lt θ pre gh x r r' l hat hI hs hout with
    ⟨hLt, hro, v, hv, hv1, hv2⟩ |
    ⟨s, u', e₀', Lt', hsu, hR', hC', htin', hhead', htc, he₀, hs₀, hdat₀, hF2⟩
  ·
    refine ⟨.ret, u, p₀ :: Lt, Or.inl rfl, ?_, rfl, rfl⟩
    exact ⟨hI.sdG, hI.rounds, hI.colours, ⟨p₀, rfl, v, Or.inr ⟨hLt, hro, hv⟩, hv1, hv2⟩, hI.i1,
      hI.later, hI.tin, hI.startJ⟩
  ·
    obtain ⟨B, N, z, hF, hst, hd, h1, h2⟩ := hdat₀
    obtain ⟨O₀', hOL₀, hok₀', hr₀'⟩ :=
      proof_sf_round_st H hI hp₀ (hR'.rounds e₀' List.mem_cons_self) he₀ hF hst hd h1 h2
    have hsL : ∀ p ∈ Lt, s ∉ p.2.r.2.2.1.pool.dom := by
      intro p hp hsp
      obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem hp
      rcases (hI.later (p₀ :: L₁) L₂ p (by rw [hL]; rfl) s).1 hsp with
        ⟨p', hp', hsp'⟩ | ⟨rfl, -, hno⟩
      · have hap := hI.colours.apart
        rw [List.map_cons, List.pairwise_cons] at hap
        have hp'L : p' ∈ Lt := by rw [hL]; simp [hp']
        exact Finset.disjoint_left.1 (hap.1 p'.1 (List.mem_map_of_mem hp'L)) hs₀ hsp'
      · exact hno p₀ hp₀ hs₀
    obtain ⟨Lt'', hmap, hF2'⟩ := proof_sf_lift (P := fun (p : RdL M sem E G F c τ Jr)
        (e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)) (O' : OLRd M sem E G F c τ Jr) =>
        e'.1 = p.1.1 ∧ e'.2.2.1.pool = p.1.2.2.1.pool ∧ OLMvE own p.2 O' ∧
          OLOk M sem own G F c τ Jr t e' O' ∧ O'.r.2.2.1 = p.2.r.2.2.1) hF2 (by
      intro p hp e' he' ⟨he1, hpool, hE⟩
      obtain ⟨O', h1', h2', h3'⟩ := proof_sf_round_mv H hlink hopq hI (List.mem_cons_of_mem _ hp)
        (hR'.rounds e' (List.mem_cons_of_mem _ he')) he1 hE (hsL p hp)
      exact ⟨O', he1, hpool, h1', h2', h3'⟩)
    subst hmap
    have hmapL : (((e₀', O₀') :: Lt'' : List (RdL M sem E G F c τ Jr))).map Prod.fst =
        e₀' :: Lt''.map Prod.fst := rfl
    have htc' : (t ∈ u'.2.1.pool.dom ∧ ∀ p' ∈ (e₀', O₀') :: Lt'', t ∉ p'.1.2.2.1.pool.dom) ↔
        (t ∈ u.2.1.pool.dom ∧ ∀ p ∈ p₀ :: Lt, t ∉ p.1.2.2.1.pool.dom) := by
      rw [← htc, ← hmapL, List.forall_mem_map]
    refine ⟨.thr s 0, u', (e₀', O₀') :: Lt'', Or.inr ⟨s, rfl⟩, ?_, ?_⟩
    · refine ⟨hI.sdG, hR',
        hC', ?_, ?_, ?_, htin', ?_⟩
      ·
        obtain ⟨v, hv, hv1, hv2⟩ := hhead'
        refine ⟨(e₀', O₀'), rfl, v, ?_, hv1, hv2⟩
        rcases hv with hv | ⟨hLt', hro, hstv⟩
        · exact Or.inl hv
        · refine Or.inr ⟨?_, hro, hstv⟩
          show Lt'' = []
          exact List.map_eq_nil_iff.1 hLt'
      ·
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hok₀'
        · obtain ⟨a, -, h⟩ := forall₂_exists_right hF2' hp
          exact h.2.2.2.1
      ·
        intro L₁ L₂ p hL s'
        rcases L₁ with _ | ⟨q, L₁⟩
        · obtain ⟨rfl, rfl⟩ : (e₀', O₀') = p ∧ Lt'' = L₂ := List.cons.inj hL
          have hb := hI.later [] Lt p₀ rfl s'
          have e₁ : O₀'.r.2.2.1 = p₀.2.r.2.2.1 := by rw [hr₀']
          show s' ∈ O₀'.r.2.2.1.pool.dom ↔ _
          rw [e₁]
          exact hb.trans (Iff.or (proof_sf_ex_iff hF2' (f := fun p' => s' ∈ p'.1.2.2.1.pool.dom)
            (f' := fun p' => s' ∈ p'.1.2.2.1.pool.dom)
            (fun a b h => by show s' ∈ _ ↔ s' ∈ _; rw [h.2.1])).symm
              (and_congr_right fun _ => htc'.symm))
        · have hL' : Lt'' = L₁ ++ p :: L₂ := (List.cons.inj hL).2
          obtain ⟨A₀, a, C₀, hA, hab, hC⟩ := proof_sf_split L₁ hF2' hL'
          have hb := hI.later (p₀ :: A₀) C₀ a (by rw [hA]; rfl) s'
          rw [hab.2.2.2.2]
          exact hb.trans (Iff.or (proof_sf_ex_iff hC (f := fun p' => s' ∈ p'.1.2.2.1.pool.dom)
            (f' := fun p' => s' ∈ p'.1.2.2.1.pool.dom)
            (fun a b h => by show s' ∈ _ ↔ s' ∈ _; rw [h.2.1])).symm
              (and_congr_right fun _ => htc'.symm))
      ·
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · show G ⊆ e₀'.1.D ∧ _
          rw [he₀]
          exact hI.startJ p₀ hp₀
        · obtain ⟨a, ha, h⟩ := forall₂_exists_right hF2' hp
          rw [h.1]
          exact hI.startJ a (List.mem_cons_of_mem _ ha)
    · refine ⟨Nat.zero_lt_succ _, hsu, by simp [hF2'.length_eq], ?_, ?_⟩
      · intro p hp
        simp only [List.getElem?_cons_zero, Option.mem_def, Option.some.injEq] at hp
        subst hp
        exact hs₀
      · intro i h h'
        rcases i with _ | i
        · exact ⟨he₀, fun h => absurd h (Nat.not_lt_zero _), fun _ => hOL₀,
            fun h => absurd h (lt_irrefl 0)⟩
        · have hi : i < Lt.length := Nat.lt_of_succ_lt_succ h
          have hi' : i < Lt''.length := Nat.lt_of_succ_lt_succ h'
          have hR := hF2'.get hi hi'
          simp only [List.get_eq_getElem] at hR
          simp only [List.getElem_cons_succ]
          exact ⟨hR.1, fun h => absurd h (Nat.not_lt_zero _),
            fun h => absurd h (Nat.succ_ne_zero _), fun _ => hR.2.2.1⟩

end

end SSA.V7f394f5c.SC.Pool

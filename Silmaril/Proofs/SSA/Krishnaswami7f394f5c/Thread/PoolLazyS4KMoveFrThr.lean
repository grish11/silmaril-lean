module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrReal.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrThr.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KStepFrReal.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveFrThr
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Colours.step Env.liberal LibSt RStart Rd RoundAt Rounds.of_tr
  forall₂_exists_right forall₂_of_mem rsplit_step_data)
open _root_.SSA.V76b54c82.SC.Pool (RdL)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_mft_side {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}
    {E₀ : SSA.Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {F₀ : E₀.Q → Prop} {x x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Z} {acc : Bool} (h : (E₀.resume M sem d F₀).move x B N l acc x') :
    BigJoin (x'.1.part (E₀.part x'.2.2)) x'.1.slots x'.2.1 := by
  rcases h with ⟨hr, -⟩ | ⟨l₀, -, hb⟩
  · cases hr with
    | thr _ hb => cases hb with | mk _ hj => exact hj
    | resume _ _ hj => exact hj
  · cases hb with
    | env _ _ _ hj => exact hj
    | take _ _ _ _ hj => exact hj

theorem proof_mft_rest_val {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) {a : 𝔸} {x : Tree (thrSigF 𝔸 Fml S).R Y × Part 𝔸 W Fml}
    (ha : v.2.2.1.pool.val a = some x) : u.2.1.pool.val a = some x := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨ρ₁, -, hJ, -⟩ := h
  cases hJ with
  | mk hsp _ _ _ _ => exact hsp.pool.right ha

omit [Nominal 𝔸 Y] in
theorem proof_mft_bstep_mem {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {s : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Y} (h : BStep M sem σ₂ s B N l σ₂') : s ∈ σ₂.pool.dom := by
  cases h <;> exact FMap.mem_dom_of_eq_some (by assumption)

theorem proof_mft_f2_mem {α β : Type*} {R : α → β → Prop} :
    ∀ {L : List α} {L' : List β}, List.Forall₂ R L L' →
      List.Forall₂ (fun a b => R a b ∧ b ∈ L') L L'
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons ⟨h, List.mem_cons_self⟩
      ((proof_mft_f2_mem t).imp fun _ _ h => ⟨h.1, List.mem_cons_of_mem _ h.2⟩)

theorem proof_mft_here (hW : NomSepAlg.W1 𝔸 W) {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {F₀ : E₀.Q → Prop}
    {Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {t : 𝔸} {st : RStart 𝔸 S W Fml Y A E₀.Q}
    {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E₀.Q}
    {e : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    (h : RoundAt M sem E₀ c F₀ Mid Sp t st (D, σ, q) e) (hS : Sound M sem E₀ (D, σ, q))
    (hS' : Sound M sem E₀ (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q)) (hz : supp (𝔸 := 𝔸) z.1 ⊆ D)
    (hF : FitsAt sem σ (E₀.part q) z) (hst : Step M sem σ (E₀.part q) s B N σ')
    (hd : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1)) (hs : s ∈ e.2.1.pool.dom)
    (hret : ∀ y p, e.2.1.pool.val s ≠ some (Tree.ret y, p)) :
    ∃ σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A),
      RoundAt M sem E₀ c F₀ Mid Sp t st (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q)
        (e.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', e.2.2) ∧ e.1 = D ∧
      FitsAt sem e.2.1 e.2.2.2.1 z ∧ Step M sem e.2.1 e.2.2.2.1 s B N σ₁' := by
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := e
  obtain ⟨ρ₁, hP, hJ, hDD, hsubD, -, hpids⟩ := h.rel
  cases hJ with
  | mk hsp hside _ _ hids =>
  simp only at hDD hsubD hpids hs hret ⊢
  obtain rfl : D₁ = D := Finset.Subset.antisymm
    ((hsubD z hF).trans (Finset.union_subset (Finset.Subset.refl _) hz)) hDD
  obtain ⟨σ₁', ρ₁', σ₂', g₁', hv, hP', hJ', -, hiN, hF₁, hcase⟩ :=
    rsplit_step_data (d := Tree.go c) hW hP hsp hside hids hF hst hd hret
      fun c₀ p₀ h₀ =>
        ⟨fun k v κ e => not_thrFault_step (e ▸ (hS.thread (hsp.pool.right h₀)).1),
          (hS.thread (hsp.pool.right h₀)).2⟩
  rcases hcase with ⟨-, h1, h2, hstep⟩ | ⟨hn, -⟩
  · subst σ₂' g₁'
    have hr : (sys M sem (E₀.resume M sem (Tree.go c) F₀)).Reach (D₁, σ₁, (σ₂, g₁, q))
        (D₁ ∪ N ∪ supp z.1, σ₁', (σ₂, g₁, q)) :=
      reach_resume_iff.2 (Relation.ReflTransGen.single (Or.inl hv))
    exact ⟨σ₁', ⟨h.start, h.sup, h.fits, h.reach.trans hr, h.valid.reach hr, ρ₁', hP', hJ',
      Finset.Subset.refl _, fun _ _ => Finset.subset_union_left, hS',
      hiN.trans ((Finset.union_subset_union_left hpids).trans Finset.subset_union_left)⟩,
      rfl, hF₁, hstep⟩
  · exact absurd hs hn

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_mfrRdThrOk : MfrRdThrOk sem M E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls₁ D σr σr' q q' B N lb z acc s l₀ hfr hrd hF hmv hMv hfit hd ho hkp ho' hl
    hbs hq
  have hW : NomSepAlg.W1 𝔸 W := H.fwd.back.w1
  have hM : ∀ a, M.PersAct a := H.fwd.back.pers
  have hR := hfr.rounds
  have hC := hfr.colours
  have htin := hfr.tin
  have hside := proof_mft_side hmv
  obtain ⟨p₀, hp₀, v, hv, hv1, hv2⟩ := hfr.head

  have hvp : v = p₀.1.2 := by
    rcases hv with hv | ⟨-, hro, -⟩
    · exact hv
    · exfalso
      have hlb : ∀ (s' : 𝔸) (x : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml),
          lb ≠ .cont s' x p o := fun s' x p o h => by
        subst h
        exact hl.not_cont
      have h1 : σr'.out ≠ FMap.empty := by
        rw [mfr_move_out hMv hlb]
        exact hro
      have h2 : q'.1.pool = FMap.empty := by
        by_contra h
        exact h1 (ho' h)
      have h3 : q.1.pool = FMap.empty := by
        by_contra h
        exact hkp h h2
      exact mfr_ne_empty (proof_mft_bstep_mem hbs) h3
  subst hvp
  obtain ⟨Lt, rfl⟩ : ∃ Lt, Ls₁ = p₀ :: Lt := by
    cases Ls₁ with
    | nil => simp at hp₀
    | cons a L =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp₀
      exact ⟨L, by rw [hp₀]⟩
  clear hp₀
  obtain ⟨⟨st, D₁, σ₁, σ₂, g₁, q₀⟩, O⟩ := p₀
  simp only at hv1 hv2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv2
  obtain ⟨σ₂', g₁', q₀'⟩ := q'
  simp only at hq ho hkp ho' hbs hside hMv hfit hF hrd
  subst hq
  obtain ⟨Du, σu, qu⟩ := u
  have hR₀ := hR.rounds _ (List.mem_map_of_mem (List.mem_cons_self (a := (⟨(st, D₁, σr, σ₂, g₁,
    q₀'), O⟩ : RdL M sem E G F c τ Jr)) (l := Lt)))
  have hd₁ : Disjoint B (D₁ ∪ supp (𝔸 := 𝔸) z.1) :=
    hd.mono_right (Finset.union_subset_union_left hv1)
  obtain ⟨σu', N', N₀, hFu, hsu, hdu, hb₀, hN₀, hqq, hmove, hrel0⟩ :=
    mfr_merge_thr (F₀ := fun x : LibSt 𝔸 S W Fml Y E.Q => F x.env) (acc := false) hW hM
      hR₀.rel hF hl hbs hside (fun h => absurd h (by simp)) hMv hfit hd₁
  simp only at hFu hsu hdu hb₀ hqq hmove hrel0
  subst hqq

  have hs₂ : s ∈ σ₂.pool.dom := proof_mft_bstep_mem hbs
  obtain ⟨hsu0, hsn0⟩ := (mfr_frel_dom hR₀.rel s).1 hs₂
  simp only at hsu0 hsn0
  have hnotret : ∀ (y : Y) (p : Part 𝔸 W Fml), σu.pool.val s = some (Tree.ret y, p) → False := by
    intro y p hy
    obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 hs₂
    have hx' := proof_mft_rest_val hR₀.rel hx
    simp only at hx'
    rw [hy] at hx'
    obtain rfl := Option.some.inj hx'
    have h := mfr_bstep_ret hbs hx
    rw [ho] at h
    simp [FMap.empty] at h

  have hnoret : ∀ p ∈ Lt, ∀ (r : Y ⊕ A) (g : Part 𝔸 W Fml),
      p.1.2.2.1.pool.val s ≠ some (Tree.ret r, g) := by
    intro p hp r g hs
    have hRp := hR.rounds p.1 (List.mem_map_of_mem (List.mem_cons_of_mem _ hp))
    have hst : s = t := hRp.valid.ret_id hs
    cases r with
    | inl y =>
      have h1 := frel_pool_thr hRp.rel hs
      refine hnotret y g ?_
      rw [show σu = (Du, σu, q₀').2.1 from rfl, h1, Tree.ret_bind]
      rfl
    | inr x' =>
      subst hst
      exact hrd p hp x' g hs l₀ σ₂' hl hbs

  obtain ⟨k, hk, hsk⟩ : ∃ k, ∃ hk : k < Lt.length, s ∈ Lt[k].1.2.2.1.pool.dom := by
    rcases hC.cover s hsu0 with ⟨e, he, hse⟩ | ⟨hst, y, p, hy⟩
    · simp only [List.map_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact absurd hse hsn0
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
        exact ⟨k, hk, hse⟩
    · rw [← hst] at hy
      exact (hnotret y p hy).elim

  have hstE : (sys M sem (Env.liberal M sem E F)).step (Du, σu, q₀')
      (Du ∪ N' ∪ supp (𝔸 := 𝔸) z.1, σu', q₀') := EStep.mk hFu hsu hdu
  have hS' := hR.sound.step hstE
  have hz := hR.known.supp_whole hFu

  obtain ⟨L', hL'⟩ := forall₂_of_mem
      (R := MftR M sem E F J c t s B (Du ∪ N' ∪ supp (𝔸 := 𝔸) z.1, σu', q₀'))
      (Lt.map Prod.fst) (fun e he => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    have hRp := hR.rounds p.1 (List.mem_map_of_mem (List.mem_cons_of_mem _ hp))
    by_cases hsp : s ∈ p.1.2.2.1.pool.dom
    · obtain ⟨σ₁', h1, h2, h3, h4⟩ :=
        proof_mft_here hW hRp hR.sound hS' hz hFu hsu hdu hsp (hnoret p hp)
      refine ⟨(p.1.1, (p.1.2.1 ∪ N' ∪ supp (𝔸 := 𝔸) z.1, σ₁', p.1.2.2.2)), h1,
        ⟨rfl, fun _ => ⟨B, N', z, h3, h4, ?_, rfl, rfl⟩, fun h => absurd hsp h⟩, fun h => absurd hsp h, fun _ => rfl, fun _ => ⟨N', h4⟩⟩
      rw [h2]
      exact hdu
    · obtain ⟨e'', h1, h2, σ₂'', g₁'', l, l₀', σ₁'', he'', hF₁, hl₁, hb, hside₁, hm₁, -, hd₁'⟩ :=
        sfr_later hW hRp hR.sound hS' hz hFu hsu hdu hsp
      subst he''
      exact ⟨(p.1.1, (p.1.2.1 ∪ N' ∪ supp (𝔸 := 𝔸) z.1, σ₁'', (σ₂'', g₁'', p.1.2.2.2.2.2))), h1,
        ⟨rfl, fun h => absurd h hsp,
        fun _ => ⟨B, N', z, l, l₀', σ₂'', g₁'', hF₁, hl₁, hb, hside₁, hm₁, hd₁', rfl⟩⟩,
        fun _ => h2, fun h => absurd h hsp, fun h => absurd h hsp⟩)

  have hr0 : (sys M sem ((Env.liberal M sem E F).resume M sem (Tree.go c) fun x => F x.env)).Reach
      (D₁, σr, (σ₂, g₁, q₀')) (D₁ ∪ N₀ ∪ supp (𝔸 := 𝔸) z.1, σr', (σ₂', g₁', q₀')) :=
    Relation.ReflTransGen.single (Or.inr ⟨false, hmove⟩)
  have hNL : List.Forall₂ (MftR M sem E F J c t s B (Du ∪ N' ∪ supp (𝔸 := 𝔸) z.1, σu', q₀'))
      ((⟨(st, D₁, σr, σ₂, g₁, q₀'), O⟩ :: Lt : List (RdL M sem E G F c τ Jr)).map Prod.fst)
      ((st, D₁ ∪ N₀ ∪ supp (𝔸 := 𝔸) z.1, σr', σ₂', g₁', q₀') :: L') :=
    .cons ⟨⟨hR₀.start, hR₀.sup, hR₀.fits, hR₀.reach.trans hr0, hR₀.valid.reach hr0, hrel0⟩,
      ⟨rfl, fun h => absurd h hsn0, fun _ => ⟨B, N₀, z, lb, l₀, σ₂', g₁', hF, hl, hb₀, hside, hMv,
        hd₁, rfl⟩⟩, fun _ => hMv.ids.1, fun h => absurd h hsn0, fun h => absurd h hsn0⟩ hL'

  have hall : ∀ e ∈ ((⟨(st, D₁, σr, σ₂, g₁, q₀'), O⟩ :: Lt : List (RdL M sem E G F c τ Jr)).map
      Prod.fst), ∀ r p, e.2.2.1.pool.val s ≠ some (Tree.ret r, p) := by
    intro e he r p h
    simp only [List.map_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact hsn0 (FMap.mem_dom_of_eq_some h)
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 he
      exact hnoret p' hp' r p h
  obtain ⟨L₁, hR₁, hC₁, hF₂⟩ :=
    Colours.step hW hR hC hFu hsu hdu fun e he => hall e (List.mem_of_getLast? he)
  have hdoms : List.Forall₂ (fun e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) =>
      e.2.2.1.pool.dom = e'.2.2.1.pool.dom) L₁
      ((st, D₁ ∪ N₀ ∪ supp (𝔸 := 𝔸) z.1, σr', σ₂', g₁', q₀') :: L') :=
    sfr_zip (proof_mft_f2_mem hF₂) hNL fun a _ b e hb he => by
      by_cases hsa : s ∈ a.2.2.1.pool.dom
      · obtain ⟨σ₁'', hb2, -⟩ := hb.1.2.1 hsa
        have hrb := (hR₁.rounds b hb.2).rel
        have hre := he.1.rel
        have h22 : b.2.2.2 = e.2.2.2 := by rw [hb2, he.2.2.2.1 hsa]
        ext x
        rw [sfr_pool_mem hrb x, sfr_pool_mem hre x, h22]
      · obtain ⟨σ₁'', x', l, l₀', hb2, -, hpool, -⟩ := hb.1.2.2 hsa
        rw [hb2, he.2.2.1 hsa]
        show σ₁''.pool.dom = _
        rw [hpool]

  have hlenNL := hNL.length_eq.symm
  have hidx := mfr_forall₂_idx hNL
  have hkL : k + 1 < ((⟨(st, D₁, σr, σ₂, g₁, q₀'), O⟩ :: Lt : List (RdL M sem E G F c τ Jr)).map
      Prod.fst).length := by simpa using hk
  have hkN := lt_of_lt_of_eq hkL hlenNL.symm
  have hRk := hidx (k + 1) hkL hkN
  have hLk : ((⟨(st, D₁, σr, σ₂, g₁, q₀'), O⟩ :: Lt : List (RdL M sem E G F c τ Jr)).map
      Prod.fst)[k + 1] = Lt[k].1 := by simp
  have hskL : s ∈ ((⟨(st, D₁, σr, σ₂, g₁, q₀'), O⟩ :: Lt : List (RdL M sem E G F c τ Jr)).map
      Prod.fst)[k + 1].2.2.1.pool.dom := by
    rw [hLk]
    exact hsk
  obtain ⟨Nk, hstk⟩ := hRk.2.2.2.2 hskL
  have hnsk : ∀ (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ →
      Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (pp : Part 𝔸 W Fml),
      ((⟨(st, D₁, σr, σ₂, g₁, q₀'), O⟩ :: Lt : List (RdL M sem E G F c τ Jr)).map
        Prod.fst)[k + 1].2.2.1.pool.val t ≠
        some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, pp) := fun κ pp h =>
    Set.notMem_empty _ ((hR.rounds _ (List.getElem_mem hkL)).valid.here.2.stop κ pp h)
  have htB : t ∉ B := fun h => Finset.disjoint_left.1 hdu h (Finset.mem_union_left _ hR.tid)
  have hnrk : ∀ (y : Y ⊕ A) (p : Part 𝔸 W Fml),
      ((⟨(st, D₁, σr, σ₂, g₁, q₀'), O⟩ :: Lt : List (RdL M sem E G F c τ Jr)).map
        Prod.fst)[k + 1].2.2.1.pool.val s ≠ some (Tree.ret y, p) := by
    rw [hLk]
    exact hnoret _ (List.getElem_mem hk)
  obtain ⟨hta, htu⟩ := sfr_tin hstk hsu hRk.1.rel htB hnrk hnsk htin
  refine ⟨k + 1, _, (st, D₁ ∪ N₀ ∪ supp (𝔸 := 𝔸) z.1, σr', σ₂', g₁', q₀') :: L', Nat.succ_pos _,
    hstE, ⟨hlenNL, Rounds.of_tr hW hR (Or.inl hstE) fun e he => ?_, colours_of_doms hC₁ hdoms,
      ⟨_, rfl, _, Or.inl rfl, ?_, rfl⟩, htu, ?_⟩, ⟨by simpa using hk, by simpa using hsk⟩, ?_, ?_,
    ?_⟩
  · obtain ⟨a, -, h⟩ := forall₂_exists_right hNL he
    exact h.1
  · exact Finset.union_subset_union (Finset.union_subset_union hv1 hN₀) (Finset.Subset.refl _)
  · refine mfr_empty fun a ha => ?_
    have h := frel_rest_out hrel0
    have ha' : a ∈ σ₂'.out.dom := by
      rw [show σ₂'.out.dom = σu'.out.dom from h]
      exact ha
    rw [ho] at ha'
    simp [FMap.empty] at ha'
  · intro j hj
    by_cases hjl : j < ((⟨(st, D₁, σr, σ₂, g₁, q₀'), O⟩ :: Lt : List (RdL M sem E G F c τ Jr)).map
        Prod.fst).length
    · have hjN := lt_of_lt_of_eq hjl hlenNL.symm
      rw [mfrP_lt hjN, mfrP_lt hjl]
      have hsj : s ∉ ((⟨(st, D₁, σr, σ₂, g₁, q₀'), O⟩ :: Lt : List (RdL M sem E G F c τ Jr)).map
          Prod.fst)[j].2.2.1.pool.dom := fun h =>
        Finset.disjoint_left.1 (mfr_col_apart hC j hjl (k + 1) hkL hj)
          (by rw [mfrP_lt hjl]; exact h) (by rw [mfrP_lt hkL]; exact hskL)
      rw [(hidx j hjl hjN).2.2.1 hsj]
    · have hjN := fun h => hjl (lt_of_lt_of_eq h hlenNL)
      unfold mfrP
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hjN),
        List.getElem?_eq_none (Nat.le_of_not_lt hjl)]
  · rw [mfrP_lt hkL, mfrP_lt hkN]
    exact hta.symm
  · intro i hi hi'
    have h := (hidx i (by simpa using hi) hi').2.1
    rwa [List.getElem_map] at h

end

end SSA.V7f394f5c.SC.Pool

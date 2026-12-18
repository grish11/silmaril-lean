module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KKeepMv.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KTbl.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI3
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt Rd)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (OLStartAt OwnSided RdL S4I5 S4K)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {X : Type u} [Nominal 𝔸 X]

theorem proof_i3_lib_free {L : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) L.Q] {F : L.Q → Prop}
    {x x' : LibSt 𝔸 S W Fml X L.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    (h : (SSA.SC.Pool.Env.liberal M sem L F).move x B N l acc x') : x'.free ⊆ x.free := by
  rcases h with ⟨h, -⟩ | ⟨-, hf, -⟩
  · cases h <;> exact Finset.sdiff_subset
  · rw [hf]

theorem proof_i3_goOn_free {Zr : Type u} {L : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) L.Q]
    {F : L.Q → Prop} {d : Zr → Tree (thrSigF 𝔸 Fml S).R X} {q q' : (Env.goOn M sem L F d).Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    (h : (Env.goOn M sem L F d).move q B N lb acc q') : q'.2.2.free ⊆ q.2.2.free := by
  rcases h with ⟨h, -⟩ | ⟨l₀, -, h⟩
  · cases h with
    | thr _ hb => cases hb; exact Finset.Subset.refl _
    | resume _ _ _ => exact Finset.Subset.refl _
  · cases h with
    | env hm _ _ _ => exact proof_i3_lib_free hm
    | take hm _ _ _ _ => exact proof_i3_lib_free hm

theorem proof_i3_mem_free {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q] {L L' : LibSt 𝔸 S W Fml X Q}
    {θ θ' : FinPerm 𝔸} {n : 𝔸} (hsub : L'.free ⊆ L.free) (hn : θ' n ∈ (θ' • L').free) :
    θ n ∈ (θ • L).free := by
  change θ' n ∈ L'.free.map θ'.toEmbedding at hn
  change θ n ∈ L.free.map θ.toEmbedding
  rw [FinPerm.mem_map, FinPerm.inv_apply_self] at hn ⊢
  exact hsub hn

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_i3_free {t : 𝔸} {kd : S4K 𝔸} {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (hf : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l)
    (hf' : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ' pre' gh' x' r' l')
    (hst : StTrK M sem E G Rs F c t kd θ pre x r l θ' pre' x' r' l') (n : 𝔸)
    (hn : θ' n ∈ x'.env.free) : θ n ∈ x.env.free := by
  have e1 := hf.env
  have e2 := hf'.env
  rcases hst with ⟨-, hθ, -, hx, -, -⟩ | ⟨-, hsr, -, -, -, -, -⟩ |
      ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, hr, hr', -, hmv, -⟩
  · rw [hθ, hx] at hn
    exact hn
  · have hq : r'.2.2 = r.2.2 := by cases hsr; rfl
    rw [e2, hq] at hn
    rw [e1]
    exact proof_i3_mem_free (Finset.Subset.refl _) hn
  · rw [hr'] at e2
    rw [hr] at e1
    rw [e2] at hn
    rw [e1]
    exact proof_i3_mem_free (proof_i3_goOn_free hmv) hn

theorem proof_i3_fix {t : 𝔸} {e : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {O : OLRd M sem E G F c τ Jr} {n : 𝔸} (hO : OLOk M sem own G F c τ Jr t e O)
    (hN : NotGiven M sem G F c c' τ Jr t e O (O.θ n)) : O.θ n = n := by
  obtain ⟨_, _, _, _, _, _, hD, _⟩ := hN
  exact O.θ.injective (hO.fixD _ hD)

theorem proof_i3_carry {t : 𝔸} {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {O O' : OLRd M sem E G F c τ Jr} {n : 𝔸} (hO : OLOk M sem own G F c τ Jr t e O)
    (hO' : OLOk M sem own G F c τ Jr t e' O')
    (hN : NotGiven M sem G F c c' τ Jr t e O (O.θ n))
    (hK : NotGiven M sem G F c c' τ Jr t e O n → NotGiven M sem G F c c' τ Jr t e' O' n) :
    NotGiven M sem G F c c' τ Jr t e' O' (O'.θ n) := by
  have h1 : O.θ n = n := proof_i3_fix hO hN
  rw [h1] at hN
  have h2 := hK hN
  have hD : n ∈ e'.1.D := by
    obtain ⟨_, _, _, _, _, _, hD, _⟩ := h2
    exact hD
  rw [hO'.fixD n hD]
  exact h2

theorem proof_i3_side_lk {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {σr : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {Ls : List (RdL M sem E G F c τ Jr)}
    (h5 : S4I5 M sem E G F Jr c τ θ pre x x.env.free σr Ls)
    (h6 : OwnSided M sem E G F Jr c τ θ pre x Ls.tail) {ℓ k : 𝔸}
    {en : Fml × LockE (Part 𝔸 W Fml)} (he : σr.lk.val ℓ = some en)
    (hk : k ∈ supp (𝔸 := 𝔸) en.2.part) (hf : θ k ∈ x.env.free) :
    ∃ p ∈ Ls, (SSA.V76b54c82.SC.Pool.OLRd.SideLk p.2) ℓ := by
  rcases h5.1 ℓ k en he hk hf with ⟨p, hp, hs⟩ | ⟨ℓ₀, hd, hb, hfr⟩
  · exact ⟨p, List.mem_of_mem_head? hp, hs⟩
  · obtain ⟨p, hp, hs⟩ := h6.1 ℓ₀ hd hfr
    rw [hb, FinPerm.inv_apply_self] at hs
    exact ⟨p, List.mem_of_mem_tail hp, hs⟩

theorem proof_i3_side_th {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {σr : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {Ls : List (RdL M sem E G F c τ Jr)}
    (h5 : S4I5 M sem E G F Jr c τ θ pre x x.env.free σr Ls)
    (h6 : OwnSided M sem E G F Jr c τ θ pre x Ls.tail) {a k : 𝔸}
    {en : Fml × ThrE (Part 𝔸 W Fml)} (he : σr.th.val a = some en)
    (hk : k ∈ supp (𝔸 := 𝔸) en.2.part) (hf : θ k ∈ x.env.free) :
    ∃ p ∈ Ls, (SSA.V76b54c82.SC.Pool.OLRd.SideTh p.2) a := by
  rcases h5.2 a k en he hk hf with ⟨p, hp, hs⟩ | ⟨a₀, Q', p₀, hd, hb⟩
  · exact ⟨p, List.mem_of_mem_head? hp, hs⟩
  · obtain ⟨p, hp, hs⟩ := h6.2 a₀ Q' p₀ hd
    rw [hb, FinPerm.inv_apply_self] at hs
    exact ⟨p, List.mem_of_mem_tail hp, hs⟩

theorem proof_i3_last (hB : I3BeginOk M sem E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' L₀ : List (RdL M sem E G F c τ Jr)}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {p p' : RdL M sem E G F c τ Jr} {n : 𝔸} (hsd : n ∉ sd)
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r)
    (hFr' : S4Fr M sem E own G F Jr J c τ sd t ot u Ls' r')
    (hI3 : ∀ pi ∈ Ls, NotGiven M sem G F c c' τ Jr t pi.1 pi.2 (pi.2.θ n))
    (hLs : Ls = L₀ ++ [p]) (hp1 : p'.1.1 = p.1.1) (hct : OLCt own t p.2 p'.2)
    (hLs' : Ls' = L₀ ++ [p'] ∨ ∃ pn : RdL M sem E G F c τ Jr, Ls' = L₀ ++ [p', pn] ∧
      OLStartAt t pn.1.1 pn.2 ∧ OLRd.Fwd own pn.2 ∧
      ∃ (x' : A) (rp : Part 𝔸 W Fml), p.1.2.2.1.pool.val t = some (Tree.ret (Sum.inr x'), rp) ∧
        pn.1.1.x = x' ∧ pn.1.1.p = rp ∧ pn.1.1.D = u.1 ∧ pn.1.1.o = p.1.2.2.1.tok.val t) :
    ∀ pi ∈ Ls', NotGiven M sem G F c c' τ Jr t pi.1 pi.2 (pi.2.θ n) := by
  have hpm : p ∈ Ls := by rw [hLs]; simp
  have hNp := hI3 p hpm
  have hO := hFr.i1 p hpm
  have hp'm : p' ∈ Ls' := by rcases hLs' with h | ⟨pn, h, -⟩ <;> rw [h] <;> simp
  have hct' := hct
  obtain ⟨O₁, hS1, -, hTl, hC⟩ := hct'
  have hp' : NotGiven M sem G F c c' τ Jr t p'.1 p'.2 (p'.2.θ n) :=
    proof_i3_carry hO (hFr'.i1 p' hp'm) hNp fun h =>
      olNotGivenMvOk _ t p.1 p'.1 O₁ p'.2 hC hp1 n
        (olNotGivenSt_of_dark (e' := p.1) hS1 rfl (stepDark_of_tbl n hTl) h)
  have hL₀ : ∀ pi ∈ L₀, pi ∈ Ls := fun pi h => by rw [hLs]; simp [h]
  intro pi hpi
  rcases hLs' with rfl | ⟨pn, rfl, hst, hfw, x', rp, hret, hx, hrp, hD, ho⟩
  · rcases (by simpa using hpi : pi ∈ L₀ ∨ pi = p') with h | rfl
    · exact hI3 pi (hL₀ pi h)
    · exact hp'
  · rcases (by simpa using hpi : pi ∈ L₀ ∨ pi = p' ∨ pi = pn) with h | rfl | rfl
    · exact hI3 pi (hL₀ pi h)
    · exact hp'
    · have h1 : p.2.θ n = n := proof_i3_fix hO hNp
      rw [h1] at hNp
      rw [hst.θ, FinPerm.one_apply]
      exact hB H t ot u Ls _ r r' L₀ p p' pi hFr hFr' hLs rfl hp1 hct hst hfw x' rp hret hx hrp
        hD (Or.inr ho) n hsd hNp

theorem proof_s4DkI3Ok_of (hD : I3StDarkOk M sem E own G F c τ Jr)
    (hS : I3MvSideOk M sem E own G Rs F Jr J J' sd c c' τ)
    (hB : I3BeginOk M sem E own G Rs F Jr J J' sd c c' τ) :
    S4DkI3Ok M sem E own G Rs F Jr J J' sd c c' τ := by
  intro kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' ctx
  have hI3 := ctx.inv.i3
  have hFr := ctx.inv.toS4Fr
  have hT : ∀ p ∈ Ls, p.2.r.2.1.toTbl = r.2.1.toTbl :=
    s4TblOk sem M E own G F Jr J sd c τ t ot u Ls r hFr
  have hT' : ∀ p ∈ Ls', p.2.r.2.1.toTbl = r'.2.1.toTbl :=
    s4TblOk sem M E own G F Jr J sd c τ t ot u' Ls' r' ctx.fr'
  intro pi hpi n hn
  have hn0 : θ n ∈ x.env.free := proof_i3_free ctx.fwd ctx.fwd' ctx.st n hn
  have hI3n : ∀ pi ∈ Ls, NotGiven M sem G F c c' τ Jr t pi.1 pi.2 (pi.2.θ n) :=
    fun pi h => hI3 pi h n hn0

  have hsd : n ∉ sd := fun h => by
    have hG : n ∈ G := hFr.sdG h
    have hfix : θ n = n := ctx.fwd.fixG n hG
    rw [hfix] at hn0
    exact Finset.disjoint_left.1 ctx.fwd.gFree hG hn0
  cases kd with
  | ret =>
    obtain ⟨-, rfl⟩ := ctx.el
    exact hI3n pi hpi
  | thr s n₀ =>
    obtain ⟨-, -, hlen, -, hall⟩ := ctx.el
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 hpi
    have hi : i < Ls.length := by rw [← hlen]; exact hi'
    obtain ⟨hst, hR, hS0, hE⟩ := hall i hi hi'
    have hNG := hI3n _ (List.getElem_mem hi)
    have hO := ctx.inv.i1 _ (List.getElem_mem hi)
    have hO' := ctx.fr'.i1 _ (List.getElem_mem hi')
    refine proof_i3_carry hO hO' hNG ?_
    rcases lt_trichotomy i n₀ with hlt | heq | hgt
    · exact olNotGivenMvOk _ t _ _ _ _ (hR hlt) hst n
    · have hlink := hS0 heq
      refine olNotGivenSt_of_dark hlink hst ?_
      have h1 : Ls[i].2.θ n = n := proof_i3_fix hO hNG
      have h1' : Ls[i].2.θ⁻¹ n = n := by
        have := FinPerm.inv_apply_self (Ls[i].2.θ) n
        rwa [h1] at this

      have hmv : ∀ (j : ℕ) (hj : j < Ls.length) (hj' : j < Ls'.length), j ≠ i →
          ∃ K, OLMv own K Ls[j].2 Ls'[j].2 := by
        intro j hj hj' hji
        rcases lt_trichotomy j n₀ with h | h | h
        · exact ⟨_, (hall j hj hj').2.1 h⟩
        · exact absurd (h.trans heq.symm) hji
        · exact ⟨_, (hall j hj hj').2.2.2 h⟩
      apply hD t s _ _ _ hlink hO
      · intro ℓ en he he' hk
        rw [h1'] at hk
        by_contra hns
        have hr0 : r.2.1.lk.val ℓ = some en := by
          rw [← hT _ (List.getElem_mem hi)]
          exact he
        obtain ⟨pj, hpj, hside⟩ := proof_i3_side_lk ctx.inv.i5 ctx.inv.i6k hr0 hk hn0
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hpj
        have hj' : j < Ls'.length := by rw [hlen]; exact hj
        by_cases hji : j = i
        · subst hji
          exact hns hside
        · obtain ⟨K, hK⟩ := hmv j hj hj' hji
          refine (hS ctx.hyp t ot u Ls r hFr _ (List.getElem_mem hj) K _ hK n
            (hI3n _ (List.getElem_mem hj))).1 ℓ en ?_ ?_ hk hside
          · rw [hT _ (List.getElem_mem hj)]
            exact hr0
          · rw [hT' _ (List.getElem_mem hj'), ← hT' _ (List.getElem_mem hi')]
            exact he'
      · intro a en he he' hk
        rw [h1'] at hk
        by_contra hns
        have hr0 : r.2.1.th.val a = some en := by
          rw [← hT _ (List.getElem_mem hi)]
          exact he
        obtain ⟨pj, hpj, hside⟩ := proof_i3_side_th ctx.inv.i5 ctx.inv.i6k hr0 hk hn0
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hpj
        have hj' : j < Ls'.length := by rw [hlen]; exact hj
        by_cases hji : j = i
        · subst hji
          exact hns hside
        · obtain ⟨K, hK⟩ := hmv j hj hj' hji
          refine (hS ctx.hyp t ot u Ls r hFr _ (List.getElem_mem hj) K _ hK n
            (hI3n _ (List.getElem_mem hj))).2 a en ?_ ?_ hk hside
          · rw [hT _ (List.getElem_mem hj)]
            exact hr0
          · rw [hT' _ (List.getElem_mem hj'), ← hT' _ (List.getElem_mem hi')]
            exact he'
    · exact olNotGivenMvOk _ t _ _ _ _ (hE hgt) hst n
  | env =>
    obtain ⟨-, hlen, hall⟩ := ctx.el
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 hpi
    have hi : i < Ls.length := by rw [← hlen]; exact hi'
    obtain ⟨hst, hE⟩ := hall i hi hi'
    exact proof_i3_carry (ctx.inv.i1 _ (List.getElem_mem hi)) (ctx.fr'.i1 _ (List.getElem_mem hi'))
      (hI3n _ (List.getElem_mem hi)) (olNotGivenMvOk _ t _ _ _ _ hE hst n)
  | cont =>
    obtain ⟨hu, p, p', hLs, hp1, hct, hLs'⟩ := ctx.el
    have hFr' := ctx.fr'
    rw [hu] at hFr'
    exact proof_i3_last (L₀ := []) hB ctx.hyp hsd hFr hFr' hI3n hLs hp1 hct hLs' pi hpi
  | begin =>
    obtain ⟨hu, L₀, p, p', -, hLs, hp1, hct, hLs'⟩ := ctx.el
    have hFr' := ctx.fr'
    rw [hu] at hFr'
    exact proof_i3_last hB ctx.hyp hsd hFr hFr' hI3n hLs hp1 hct hLs' pi hpi

end

end SSA.V7f394f5c.SC.Pool

module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFr.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KRdOpq.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRetC.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveFrCont
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LibSt Rd RoundAt Rounds)
open _root_.SSA.V76b54c82.SC.Pool (RdL contDetOk opq_move resume_move_cont_shape)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OpaqueRd roundF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W}

theorem proof_mfc_empty {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type u} {m : FMap 𝔸 β} (h : m.dom = ∅) : m = FMap.empty :=
  FMap.ext_val (funext fun a => FMap.val_eq_none (by rw [h]; exact Finset.notMem_empty a))

theorem proof_mfc_estep {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
    {X Q : Type u} {part : Q → Part 𝔸 W Fml}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EStep M sem part a b) :
    ∃ (s : 𝔸) (B N : Finset 𝔸) (z : Part 𝔸 W Fml), FitsAt sem a.2.1 (part a.2.2) z ∧
      Step M sem a.2.1 (part a.2.2) s B N b.2.1 ∧ Disjoint B (a.1 ∪ supp (𝔸 := 𝔸) z.1) ∧
      b.1 = a.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧ b.2.2 = a.2.2 := by
  cases h with
  | mk hF hs hd => exact ⟨_, _, _, _, hF, hs, hd, rfl, rfl⟩

theorem proof_mfc_emove {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {X Q : Type u} {part : Q → Part 𝔸 W Fml}
    {mv : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Q → Prop}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EMove sem part mv a b) :
    ∃ (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml X) (z : Part 𝔸 W Fml),
      FitsAt sem a.2.1 (part a.2.2) z ∧ mv a.2.2 B N lb b.2.2 ∧
      Move sem a.2.1 (part a.2.2) lb b.2.1 (part b.2.2) ∧ Fits sem b.2.1 (part b.2.2) ∧
      Disjoint B (a.1 ∪ supp (𝔸 := 𝔸) z.1) ∧ b.1 = a.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1 := by
  cases h with
  | mk hF hm hmv hfit hd => exact ⟨_, _, _, _, hF, hm, hmv, hfit, hd, rfl⟩

theorem proof_mfc_b_move {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
    {Z : Type u} [Nominal 𝔸 Z] {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {F₀ : E₀.Q → Prop}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : (W3r M sem E₀ d).b a b) : (sys M sem (E₀.resume M sem d F₀)).move a false b := by
  cases h with
  | mk hF hm hmv hfit hd =>
    exact EMove.mk (part := (E₀.resume M sem d F₀).part) hF
      (Or.inl ⟨hm, fun h => (Bool.false_ne_true h).elim⟩) hmv hfit hd

theorem proof_mfc_ret {X : Type u} [Nominal 𝔸 X] {E₀ : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E₀.Q]
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸}
    {w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E₀.Q} (hv : Valid M sem E₀ Post Sp t w)
    (ho : w.2.1.out = FMap.empty) {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {σ' : Cfg 𝔸 S W Fml X} (hs : Step M sem w.2.1 g s B N σ') (ho' : σ'.out ≠ FMap.empty) :
    s = t ∧ ∃ (x : X) (p : Part 𝔸 W Fml), w.2.1.pool.val t = some (Tree.ret x, p) ∧
      σ' = (w.2.1.dropThr t).putOut t x p := by
  obtain ⟨D, σ, q⟩ := w
  by_cases hr : ∃ x p, σ.pool.val s = some (Tree.ret x, p)
  · obtain ⟨x, p, hxp⟩ := hr
    obtain rfl := hv.ret_id hxp
    exact ⟨rfl, x, p, hxp, ((SSA.SC.Pool.Step.eq_ret hs) hxp).2⟩
  · exact (ho' ((hs.out_eq fun x p h => hr ⟨x, p, h⟩).trans ho)).elim

theorem proof_mfc_frel_tok {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {Z : Type u} {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z} {p : Part 𝔸 W Fml}
    (hs : v.2.1.pool.val t = some (c, p)) : v.2.2.1.tok.val t = none := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨ρ₁, hP, hJ, -⟩ := h
  cases hJ with
  | mk hsp _ _ _ _ =>
    obtain ⟨c', hρ, -⟩ := hP.thr hs
    exact hsp.tokR t (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hρ))

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

theorem proof_mfc_opq_step {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q]
    {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {e e' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hO : OpaqueRd M sem F c e r)
    (hs : (sys M sem (Env.goOn M sem E F (Tree.go c))).step e e') :
    ∃ (s : 𝔸) (B N : Finset 𝔸) (z : Part 𝔸 W Fml),
      Step M sem e.2.1 e.2.2.2.1 s B N e'.2.1 ∧
      (sys M sem (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F)
        (Tree.go c))).step r (r.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, e'.2.1, r.2.2) ∧
      FitsAt sem r.2.1 r.2.2.2.1 z ∧ Step M sem r.2.1 r.2.2.2.1 s B N e'.2.1 ∧
      Disjoint B (r.1 ∪ supp (𝔸 := 𝔸) z.1) ∧
      OpaqueRd M sem F c e' (r.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, e'.2.1, r.2.2) := by
  obtain ⟨ρ, B, gB, hsp, hbj, hsub, hpool, hrest⟩ := hO
  obtain ⟨rD, rσ, rq⟩ := r
  cases hs with
  | @mk D σ σ' q s B₀ N z hF hst hd =>
    obtain ⟨ρ₀, g, o⟩ := q
    simp only at hsub hpool hrest hsp hbj
    subst hpool hrest
    have hd' : Disjoint B₀ (rD ∪ supp z.1) :=
      Finset.disjoint_of_subset_right
        (Finset.union_subset_union hsub (Finset.Subset.refl _)) hd
    exact ⟨s, B₀, N, z, hst, EStep.mk hF hst hd', hF, hst, hd', ρ, B, gB, hsp, hbj,
      Finset.union_subset_union (Finset.union_subset_union hsub (Finset.Subset.refl _))
        (Finset.Subset.refl _), rfl, rfl⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_mfc_fr_fin {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q} {p : RdL M sem E G F c τ Jr}
    {rs₀ rs : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u [p] rs₀)
    {e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (he1 : e'.1 = p.1.1)
    (hRd : RoundAt M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t e'.1 u e'.2)
    (hpool : e'.2.2.1.pool = p.1.2.2.1.pool.erase t)
    {y : Y} {g : Part 𝔸 W Fml} (hut : u.2.1.pool.val t = some (Tree.ret y, g))
    (hD : e'.2.1 ⊆ rs.1) (hrs : rs.2 = e'.2.2)
    (hrest : ∀ s, s ∈ r'.2.2.1.pool.dom ↔ s = t) :
    MFFr M sem E own G F Jr J c τ sd t ot u [(e', r')] rs := by
  intro Ls' hmap hok
  rcases Ls' with _ | ⟨⟨a1, aO⟩, _ | ⟨b, L⟩⟩
  · simp at hmap
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    have htn : t ∉ a1.2.2.1.pool.dom := by
      rw [hpool, FMap.dom_erase]
      exact Finset.notMem_erase t _
    refine ⟨hFr.sdG, ⟨hFr.rounds.base, hFr.rounds.known, hFr.rounds.sound, hFr.rounds.tid,
      hFr.rounds.tok, fun e he => ?_⟩, ⟨fun e he => ?_, List.pairwise_singleton _ _,
      fun s hs => ?_⟩, ⟨(a1, aO), by simp, a1.2, Or.inl rfl, hD, hrs⟩, hok, ?_, hFr.tin, ?_⟩
    · obtain rfl : e = a1 := List.mem_singleton.1 he
      exact hRd
    · simp at he
    · rcases hFr.colours.cover s hs with ⟨e, he, hse⟩ | h
      · obtain rfl : e = p.1 := List.mem_singleton.1 he
        by_cases hst : s = t
        · subst hst
          exact Or.inr ⟨rfl, y, g, hut⟩
        · refine Or.inl ⟨a1, List.mem_singleton_self _, ?_⟩
          rw [hpool, FMap.dom_erase]
          exact Finset.mem_erase.2 ⟨hst, hse⟩
      · exact Or.inr h
    · intro L₁ L₂ p' hL s
      rcases L₁ with _ | ⟨x, L₁⟩
      · simp only [List.nil_append, List.cons.injEq] at hL
        obtain ⟨rfl, rfl⟩ := hL
        rw [hrest]
        constructor
        · rintro rfl
          refine Or.inr ⟨rfl, hFr.tin, fun p'' hp'' => ?_⟩
          rw [List.mem_singleton] at hp''
          subst hp''
          exact htn
        · rintro (⟨p'', hp'', -⟩ | ⟨rfl, -⟩)
          · exact (List.not_mem_nil hp'').elim
          · rfl
      · simp at hL
    · intro p'' hp''
      rw [List.mem_singleton] at hp''
      subst hp''
      obtain ⟨h1, h2, h3⟩ := hFr.startJ p (List.mem_singleton_self p)
      rw [← he1] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
  · simp at hmap

theorem proof_mfc_fr_snoc {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q} {p : RdL M sem E G F c τ Jr}
    {rs₀ rs : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u [p] rs₀)
    {e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (he1 : e'.1 = p.1.1)
    (hRd : RoundAt M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t e'.1 u e'.2)
    (hpool : e'.2.2.1.pool = p.1.2.2.1.pool.erase t)
    (hD : e'.2.1 ⊆ rs.1) (hrs : rs.2 = e'.2.2)
    (hrest : ∀ s, s ∈ r'.2.2.1.pool.dom ↔ s = t)
    {pn : RdL M sem E G F c τ Jr}
    (hRn : Rounds M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t ot G u ([p].map Prod.fst ++ [pn.1]))
    (hpn : pn.1.2.2.1.pool.dom = {t}) (hpn0 : pn.2.r.2.2.1.pool = FMap.empty)
    (hJn : G ⊆ pn.1.1.D ∧
      Supports (↑pn.1.1.D : Set 𝔸) (Tree.ret pn.1.1.x : Tree (thrSigF 𝔸 Fml S).R A) ∧
      (pn.1.1.x, pn.1.1.p) ∈ J pn.1.1.D) :
    MFFr M sem E own G F Jr J c τ sd t ot u [(e', r'), (pn.1, pn.2.r)] rs := by
  intro Ls' hmap hok
  rcases Ls' with _ | ⟨⟨a1, aO⟩, _ | ⟨⟨b1, bO⟩, _ | ⟨b', L⟩⟩⟩
  · simp at hmap
  · simp at hmap
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hmap
    obtain ⟨⟨rfl, rfl⟩, rfl, hb⟩ := hmap
    have htn : t ∉ a1.2.2.1.pool.dom := by
      rw [hpool, FMap.dom_erase]
      exact Finset.notMem_erase t _
    have htp : t ∈ pn.1.2.2.1.pool.dom := by
      rw [hpn]
      exact Finset.mem_singleton_self t
    refine ⟨hFr.sdG, ⟨hRn.base, hRn.known, hRn.sound, hRn.tid, hRn.tok, fun e he => ?_⟩,
      ⟨fun e he => ?_, ?_, fun s hs => ?_⟩, ⟨(a1, aO), by simp, a1.2, Or.inl rfl, hD, hrs⟩,
      hok, ?_, hFr.tin, ?_⟩
    · obtain rfl | he := List.mem_cons.1 he
      · exact hRd
      · obtain rfl := List.mem_singleton.1 he
        exact hRn.rounds _ (List.mem_append_right _ (List.mem_singleton_self _))
    · have he' : e ∈ [a1] := he
      obtain rfl : e = a1 := List.mem_singleton.1 he'
      exact htn
    · refine List.pairwise_pair.2 ?_
      rw [hpool, FMap.dom_erase, hpn]
      exact Finset.disjoint_singleton_right.2 (Finset.notMem_erase t _)
    · rcases hFr.colours.cover s hs with ⟨e, he, hse⟩ | ⟨rfl, -⟩
      · obtain rfl : e = p.1 := List.mem_singleton.1 he
        by_cases hst : s = t
        · subst hst
          exact Or.inl ⟨pn.1, by simp, htp⟩
        · refine Or.inl ⟨a1, by simp, ?_⟩
          rw [hpool, FMap.dom_erase]
          exact Finset.mem_erase.2 ⟨hst, hse⟩
      · exact Or.inl ⟨pn.1, by simp, htp⟩
    · intro L₁ L₂ p' hL s
      rcases L₁ with _ | ⟨x, _ | ⟨x', L₁⟩⟩
      · simp only [List.nil_append, List.cons.injEq] at hL
        obtain ⟨rfl, rfl⟩ := hL
        rw [hrest]
        constructor
        · rintro rfl
          exact Or.inl ⟨(pn.1, bO), List.mem_singleton_self _, htp⟩
        · rintro (⟨p'', hp'', hs⟩ | ⟨rfl, -⟩)
          · rw [List.mem_singleton] at hp''
            subst hp''
            change s ∈ pn.1.2.2.1.pool.dom at hs
            rw [hpn] at hs
            exact Finset.mem_singleton.1 hs
          · rfl
      · simp only [List.singleton_append, List.cons.injEq] at hL
        obtain ⟨-, rfl, rfl⟩ := hL
        rw [hb, hpn0]
        simp only [FMap.dom_empty, Finset.notMem_empty, false_iff]
        rintro (⟨p'', hp'', -⟩ | ⟨-, -, h⟩)
        · exact List.not_mem_nil hp''
        · exact h (pn.1, bO) (by simp) htp
      · simp at hL
    · intro p'' hp''
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp''
      rcases hp'' with rfl | rfl
      · obtain ⟨h1, h2, h3⟩ := hFr.startJ p (List.mem_singleton_self p)
        rw [← he1] at h1 h2 h3
        exact ⟨h1, h2, h3⟩
      · exact hJn
  · simp at hmap

theorem proof_mfContRealOk : MFContRealOk sem M E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls₁ D σr σr' q q' B N lb z acc hFr hF hmv hMv hfit hd hJ ho hkp ho' hc
  obtain ⟨s, zz, pp, o, rfl⟩ := hc
  obtain ⟨hos, -, -, hσr'⟩ := hMv.cont_inv
  obtain ⟨p, hp, v, hv, hvD, hrv⟩ := hFr.head
  have hpL : p ∈ Ls₁ := List.mem_of_mem_head? hp
  have hR := hFr.rounds.rounds p.1 (List.mem_map_of_mem hpL)
  have hno := frel_out_none hR.rel
  have hσv : σr = v.2.1 := congrArg Prod.fst hrv
  have hqv : q = v.2.2 := congrArg Prod.snd hrv
  rcases hv with rfl | ⟨htl, hne, hst⟩
  · rw [hσv, hno s] at hos
    cases hos

  have hL : Ls₁ = [p] := by
    cases Ls₁ with
    | nil => simp at hp
    | cons a l =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
      simp only [List.tail_cons] at htl
      rw [hp, htl]
  subst hL
  have hwout : p.1.2.2.1.out = FMap.empty := FMap.ext_val (funext hno)
  obtain ⟨s₀, B₀, N₀, z₀, -, hst₀, -, hv1, hv22⟩ := proof_mfc_estep hst
  have hne' : v.2.1.out ≠ FMap.empty := by
    rw [← hσv]
    exact hne

  obtain ⟨-, x, g, hpt, hσ1⟩ := proof_mfc_ret hR.valid hwout hst₀ hne'
  rw [hσ1] at hσv
  rw [hv22] at hqv
  subst hσv hqv
  obtain ⟨g₁', ha, hb, hRd, hut⟩ := hR.ret_cont hFr.rounds.known hFr.rounds.tid hpt
  have hO := (hFr.i1 p (List.mem_singleton_self p)).real
  obtain ⟨-, -, -, -, -, -, hpool0, -⟩ := id hO

  have hstep₁ : (sys M sem (Env.goOn M sem E F (Tree.go c))).step p.1.2
      (p.1.2.1, (p.1.2.2.1.dropThr t).putOut t x g, p.1.2.2.2) := ha
  obtain ⟨s₁, B₁, N₁, z₁, hstR, hstO, hF₁, hSt₁, hd₁, hO₁⟩ := proof_mfc_opq_step hO hstep₁
  obtain ⟨hs₁, -⟩ := proof_mfc_ret hR.valid hwout hstR hne
  rw [hs₁] at hSt₁
  have htw : t ∈ p.1.2.2.1.pool.dom := FMap.mem_dom_of_eq_some hpt
  have hρ0 : p.2.r.2.2.1.pool = FMap.empty := by
    apply proof_mfc_empty
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    rcases (hFr.later [] [] p rfl a).1 ha with ⟨p', hp', -⟩ | ⟨-, -, hn⟩
    · exact List.not_mem_nil hp'
    · exact hn p (List.mem_singleton_self p) htw
  have htbl : ((p.1.2.2.1.dropThr t).putOut t x g).toTbl = p.2.r.2.1.toTbl := by
    rw [hpool0]
    rfl

  have hbm := proof_mfc_b_move (F₀ := fun x : LibSt 𝔸 S W Fml Y E.Q => F x.env) hb
  have hb' := H.fwd.back
  have hNl : (Env.liberal M sem E F).Named G :=
    Env.Named.liberal hb'.w1 hb'.pers hb'.equiv hb'.noInv hb'.semEq hb'.named H.fwd.fEq
  obtain ⟨-, hg₁, hpo, htk, -⟩ := s4RdOpqOk t ot u [p] _ hFr p (List.mem_singleton_self p)
  have htok0 : p.1.2.2.2.1.tok.val t = none := proof_mfc_frel_tok hR.rel hpt
  have hdom : ((p.1.2.2.1.dropThr t).putOut t x g).out.dom = {t} := by
    show (p.1.2.2.1.out.insert t (x, g)).dom = {t}
    rw [FMap.dom_insert, hwout]
    simp
  have hres : ∀ a ∈ ((p.1.2.2.1.dropThr t).putOut t x g).out.dom,
      p.1.2.2.2.1.tok.val a = none := by
    intro a ha
    rw [hdom] at ha
    rw [Finset.mem_singleton.1 ha]
    exact htok0
  obtain ⟨r', hmO, hO'⟩ := opq_move hb'.w1 hNl hO₁ hg₁ hpo htk hres hbm

  have hmvR : (sys M sem (Env.goOn M sem E F (Tree.go c))).move
      (D, (p.1.2.2.1.dropThr t).putOut t x g, p.1.2.2.2) acc
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') := EMove.mk hF hmv hMv hfit hd
  have hs_t : s = t := by
    have hsm : s ∈ ((p.1.2.2.1.dropThr t).putOut t x g).out.dom := FMap.mem_dom_of_eq_some hos
    rw [hdom] at hsm
    exact Finset.mem_singleton.1 hsm
  have hσr'o : σr'.out = FMap.empty := by
    rw [hσr']
    apply proof_mfc_empty
    show (((p.1.2.2.1.dropThr t).putOut t x g).out.erase s).dom = ∅
    rw [FMap.dom_erase, hdom, hs_t]
    simp
  have hv'o : ((p.1.2.2.1.dropThr t).dropTok t).out = FMap.empty := hwout
  have hcd := contDetOk M sem Y (Y ⊕ A) (Env.liberal M sem E F) (Tree.go c)
    (fun x : LibSt 𝔸 S W Fml Y E.Q => F x.env) t _ _ _ D
    false acc hdom hbm hmvR hv'o hσr'o
  have hq1 : (p.1.2.2.2.1.setThr t (Tree.go c x) g).putTok t (p.1.2.2.1.tok.val t) = q'.1 :=
    congrArg (fun y => y.2.1) hcd

  obtain ⟨B₂, N₂, lb₂, z₂, hF₂, hmv₂, hMv₂, hfit₂, hd₂, hr'1⟩ := proof_mfc_emove hmO
  obtain ⟨ρ', B', gB', hsp', -, -, hpool', hrest'⟩ := id hO'
  have hr'o : r'.2.1.out = FMap.empty := by
    rw [hpool']
    exact hv'o
  have hK : ∃ (zz : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml), lb₂ = .cont t zz p o := by
    by_cases hK : ∃ (s : 𝔸) (zz : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml),
        lb₂ = .cont s zz p o
    · obtain ⟨s₂, zz₂, p₂', o₂, rfl⟩ := hK
      obtain ⟨hos₂, -⟩ := hMv₂.cont_inv
      have hsm : s₂ ∈ ((p.1.2.2.1.dropThr t).putOut t x g).out.dom :=
        FMap.mem_dom_of_eq_some hos₂
      rw [hdom] at hsm
      rw [Finset.mem_singleton.1 hsm]
      exact ⟨zz₂, p₂', o₂, rfl⟩
    · have h1 := hMv₂.out_eq fun s zz p o h => hK ⟨s, zz, p, o, h⟩
      rw [hr'o] at h1
      exact (hne h1.symm).elim
  have hq'o : r'.2.2.1.out = FMap.empty := by
    rw [hrest']
    show ρ'.out = FMap.empty
    have h2 : ρ'.out.dom ⊆ q'.1.out.dom := by
      have h3 := hsp'.out_sub_left
      rw [← hq1]
      exact h3
    rw [ho] at h2
    exact proof_mfc_empty (Finset.subset_empty.1 h2)
  obtain ⟨x₂, p₂, g₂, -, -, hr'2⟩ := resume_move_cont_shape hdom hmO hr'o
  have hrestT : ∀ a, a ∈ r'.2.2.1.pool.dom ↔ a = t := by
    intro a
    rw [hr'2]
    show a ∈ (p.2.r.2.2.1.pool.insert t _).dom ↔ a = t
    rw [FMap.dom_insert, hρ0]
    simp
  have hD' : p.1.2.1 ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 := fun a ha =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (hvD (by
      rw [hv1]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ ha))))
  refine ⟨⟨zz, pp, o, by rw [hs_t]⟩, p, rfl,
    (p.1.1, (p.1.2.1, (p.1.2.2.1.dropThr t).putOut t x g, p.1.2.2.2)),
    (p.1.1, (p.1.2.1, (p.1.2.2.1.dropThr t).dropTok t,
      ((p.1.2.2.2.1.setThr t (Tree.go c x) g).putTok t (p.1.2.2.1.tok.val t), g₁',
        p.1.2.2.2.2.2))),
    (p.2.r.1 ∪ N₁ ∪ supp (𝔸 := 𝔸) z₁.1, (p.1.2.2.1.dropThr t).putOut t x g, p.2.r.2.2), r',
    ⟨rfl, hstO, ⟨B₁, N₁, z₁, hF₁, hSt₁, hd₁, rfl, rfl⟩, hO₁, fun h => absurd hρ0 h⟩, htbl,
    ⟨rfl, _, _, _, _, _, B₂, N₂, lb₂, z₂, false, rfl, Prod.ext hr'1 rfl, hF₂, hmv₂, hMv₂,
      hfit₂, hd₂, hK, hO', hJ, hq'o, fun h => absurd hρ0 h, fun _ => hr'o⟩, ?_⟩
  cases x with
  | inl y => exact Or.inl (proof_mfc_fr_fin hFr rfl hRd rfl hut hD' hcd.symm hrestT)
  | inr x' =>
    refine Or.inr ⟨x', g, hpt, fun pn hRn hx hpp hDn h12 hOS => ?_⟩
    obtain ⟨-, -, hmid, hsup⟩ := hR.ret hFr.rounds.known hpt
    have hpn : pn.1.2.2.1.pool.dom = {t} := by
      rw [h12]
      exact FMap.dom_single _ _
    have hpn0 : pn.2.r.2.2.1.pool = FMap.empty := by
      rw [hOS.real]
    refine proof_mfc_fr_snoc (r' := r') (e' := (p.1.1, (p.1.2.1, (p.1.2.2.1.dropThr t).dropTok t,
      ((p.1.2.2.2.1.setThr t (Tree.go c (Sum.inr x')) g).putTok t (p.1.2.2.1.tok.val t), g₁',
        p.1.2.2.2.2.2)))) hFr rfl hRd rfl hD' hcd.symm hrestT hRn hpn hpn0 ⟨?_, ?_, ?_⟩
    · rw [hDn]
      exact hFr.rounds.base
    · rw [hDn, hx]
      intro π hπ
      rw [Tree.smul_ret, hsup π hπ]
    · rw [hDn, hx, hpp]
      exact hmid

end

end SSA.V7f394f5c.SC.Pool

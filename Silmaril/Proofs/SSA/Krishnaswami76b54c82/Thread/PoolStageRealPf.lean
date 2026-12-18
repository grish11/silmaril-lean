module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageBackPf.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFwd.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageRealPf
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt tk)
open _root_.SSA.V2cf150ea.SC.Pool (ValidRuns.rounds)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
private theorem srp_part_one {X X' : Type u} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {c' : Tree (thrSigF 𝔸 Fml S).R X'} {p g g' : Part 𝔸 W Fml}
    {o : Option Fml} (i : Slot 𝔸) (hi : i ≠ .env) :
    (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).part g i =
      (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X').part g' i := by
  cases i with
  | thr a =>
    by_cases ha : a = t
    · subst ha
      simp [Cfg.part, Cfg.one]
    · simp [Cfg.part, Cfg.one, FMap.val_single_of_ne ha]
  | env => exact absurd rfl hi
  | _ => rfl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
private theorem srp_fits_one {X X' : Type u} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {c' : Tree (thrSigF 𝔸 Fml S).R X'} {p g : Part 𝔸 W Fml}
    {o : Option Fml} (h : Fits sem (Cfg.one T t c p o) g) :
    Fits sem (Cfg.one T t c' p o) g := by
  obtain ⟨z, h⟩ := h
  have hs : (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X').slots = (Cfg.one T t c p o).slots := rfl
  have hp : (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X').part g = (Cfg.one T t c p o).part g := by
    funext i
    by_cases hi : i = .env
    · subst hi; rfl
    · exact srp_part_one i hi
  exact ⟨z, by rw [hs, hp]; exact h.prod, h.agree, h.good, h.out⟩

private theorem srp_supports_nil {X : Type u} [Nominal 𝔸 X] (s : Set 𝔸) :
    Supports s (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml X) :=
  Cfg.supports_iff.2 ⟨Tbl.supports_iff.2 ⟨FMap.supports_empty, FMap.supports_empty⟩,
    FMap.supports_empty, FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π,
    FMap.supports_empty⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
private theorem srp_move_cont {X : Type u} [Nominal 𝔸 X] {σ σ' : Cfg 𝔸 S W Fml X}
    {g g' : Part 𝔸 W Fml} {s : 𝔸} {z : X} {r : Part 𝔸 W Fml} {tk : Option Fml}
    (h : Move sem σ g (.cont s z r tk) σ' g') :
    σ.out.val s = some (z, r) ∧ σ' = (σ.dropOut s).dropTok s := by
  generalize hl : (MvLbl.cont s z r tk : MvLbl 𝔸 W Fml X) = l at h
  cases h with
  | quiet => cases hl
  | node => cases hl
  | cont ho _ _ =>
    cases hl
    exact ⟨ho, rfl⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem srp_ne_empty {β : Type u} {m : FMap 𝔸 β} {a : 𝔸} (h : a ∈ m.dom) :
    m ≠ FMap.empty := by
  rintro rfl
  simp at h

private theorem srp_tr_reach {St : Type u} {U : Sys St} {v v' : St} (h : U.tr v v') :
    U.Reach v v' := by
  rcases h with hs | ⟨b, hm⟩
  · exact Sys.Reach.step hs
  · exact Sys.Reach.move hm

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A} {p : Part 𝔸 W Fml} {ot : Option Fml}
  {o : LibSt 𝔸 S W Fml Y E.Q} {m : ℕ}

theorem proof_srp_okRounds (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hF : LFirst M sem E F G D T t p ot o) (hm : (a, p) ∈ Machine.namesPost J₀ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hsdG : sd ⊆ G)
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hr : (sys M sem (Env.goOn M sem E F (Tree.go c))).Reach
      (D, Cfg.one T t (Tree.rounds c (m + 1) a) p ot,
        (idleRest, (Env.liberal M sem E F).part o, o)) r) :
    OkAt M sem (fun D => sumPost Set.univ (Machine.namesPost J₀ D)) (fun _ => ∅) t r.1 r.2.1 := by
  have hsdD : sd ⊆ D := hsdG.trans hF.gD
  have hV := SSA.V2cf150ea.SC.Pool.ValidRuns.rounds H.hW H.hM H.hE H.hI H.hsem H.hJ H.hcs H.hc (m + 1) hsdD ha hm
  set g := (Env.liberal M sem E F).part o with hg
  have hDo : Supports (↑D : Set 𝔸) o := hF.start.state
  have hDg : Supports (↑D : Set 𝔸) g :=
    supports_iff_supp.2 (hF.start.env.supp_part (Finset.Subset.refl _) hDo)
  have hGo : (Env.goOn M sem E F (Tree.go c)).Named D :=
    Env.Named.resume H.hW H.hM H.hE H.hI H.hsem (sd := sd) H.hcs.resume hsdD hF.start.env
      fun π hπ x h => hFeq π (fun b hb => hπ b (hF.gD hb)) x.env h
  have hfit : Fits sem (Cfg.one T t (Tree.rounds c (m + 1) a) p ot) g := srp_fits_one hF.fit
  exact hV.runs (Env.goOn M sem E F (Tree.go c)) D ((idleRest : Cfg 𝔸 S W Fml Y), g, o) t T ot
    subset_rfl
    ⟨hGo, hF.start.id, hF.start.tbl, hF.start.part, hF.start.tok,
      supports_pair (srp_supports_nil _) (supports_pair hDg hDo)⟩ hF.stop hfit r.1 r.2.1 r.2.2 hr

theorem proof_srp_okMerged (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hF : LFirst M sem E F G D T t p ot o) (hm : (a, p) ∈ Machine.namesPost J₀ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hsdG : sd ⊆ G)
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hr : (sys M sem (Env.goOn M sem E F (Tree.go c))).Reach
      (D, Cfg.one T t (Tree.rounds c (m + 1) a) p ot,
        (idleRest, (Env.liberal M sem E F).part o, o)) r) :
    ∃ u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × (Env.liberal M sem E F).Q,
      OkAt M sem (fun _ => (Set.univ : Set (Y × Part 𝔸 W Fml))) (fun _ => ∅) t u.1 u.2.1 ∧
      BRel sem (Env.liberal M sem E F) (Tree.go c) r u := by
  have hsdD : sd ⊆ D := hsdG.trans hF.gD
  have hfit : Fits sem (Cfg.one T t (Tree.bind (Tree.rounds c (m + 1) a) (Tree.go c)) p ot)
      ((Env.liberal M sem E F).part o) := srp_fits_one hF.fit
  obtain ⟨u, hu, hB⟩ := merge_reach (E := Env.liberal M sem E F) (d := Tree.go c) H.hW H.hM
    (fun x => F x.env) hF.start.id hfit hr
  rw [Tree.rounds_go] at hu hfit
  refine ⟨u, ?_, hB⟩
  exact (H.valid_dagger hsdD ha hm).runs (Env.liberal M sem E F) D o t T ot subset_rfl hF.start
    hF.stop hfit u.1 u.2.1 u.2.2 hu

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_srp_rest_out {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] {M : Machine 𝔸 S W}
    {E' : SSA.Pool.Env 𝔸 W Fml Y} {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y} {t : 𝔸}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E'.Q)}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E'.Q}
    (hok : OkAt M sem (fun _ => (Set.univ : Set (Y × Part 𝔸 W Fml))) (fun _ => ∅) t u.1 u.2.1)
    (hB : BRel sem E' d r u)
    (hst : t ∈ r.2.1.pool.dom ∨ t ∈ r.2.1.out.dom ∨ t ∈ r.2.2.1.pool.dom) :
    r.2.2.1.out = FMap.empty := by
  obtain ⟨Dr, σ, ρ, g, q⟩ := r
  obtain ⟨Du, σu, qu⟩ := u
  obtain ⟨τ₁, ρ₁, hU, hPR, hJ, -⟩ := hB
  cases hJ with
  | mk hsp _ hfit _ _ =>
    refine FMap.ext_val (funext fun s => ?_)
    cases e : ρ.out.val s with
    | none => rfl
    | some e' =>
      exfalso
      have hu := hsp.out.right e
      obtain ⟨rfl, -⟩ := hok.out s e'.1 e'.2 hu
      obtain ⟨z, hfz⟩ := hfit
      have hnp : s ∉ σu.pool.dom := fun h =>
        Finset.disjoint_left.1 hfz.out h (FMap.mem_dom_of_eq_some hu)
      have hn1 : ∀ x, ρ₁.pool.val s ≠ some x := fun x h =>
        hnp (FMap.mem_dom_of_eq_some (hsp.pool.left h))
      simp only at hst
      rcases hst with h | h | h
      · by_cases ho : s ∈ σ.out.dom
        · obtain ⟨x, p, -, -, hτ, -⟩ := hU.pend s ho
          obtain ⟨c', hc', -⟩ := hPR.thr hτ
          exact hn1 _ hc'
        · obtain ⟨y, hy⟩ := FMap.mem_dom_iff.1 h
          rw [← (hU.same s ho).1] at hy
          obtain ⟨c', hc', -⟩ := hPR.thr (p := y.2) (c := y.1) hy
          exact hn1 _ hc'
      · obtain ⟨x, p, -, -, hτ, -⟩ := hU.pend s h
        obtain ⟨c', hc', -⟩ := hPR.thr hτ
        exact hn1 _ hc'
      · obtain ⟨y, hy⟩ := FMap.mem_dom_iff.1 h
        exact hnp (FMap.mem_dom_of_eq_some (hsp.pool.right hy))

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}

theorem proof_srp_inv_tr {t : 𝔸}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F d).Q}
    (hout : ∀ s x p, r.2.1.out.val s = some (x, p) → s = t)
    (hI : t ∈ r.1 ∧ (r.2.2.1.pool ≠ FMap.empty → t ∉ r.2.1.pool.dom ∪ r.2.1.out.dom))
    (htr : (sys M sem (Env.goOn M sem E F d)).tr r r') :
    t ∈ r'.1 ∧ (r'.2.2.1.pool ≠ FMap.empty → t ∉ r'.2.1.pool.dom ∪ r'.2.1.out.dom) := by
  obtain ⟨ht, hg⟩ := hI
  have hR := srp_tr_reach htr
  have hD : r.1 ⊆ r'.1 := bk_reach_names hR
  refine ⟨hD ht, fun hne => ?_⟩
  by_cases h0 : r.2.2.1.pool = FMap.empty
  swap
  · exact (bk_reach_gone hR ht (hg h0)).2

  obtain ⟨Dr, σ, ρ, g, q⟩ := r
  simp only at h0 hout ht
  rcases htr with hs | ⟨b, hm⟩
  · cases hs with
    | mk _ _ _ => exact absurd h0 hne
  · cases hm with
    | @mk _ _ σ' _ q' B N l z hF hmv hMv hfit hd =>
      rcases hmv with ⟨hrs, -⟩ | ⟨l₀, -, hbe⟩
      · cases hrs with
        | thr _ hbs =>
          cases hbs with
          | mk hb _ =>
            have := hb.mem_pool
            rw [h0] at this
            simp at this
        | resume _ _ _ =>
          obtain ⟨ho, rfl⟩ := srp_move_cont hMv
          have e := (hout _ _ _ ho).symm
          subst e
          have hsP : t ∉ σ.pool.dom := fun h =>
            Finset.disjoint_left.1 hF.out h (FMap.mem_dom_of_eq_some ho)
          intro hin
          rcases Finset.mem_union.1 hin with h1 | h1
          · exact hsP h1
          · exact (Finset.mem_erase.1 h1).1 rfl
      · cases hbe with
        | env _ _ _ _ => exact absurd h0 hne
        | take _ _ _ _ _ => exact absurd h0 hne

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_stageRealOk {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    StageRealOk M sem J₀ J' sd c c' τ := by
  intro H E _ G F _hN hsdG _hT hFeq ok D T t a p ot o m hF hm ha v v' hv htr

  have hgs := gate_sim (M := M) (sem := sem) (E₀ := Env.goOn M sem E F (Tree.go c)) ok
  obtain ⟨w, hw, rfl⟩ := hgs.reach rfl (Sys.Reach.of_into hv)
  have htr₀ : (sys M sem ((Env.goOn M sem E F (Tree.go c)).gate ok)).tr v v' := by
    rcases htr with hs | ⟨b, hm'⟩
    · exact Or.inl hs.1
    · exact Or.inr ⟨b, hm'.1⟩
  have hst' : StaysG t v' := by
    rcases htr with hs | ⟨b, hm'⟩
    · exact hs.2
    · exact hm'.2
  obtain ⟨w', htw, rfl⟩ := hgs.tr rfl htr₀
  have hw' := hw.trans (srp_tr_reach htw)

  have hinv : ∀ r, (sys M sem (Env.goOn M sem E F (Tree.go c))).Reach
      (D, Cfg.one T t (Tree.rounds c (m + 1) a) p ot,
        (idleRest, (Env.liberal M sem E F).part o, o)) r →
      t ∈ r.1 ∧ (r.2.2.1.pool ≠ FMap.empty → t ∉ r.2.1.pool.dom ∪ r.2.1.out.dom) := by
    intro r hr
    induction hr with
    | refl =>
      refine ⟨hF.start.id, fun h => absurd rfl h⟩
    | @tail r₁ r₂ hr₁ ht ih =>
      exact proof_srp_inv_tr (fun s x p' h =>
        ((proof_srp_okRounds H hFeq hF hm ha hsdG hr₁).out s x p' h).1) ih (Or.elim ht Or.inl Or.inr)
  have hok := proof_srp_okRounds H hFeq hF hm ha hsdG hw
  have hok' := proof_srp_okRounds H hFeq hF hm ha hsdG hw'
  have hI := hinv _ hw
  have hI' := hinv _ hw'
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    obtain ⟨u, hu, hB⟩ := proof_srp_okMerged H hF hm ha hsdG hw'
    exact proof_srp_rest_out hu hB hst'
  ·
    intro hne
    have hgone := (bk_reach_gone (srp_tr_reach htw) hI.1 (hI.2 hne)).2
    simp only at hgone ⊢
    rcases hst' with h | h | h
    · exact absurd (Finset.mem_union_left _ h) hgone
    · exact absurd (Finset.mem_union_right _ h) hgone
    · exact srp_ne_empty h
  ·
    intro hne
    have hgone := hI'.2 hne
    refine FMap.ext_val (funext fun s => ?_)
    cases e : v'.2.1.out.val s with
    | none => rfl
    | some e' =>
      exfalso
      obtain ⟨rfl, -⟩ := hok'.out s e'.1 e'.2 e
      exact hgone (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some e))
  ·
    intro s z p' h
    exact ⟨v.1, hF.gD.trans (bk_reach_names hw), (hok.out s z p' h).2⟩

end

end SSA.V76b54c82.SC.Pool

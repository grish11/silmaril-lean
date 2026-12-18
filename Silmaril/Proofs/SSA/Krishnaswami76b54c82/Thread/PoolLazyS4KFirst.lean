module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KOpqB.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFirst.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KFirst
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LibSt LibSt.start LibSt.supports_iff RStart Rd
  RoundAt.init Rounds)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt.start)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd olStart resLeast roundF roundRs)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.Named.lazy Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_resLeast_smul {Z Zr : Type u} [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {G : Finset 𝔸}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (htE : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, τz (π • z) = π • τz z)
    (hdE : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, d (π • z) = π • d z)
    (hjE : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z p, Jr z p → Jr (π • z) (π • p))
    (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a) (z' : Z) (r : Part 𝔸 W Fml)
    (u : Tree (thrSigF 𝔸 Fml S).R Y) (h : resLeast G τz d Jr z' r u) :
    resLeast G τz d Jr (π • z') (π • r) (π • u) := by
  obtain ⟨z, π₀, hJ, rfl, hfix, rfl⟩ := h
  refine ⟨π • z, π * π₀ * π⁻¹, hjE π hπ z r hJ, (htE π hπ z).symm, ?_, ?_⟩
  · intro a ha
    have hinv : ∀ b, π₀ b = b → (π * π₀ * π⁻¹) (π b) = π b := fun b hb => by
      simp [hb]
    rw [htE π hπ z] at ha
    simp only [Finset.mem_union] at ha
    rcases ha with (ha | ha) | ha
    · have := hinv a (hfix a (by simp [ha]))
      rwa [hπ a ha] at this
    · have hb := mem_supp_smul.1 ha
      have := hinv (π⁻¹ a) (hfix _ (by simp [hb]))
      rwa [FinPerm.apply_inv_self] at this
    · have hb := mem_supp_smul.1 ha
      have := hinv (π⁻¹ a) (hfix _ (by simp [hb]))
      rwa [FinPerm.apply_inv_self] at this
  · rw [hdE π hπ z, smul_smul, smul_smul, inv_mul_cancel_right]

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
private theorem fs_part_one {X X' : Type u} {T : Tbl 𝔸 W Fml} {t : 𝔸}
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
private theorem fs_fitsAt_one {X X' : Type u} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {c' : Tree (thrSigF 𝔸 Fml S).R X'} {p g z : Part 𝔸 W Fml}
    {o : Option Fml} (h : FitsAt sem (Cfg.one T t c p o) g z) :
    FitsAt sem (Cfg.one T t c' p o) g z := by
  have hs : (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X').slots = (Cfg.one T t c p o).slots := rfl
  have hp : (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X').part g = (Cfg.one T t c p o).part g := by
    funext i
    by_cases hi : i = .env
    · subst hi; rfl
    · exact fs_part_one i hi
  exact ⟨by rw [hs, hp]; exact h.prod, h.agree, h.good, h.out⟩

private theorem fs_supports_one {X X' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X']
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (h : Start E D T t p o q)
    {c : Tree (thrSigF 𝔸 Fml S).R X'} (hc : Supports (↑D : Set 𝔸) c) :
    Supports (↑D : Set 𝔸) (Cfg.one T t c p o) :=
  Cfg.supports_iff.2 ⟨h.tbl,
    FMap.supports_single (Finset.mem_coe.2 h.id) (supports_pair hc (supports_iff_supp.2 h.part)),
    FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π,
    supports_tokOne (Finset.mem_coe.2 h.id) fun Q hQ => supports_iff_supp.2 (h.tok Q hQ)⟩

private theorem fs_supports_nil {X : Type u} [Nominal 𝔸 X] (s : Set 𝔸) :
    Supports s (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml X) :=
  Cfg.supports_iff.2 ⟨Tbl.supports_iff.2 ⟨FMap.supports_empty, FMap.supports_empty⟩,
    FMap.supports_empty, FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π,
    FMap.supports_empty⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
private theorem fs_bigJoin_nil {X : Type u} (g : Part 𝔸 W Fml) :
    BigJoin (Cfg.part (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
      Cfg 𝔸 S W Fml X) g)
      (Cfg.slots (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml X)) g := by
  have hsl : (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
      Cfg 𝔸 S W Fml X).slots = insert .rest (insert .env ∅) := by
    simp [Cfg.slots, Tbl.nil]
  rw [hsl]
  exact BigJoin.insert (by simp) (BigJoin.insert (Finset.notMem_empty _) BigJoin.empty
    (join_emp _)) (join_comm (join_emp _))

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}

theorem proof_olStart_start_fit {own : W → Finset 𝔸} {t : 𝔸}
    {s : RStart 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)} {O : OLRd M sem E G F c τ Jr}
    (h0 : OLStartAt t s O) (hF : OLRd.Fwd own O) :
    Start (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F))
      s.D s.T t s.p s.o (olStart M sem G F c τ Jr t s O.sn).1.2.2 ∧
    Fits sem (olStart M sem G F c τ Jr t s O.sn).1.2.1
      ((Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F)).part
        (olStart M sem G F c τ Jr t s O.sn).1.2.2) := by
  have hl : O.l = (olStart M sem G F c τ Jr t s O.sn).1 := congrArg Prod.fst h0.lz
  have hK := hF.knownL
  have hfit := hF.fitL
  rw [hl] at hK hfit
  refine ⟨Known.start hK, ?_⟩
  have hx : O.x = LzSt.start S Y s.rest.2.1
      (LibSt.start S Y s.rest.2.1 (s.rest : (Env.roundEnv M sem E F).Q)) O.sn := h0.x
  rw [hx] at hfit
  exact hfit

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_olStartOk {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) (hsdG : sd ⊆ G) (t : 𝔸)
    (s : RStart 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)) (hGD : G ⊆ s.D)
    (hst : Start (Env.goOn M sem E F (Tree.go c)) s.D s.T t s.p s.o s.rest)
    (hfit : Fits sem (Cfg.one s.T t (c s.x) s.p s.o) s.rest.2.1)
    (hnil : s.rest.1.toTbl = Tbl.nil)
    (hbj : BigJoin (s.rest.1.part ((Env.liberal M sem E F).part s.rest.2.2)) s.rest.1.slots
      s.rest.2.1)
    (hJ : (s.x, s.p) ∈ J s.D)
    (hx : Supports (↑s.D : Set 𝔸) (Tree.ret s.x : Tree (thrSigF 𝔸 Fml S).R A))
    (hSp : StopOk sem (fun _ => (∅ : Set (Part 𝔸 W Fml))) s.o) :
    ∃ O : OLRd M sem E G F c τ Jr, OLStartAt t s O ∧
      OLOk M sem own G F c τ Jr t (s, (s.D, Cfg.one s.T t (c s.x) s.p s.o, s.rest)) O := by
  obtain ⟨D, T, x, p, ot, B, gB, o⟩ := s
  simp only at hGD hst hfit hnil hbj hJ hx hSp ⊢
  have HR := H.fwd.round
  have hU := H.unif
  have hb := HR.back
  have hNl : (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).Named G :=
    Env.Named.liberal hb.w1 hb.pers hb.equiv hb.noInv hb.semEq hb.named HR.fEq
  have hFl : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) →
      ∀ q : LibSt 𝔸 S W Fml Y (Env.roundEnv M sem E F).Q,
      roundF M sem E F q.env → roundF M sem E F (π • q).env := fun π hπ _ h => HR.fEq π hπ _ h
  have hLz : (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr)
      (roundF M sem E F)).Named D :=
    (Env.Named.lazy hb.w1 hb.pers hb.equiv hb.noInv hb.semEq
      (proof_resLeast_smul H.fwd.tEq H.fwd.dEq H.fwd.jEq) hNl hFl fun _ _ _ => rfl).mono hGD
  have hGo : (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Named D :=
    (Env.Named.resume hb.w1 hb.pers hb.equiv hb.noInv hb.semEq (sd := sd) hU.hcs.resume hsdG
      hNl hFl).mono hGD
  have hpart := roundEnv_liberal_part_start (M := M) (sem := sem) F gB B o
  have hDq : Supports (↑D : Set 𝔸) ((B, gB, o) : (Env.roundEnv M sem E F).Q) := hst.state
  have hDg : Supports (↑D : Set 𝔸) gB := fun π hπ =>
    (Prod.ext_iff.1 (Prod.ext_iff.1 (hDq π hπ)).2).1
  have hDo' : Supports (↑D : Set 𝔸) (LibSt.start S Y gB ((B, gB, o) :
      (Env.roundEnv M sem E F).Q)) :=
    LibSt.supports_iff.2 ⟨fs_supports_nil _, hDg, hDq, Finset.empty_subset _,
      Finset.empty_subset _⟩
  have hF : LFirst M sem (Env.roundEnv M sem E F) (roundF M sem E F) G D T t p ot
      (LibSt.start S Y gB ((B, gB, o) : (Env.roundEnv M sem E F).Q)) :=
    { gD := hGD
      start := ⟨hNl.mono hGD, hst.id, hst.tbl, hst.part, hst.tok, hDo'⟩
      stop := hSp
      fit := by
        rw [hpart]
        obtain ⟨z, hz⟩ := hfit
        exact ⟨z, fs_fitsAt_one hz⟩
      lib :=
        { prod := fs_bigJoin_nil gB
          old := ⟨by simp [LibSt.start, Tbl.nil], by simp [LibSt.start]⟩
          gFree := Finset.disjoint_empty_right _
          conf := ⟨D, fs_supports_nil _, hDq, Finset.disjoint_empty_right _⟩ }
      thr := by simp [LibSt.start]
      tkFree := Finset.disjoint_empty_right _
      oldTok := fun _ _ => Finset.disjoint_empty_right _
      freeD := Finset.empty_subset _ }
  have hDx : Supports (↑D : Set 𝔸) x := fun π hπ =>
    Tree.ret_inj ((Tree.smul_ret π x).symm.trans (hx π hπ))
  have hDτ : Supports (↑D : Set 𝔸) (τ x) := hU.hτs.apply_of (hsdG.trans hGD) hDx
  have hDτr : Supports (↑D : Set 𝔸) (Tree.ret (τ x) : Tree (thrSigF 𝔸 Fml S).R A') := by
    intro π hπ
    rw [Tree.smul_ret, hDτ π hπ]
  have h0 := LFirst.fwd_start (R := fun θ pre gh x r l =>
      FwdAt M sem (Env.roundEnv M sem E F) own G (roundRs G c τ Jr) (roundF M sem E F)
        (Sum.map id τ) (Tree.go c) θ pre gh x r l) hU hLz hGo hsdG hF hJ hx
    ⟨D, fs_supports_one hst hDτr, Finset.disjoint_empty_right _⟩
    (fun D σr σ g o sn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 _ =>
      fwdStartOk (Env.roundEnv M sem E F) own G (roundRs G c τ Jr) (roundF M sem E F)
        (Sum.map id τ) (Tree.go c) D σr σ g o sn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
  simp only [hpart] at h0
  let O : OLRd M sem E G F c τ Jr :=
    { θ := 1
      pre := []
      gh := ⟨∅⟩
      x := LzSt.start S Y gB (LibSt.start S Y gB ((B, gB, o) : (Env.roundEnv M sem E F).Q)) D
      r := (D, Cfg.one T t (c x) p ot,
        ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), gB,
          LibSt.start S Y gB ((B, gB, o) : (Env.roundEnv M sem E F).Q)))
      l := (D, Cfg.one T t (Tree.bind (c x) (Tree.rmap τ)) p ot,
        Sum.inl (LzSt.start S Y gB
          (LibSt.start S Y gB ((B, gB, o) : (Env.roundEnv M sem E F).Q)) D))
      PL := ∅
      PT := ∅
      sn := D }
  have hO : OLStartAt t ⟨D, T, x, p, ot, (B, gB, o)⟩ O := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hfw : OLRd.Fwd own O := h0
  obtain ⟨hs0, hf0⟩ := proof_olStart_start_fit hO hfw
  exact ⟨O, hO,
    { real := opaqueRd_start (M := M) (sem := sem) (E := E) D _ B gB o hnil hbj
      fwd := hfw
      run := Relation.ReflTransGen.refl
      free := rfl
      fixD := fun _ _ => rfl
      startD := Finset.Subset.refl _
      snD := Finset.Subset.refl _
      start := hs0
      fit0 := hf0
      preKn := fun b hb => absurd hb (List.not_mem_nil) }⟩

theorem proof_s4FirstFrOk {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    S4FirstFrOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H D σr σ g o sn _ _ _ _ _ _ _ _ _ _ _ hgp hKr hSt
  obtain ⟨T, t, a, p, ot, hσ, hJ, ha, htD, hSp, sp, hsp, hspf⟩ := hSt.one
  subst hσ
  have hb := H.fwd.back
  have hU := H.unif
  have hsdD : sd ⊆ D := hSt.sdG.trans hSt.gD

  have hNl : (Env.liberal M sem E F).Named G :=
    Env.Named.liberal hb.w1 hb.pers hb.equiv hb.noInv hb.semEq hb.named H.fwd.fEq

  have hS0 := hKr.start
  have hStart : Start (Env.liberal M sem E F) D T t p ot o :=
    ⟨hNl.mono hSt.gD, hS0.id, hS0.tbl, hS0.part, hS0.tok,
      fun π hπ => (Prod.ext_iff.1 (Prod.ext_iff.1 (hS0.state π hπ)).2).2⟩

  have hv : ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p :=
    hU.hc D a p hsdD ha hJ

  have hvd : ValidRuns M sem (fun _ => (Set.univ : Set (Y × Part 𝔸 W Fml))) (fun _ => ∅) D
      (Tree.dagger c a) p :=
    ValidRuns.dagger (Post := fun _ => Set.univ) hU.hW hU.hM hU.hE hU.hI hU.hsem
      (fun _ _ _ => subset_rfl) hU.hcs hU.hc hsdD ha hJ
  have hfit : Fits sem (Cfg.one T t (Tree.dagger c a) p ot) ((Env.liberal M sem E F).part o) := by
    rw [← hgp]
    exact (SSA.Pool.prel_singleD16 (Rt := fun (_ : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
      (_ : Tree (thrSigF 𝔸 Fml S).R Y) => True) (Rx := fun _ _ => True) T t p ot
      (w := c a) (w' := Tree.dagger c a) trivial).fits_iff.2 hSt.fit
  have hG : Sound M sem (Env.liberal M sem E F) (D, Cfg.one T t (Tree.dagger c a) p ot, o) :=
    (hvd.valid hU.hW (Finset.Subset.refl D) hStart hSp hfit).sound
  have hthr : (Cfg.one T t (Tree.dagger c a) p ot : Cfg 𝔸 S W Fml Y).pool.val t =
      some (Tree.dagger c a, p) := FMap.val_single_self _ _
  have htok : (Cfg.one T t (Tree.dagger c a) p ot : Cfg 𝔸 S W Fml Y).tok.val t = ot :=
    tokOne_val_self t ot
  have hK : Known (Env.liberal M sem E F) D (Cfg.one T t (Tree.dagger c a) p ot) o :=
    hStart.known (hG.here.sup t _ p hthr)
  obtain ⟨g₁, hRA⟩ := RoundAt.init (E := Env.liberal M sem E F) (F := fun q => F q.env)
    (Mid := fun D => sumPost Set.univ (J D)) (Sp := fun _ => ∅)
    hU.hW hU.hM hU.hE hU.hI hU.hsem (hU.hcs.mono (Finset.coe_subset.2 hSt.sdG))
    (fun π hπ q hq => H.fwd.fEq π hπ _ hq) hSt.gD hK hG hthr hv (by rw [htok]; exact hSp)
  rw [htok] at hRA

  have hsans : (Cfg.one T t (Tree.dagger c a) p ot : Cfg 𝔸 S W Fml Y).sansD16 t =
      (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y) := by
    have e1 : (FMap.single t (Tree.dagger c a, p)).erase t =
        (FMap.empty : FMap 𝔸 (Tree (thrSigF 𝔸 Fml S).R Y × Part 𝔸 W Fml)) :=
      FMap.ext_val (funext fun x => by
        by_cases hx : x = t
        · subst hx; simp
        · simp [FMap.val_erase_of_ne _ hx, FMap.val_single_of_ne hx])
    have e2 : (tokOne t ot).erase t = (FMap.empty : FMap 𝔸 Fml) :=
      FMap.ext_val (funext fun x => by
        by_cases hx : x = t
        · subst hx; simp
        · simp [FMap.val_erase_of_ne _ hx, tokOne_val_of_ne hx])
    show (⟨Tbl.nil, (FMap.single t (Tree.dagger c a, p)).erase t, (tokOne t ot).erase t,
      FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y) = _
    rw [e1, e2]

  have hg₁ : g₁ = g := by
    obtain ⟨ρ₁, -, hJ, -⟩ := hRA.rel
    cases hJ with
    | mk hsp hside hfit' hsub hids =>
      rw [hsans] at hside
      rw [hgp]
      exact hside.func (fs_bigJoin_nil _)
  subst hg₁
  rw [hsans] at hRA
  have hRd : Rounds M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t ot G
      (D, Cfg.one T t (Tree.dagger c a) p ot, o)
      [((⟨D, T, a, p, ot,
        ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g₁, o)⟩,
        (D, Cfg.one T t (c a) p ot,
          ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g₁, o))) :
        Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))] := by
    refine ⟨hSt.gD, hK, hG, hStart.id, fun _ => htok, fun e' he' => ?_⟩
    obtain rfl := List.mem_singleton.1 he'
    exact hRA

  obtain ⟨O, hOS, hOL⟩ := proof_olStartOk H hSt.sdG t
    ⟨D, T, a, p, ot,
      ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g₁, o)⟩
    hSt.gD hRA.start hRA.fits rfl (by rw [hgp]; exact fs_bigJoin_nil _) hJ ha hSp
  have hreal := hOS.real
  refine ⟨t, ot, (D, Cfg.one T t (Tree.dagger c a) p ot, o), (_, O),
    ⟨⟨hSt.sdG, hRd, ⟨fun e' he' => (List.not_mem_nil he').elim, List.pairwise_singleton _ _,
      fun s hs => Or.inl ⟨_, List.mem_singleton_self _, hs⟩⟩,
      ⟨_, rfl, _, Or.inl rfl, Finset.Subset.refl _, rfl⟩, ?_, ?_, ?_, ?_⟩, hOS, rfl, rfl, rfl,
      ⟨sp, hsp, hspf⟩⟩⟩
  · intro q hq
    obtain rfl := List.mem_singleton.1 hq
    exact hOL
  · intro L₁ L₂ q hL s
    cases L₁ with
    | cons x L =>
      simp at hL
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      constructor
      · intro hs
        rw [hreal] at hs
        simp at hs
      · rintro (⟨p', hp', -⟩ | ⟨-, -, h3⟩)
        · exact (List.not_mem_nil hp').elim
        · exact (h3 _ (List.mem_singleton_self _) (by
            show t ∈ (Cfg.one T t (c a) p ot : Cfg 𝔸 S W Fml (Y ⊕ A)).pool.dom
            exact FMap.mem_dom_of_eq_some (FMap.val_single_self _ _))).elim
  · exact FMap.mem_dom_of_eq_some (FMap.val_single_self _ _)
  · intro q hq
    obtain rfl := List.mem_singleton.1 hq
    exact ⟨hSt.gD, ha, hJ⟩

end

end SSA.V76b54c82.SC.Pool

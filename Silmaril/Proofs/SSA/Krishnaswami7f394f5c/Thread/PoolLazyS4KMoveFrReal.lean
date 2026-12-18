module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrReal.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrRealA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveFrReal
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Colours.mem_pool Colours.move Env.Named.liberal Env.liberal LibSt Rd
  Rounds.of_move)
open _root_.SSA.V76b54c82.SC.Pool (RdL S4K)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OpaqueRd roundF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} {t : 𝔸} {ot : Option Fml}

theorem proof_mfrP_map {Ls : List (RdL M sem E G F c τ Jr)} {j : ℕ} (hj : j < Ls.length) :
    mfrP (Ls.map Prod.fst) j = Ls[j].1.2.2.1.pool.dom := by
  rw [mfrP_lt (by simpa using hj)]
  simp

theorem proof_mfr_ne_empty {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type u} {m : FMap 𝔸 β} {a : 𝔸} (h : a ∈ m.dom) : m ≠ FMap.empty := by
  intro he
  obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 h
  rw [he] at hx
  simp [FMap.empty] at hx

theorem proof_mfr_empty {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type u} {m : FMap 𝔸 β} (h : ∀ a, a ∉ m.dom) : m = FMap.empty :=
  FMap.ext_val (funext fun a => FMap.val_eq_none (h a))

theorem proof_mfr_forall₂_idx {α β : Type*} {R : α → β → Prop} {L : List α} {L' : List β}
    (h : List.Forall₂ R L L') :
    ∀ (i : ℕ) (hi : i < L.length) (hi' : i < L'.length), R L[i] L'[i] := by
  induction h with
  | nil => intro i hi; simp at hi
  | cons hab _ ih =>
    intro i hi hi'
    cases i with
    | zero => exact hab
    | succ k => exact ih k (by simpa using hi) (by simpa using hi')

theorem proof_mfr_P_forall₂ {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
    {Q : Type u} {L L' : List (Rd 𝔸 S W Fml Y A Q)}
    (h : List.Forall₂ (fun e e' : Rd 𝔸 S W Fml Y A Q => e'.2.2.1.pool = e.2.2.1.pool) L L') :
    ∀ j, mfrP L' j = mfrP L j := by
  induction h with
  | nil => intro j; rfl
  | cons hab _ ih =>
    intro j
    cases j with
    | zero => simp [mfrP, hab]
    | succ k =>
      have := ih k
      simpa [mfrP] using this

theorem proof_mfr_later_old {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hfr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r) (i : ℕ) (hi : i < Ls.length) (a : 𝔸) :
    a ∈ Ls[i].2.r.2.2.1.pool.dom ↔ (∃ j < Ls.length, i < j ∧ a ∈ mfrP (Ls.map Prod.fst) j) ∨
      (a = t ∧ ∀ j < Ls.length, t ∉ mfrP (Ls.map Prod.fst) j) := by
  have h := mfr_idx_later Ls (fun p L₂ => ∀ s : 𝔸, s ∈ p.2.r.2.2.1.pool.dom ↔
      (∃ p' ∈ L₂, s ∈ p'.1.2.2.1.pool.dom) ∨
      (s = t ∧ t ∈ u.2.1.pool.dom ∧ ∀ p' ∈ Ls, t ∉ p'.1.2.2.1.pool.dom)) hfr.later i hi a
  rw [h, mfr_drop_ex Ls i (fun p' => a ∈ p'.1.2.2.1.pool.dom)]
  constructor
  · rintro (⟨j, hj, hij, ha⟩ | ⟨rfl, -, h⟩)
    · exact Or.inl ⟨j, hj, hij, by rw [proof_mfrP_map hj]; exact ha⟩
    · exact Or.inr ⟨rfl, fun j hj => by rw [proof_mfrP_map hj]; exact h _ (List.getElem_mem hj)⟩
  · rintro (⟨j, hj, hij, ha⟩ | ⟨rfl, h⟩)
    · exact Or.inl ⟨j, hj, hij, by rw [proof_mfrP_map hj] at ha; exact ha⟩
    · refine Or.inr ⟨rfl, hfr.tin, fun p hp => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      have := h j hj
      rw [proof_mfrP_map hj] at this
      exact this

theorem proof_mfr_fr' {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ps : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q))}
    {rs : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hsd : sd ⊆ G) (hA : MfrAfter sem M E G F J c t ot rs u' (Ps.map Prod.fst) (Ps.map Prod.fst))
    (hlater : ∀ (i : ℕ) (hi : i < Ps.length) (a : 𝔸), a ∈ Ps[i].2.2.2.1.pool.dom ↔
      (∃ j < Ps.length, i < j ∧ a ∈ mfrP (Ps.map Prod.fst) j) ∨
      (a = t ∧ ∀ j < Ps.length, t ∉ mfrP (Ps.map Prod.fst) j))
    (hstart : ∀ p ∈ Ps, G ⊆ p.1.1.D ∧
      Supports (↑p.1.1.D : Set 𝔸) (Tree.ret p.1.1.x : Tree (thrSigF 𝔸 Fml S).R A) ∧
      (p.1.1.x, p.1.1.p) ∈ J p.1.1.D) :
    MFFr M sem E own G F Jr J c τ sd t ot u' Ps rs := by
  obtain ⟨-, hR, hC, hhead, htin, -⟩ := hA
  have hP : ∀ j (hj : j < Ps.length), mfrP (Ps.map Prod.fst) j = Ps[j].1.2.2.1.pool.dom :=
    fun j hj => by rw [mfrP_lt (by simpa using hj)]; simp
  refine mfr_fr hsd hR hC ?_ (fun i hi a => ?_) htin hstart
  · obtain ⟨e, he, v, hv, hv1, hv2⟩ := hhead
    cases Ps with
    | nil => simp at he
    | cons p Ps₀ =>
      simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at he
      subst he
      refine ⟨p, rfl, v, ?_, hv1, hv2⟩
      rcases hv with hv | ⟨htl, hro, hst⟩
      · exact Or.inl hv
      · refine Or.inr ⟨?_, hro, hst⟩
        simp only [List.map_cons, List.tail_cons, List.map_eq_nil_iff] at htl
        simp [htl]
  · rw [hlater i hi a]
    constructor
    · rintro (⟨j, hj, hij, ha⟩ | ⟨rfl, h⟩)
      · exact Or.inl ⟨j, hj, hij, by rw [← hP j hj]; exact ha⟩
      · exact Or.inr ⟨rfl, htin, fun j hj => by rw [← hP j hj]; exact h j hj⟩
    · rintro (⟨j, hj, hij, ha⟩ | ⟨rfl, -, h⟩)
      · exact Or.inl ⟨j, hj, hij, by rw [hP j hj]; exact ha⟩
      · exact Or.inr ⟨rfl, fun j hj => by rw [hP j hj]; exact h j hj⟩

theorem proof_mfr_later_same {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {t : 𝔸}
    {len i : ℕ} {P P' : ℕ → Finset 𝔸} {R R' : Finset 𝔸}
    (hsame : ∀ j < len, i < j → P' j = P j) (htP : (∀ j < len, t ∉ P j) ↔ (∀ j < len, t ∉ P' j))
    (hRR : ∀ a, a ∈ R' ↔ a ∈ R)
    (hR : ∀ a, a ∈ R ↔ (∃ j < len, i < j ∧ a ∈ P j) ∨ (a = t ∧ ∀ j < len, t ∉ P j)) :
    ∀ a, a ∈ R' ↔ (∃ j < len, i < j ∧ a ∈ P' j) ∨ (a = t ∧ ∀ j < len, t ∉ P' j) := by
  intro a
  rw [hRR, hR]
  refine Iff.or ⟨fun ⟨j, hj, hij, ha⟩ => ⟨j, hj, hij, by rw [hsame j hj hij]; exact ha⟩,
    fun ⟨j, hj, hij, ha⟩ => ⟨j, hj, hij, by rw [hsame j hj hij] at ha; exact ha⟩⟩
    (and_congr_right fun _ => htP)

theorem proof_mfr_thr_asm (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls₁ : List (RdL M sem E G F c τ Jr)} {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {q q' : (Env.goOn M sem E F (Tree.go c)).Q} {B N : Finset 𝔸}
    {lb : MvLbl 𝔸 W Fml (Y ⊕ A)} {z : Part 𝔸 W Fml} {acc : Bool} {s : 𝔸} {n : ℕ}
    {NL : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))}
    (hfr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls₁ (D, σr, q))
    (hkd : StMvK M sem F c t (.thr s n) q B N lb acc q')
    (hstep : (sys M sem (Env.liberal M sem E F)).step u u')
    (hA : MfrAfter sem M E G F J c t ot (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') u'
      (Ls₁.map Prod.fst) NL)
    (hn : n < Ls₁.length) (hsn : s ∈ Ls₁[n].1.2.2.1.pool.dom)
    (hpeq : ∀ j, j ≠ n → mfrP NL j = mfrP (Ls₁.map Prod.fst) j)
    (htn : t ∈ mfrP (Ls₁.map Prod.fst) n ↔ t ∈ mfrP NL n)
    (hper : ∀ (i : ℕ) (hi : i < Ls₁.length) (hi' : i < NL.length),
      MfrThr sem M E F s Ls₁[i].1 NL[i]) :
    ∃ (kd : S4K 𝔸) (u'' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
      (Ps : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
        (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q))),
      StMvK M sem F c t kd q B N lb acc q' ∧ MFElR M sem E G F c τ Jr kd u u'' Ls₁ Ps ∧
      MFFr M sem E own G F Jr J c τ sd t ot u'' Ps (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') := by
  have hA' := hA
  obtain ⟨hlen, hR', hC', -, htin', hout'⟩ := hA'
  have hW : NomSepAlg.W1 𝔸 W := H.fwd.back.w1
  have hlen' : NL.length = Ls₁.length := by rw [hlen, List.length_map]
  have hiN : ∀ i, i < Ls₁.length → i < NL.length := fun i hi => by rw [hlen']; exact hi
  have hO : ∀ i (hi : i < Ls₁.length), OpaqueRd M sem F c Ls₁[i].1.2 Ls₁[i].2.r :=
    fun i hi => (hfr.i1 _ (List.getElem_mem hi)).real
  have hrel : ∀ i (hi : i < Ls₁.length), FRelOf sem (Env.liberal M sem E F)
      (Sound M sem (Env.liberal M sem E F)) (Tree.go c) u Ls₁[i].1.2 :=
    fun i hi => (hfr.rounds.rounds _ (List.mem_map_of_mem (List.getElem_mem hi))).rel
  have hrel' : ∀ i (hi : i < NL.length), FRelOf sem (Env.liberal M sem E F)
      (Sound M sem (Env.liberal M sem E F)) (Tree.go c) u' NL[i].2 :=
    fun i hi => (hR'.rounds _ (List.getElem_mem hi)).rel
  have hex := fun i (hi : i < Ls₁.length) => mfr_round_thr hW (hO i hi) (hrel i hi)
    (frel_rdOpq hfr.rounds.known (hrel i hi)) (hper i hi (hiN i hi)) (hrel' i (hiN i hi))
  choose Rf hRf using hex

  have hold := proof_mfr_later_old hfr
  have hcov : ∀ a ∈ u.2.1.pool.dom, (∃ j < Ls₁.length, a ∈ mfrP (Ls₁.map Prod.fst) j) ∨
      a = t := fun a ha => by
    have := mfr_col_cover hfr.colours a ha
    rwa [List.length_map] at this
  have hcov' : ∀ a ∈ u'.2.1.pool.dom, (∃ j < Ls₁.length, a ∈ mfrP NL j) ∨ a = t :=
    fun a ha => by
      have := mfr_col_cover hC' a ha
      rwa [hlen'] at this
  have hmem : ∀ j < Ls₁.length, mfrP (Ls₁.map Prod.fst) j ⊆ u.2.1.pool.dom :=
    fun j hj a ha => by
      rw [proof_mfrP_map hj] at ha
      exact Colours.mem_pool hfr.rounds (List.mem_map_of_mem (List.getElem_mem hj)) ha
  have hmem' : ∀ j < Ls₁.length, mfrP NL j ⊆ u'.2.1.pool.dom :=
    fun j hj => mfr_rounds_mem hR' j (hiN j hj)
  have hap : ∀ j < Ls₁.length, ∀ k < Ls₁.length, j ≠ k →
      Disjoint (mfrP (Ls₁.map Prod.fst) j) (mfrP (Ls₁.map Prod.fst) k) :=
    fun j hj k hk => mfr_col_apart hfr.colours j (hj.trans_eq (by simp)) k
      (hk.trans_eq (by simp))
  have hap' : ∀ j < Ls₁.length, ∀ k < Ls₁.length, j ≠ k → Disjoint (mfrP NL j) (mfrP NL k) :=
    fun j hj k hk => mfr_col_apart hC' j (hiN j hj) k (hiN k hk)
  have hsnP : s ∈ mfrP (Ls₁.map Prod.fst) n := by rw [proof_mfrP_map hn]; exact hsn
  have htP : (∀ j < Ls₁.length, t ∉ mfrP (Ls₁.map Prod.fst) j) ↔
      (∀ j < Ls₁.length, t ∉ mfrP NL j) := by
    constructor
    · intro h j hj
      by_cases hjn : j = n
      · subst hjn
        exact fun h' => h j hj (htn.2 h')
      · rw [hpeq j hjn]
        exact h j hj
    · intro h j hj
      by_cases hjn : j = n
      · subst hjn
        exact fun h' => h j hj (htn.1 h')
      · rw [← hpeq j hjn]
        exact h j hj
  have hnew : ∀ i (hi : i < Ls₁.length) (a : 𝔸), a ∈ (Rf i hi).2.2.1.pool.dom ↔
      (∃ j < Ls₁.length, i < j ∧ a ∈ mfrP NL j) ∨ (a = t ∧ ∀ j < Ls₁.length, t ∉ mfrP NL j) := by
    intro i hi
    by_cases hin : i < n
    · have hsR : s ∈ Ls₁[i].2.r.2.2.1.pool.dom := (hold i hi s).2 (Or.inl ⟨n, hn, hin, hsnP⟩)
      obtain ⟨-, hfor⟩ := (hRf i hi).2.1 hsR
      refine mfr_later_abs hi hcov hcov' hmem hmem' hap hap'
        (fun j hj => hpeq j (by omega)) hfr.tin htin' (hold i hi) (fun a => ?_)
      rw [hfor a, mfr_frel_dom (hrel' i (hiN i hi)) a, mfr_frel_dom (hrel i hi) a,
        mfrP_lt (hiN i hi), proof_mfrP_map hi]
      simp only [and_imp, and_assoc]
    · have hRR : ∀ a, a ∈ (Rf i hi).2.2.1.pool.dom ↔ a ∈ Ls₁[i].2.r.2.2.1.pool.dom := by
        rcases Nat.lt_or_ge n i with hni | hni
        · have hsR : s ∉ Ls₁[i].2.r.2.2.1.pool.dom := by
            rw [hold i hi s]
            rintro (⟨j, hj, hij, hsj⟩ | ⟨rfl, h⟩)
            · exact Finset.disjoint_left.1 (hap j hj n hn (by omega)) hsj hsnP
            · exact h n hn hsnP
          have hsP : s ∉ Ls₁[i].1.2.2.1.pool.dom := by
            rw [← proof_mfrP_map hi]
            exact fun h => Finset.disjoint_left.1 (hap i hi n hn (by omega)) h hsnP
          intro a
          rw [((hRf i hi).2.2.2 hsR hsP).2]
        · obtain rfl : i = n := by omega
          intro a
          rw [((hRf i hi).2.2.1 hsn).2]
      exact proof_mfr_later_same (fun j hj hij => hpeq j (by omega)) htP hRR (hold i hi)

  have hrout : ∀ i (hi : i < Ls₁.length), (Rf i hi).2.2.1.out = FMap.empty := by
    intro i hi
    refine proof_mfr_empty fun a ha => ?_
    have h1 := (mfr_opq_rest (hRf i hi).1).2 ha
    rw [frel_rest_out (hrel' i (hiN i hi)), hout'] at h1
    simp [FMap.empty] at h1
  have hJ : ∀ i (hi : i < Ls₁.length) (s' : 𝔸) (zz : Y ⊕ A) (p : Part 𝔸 W Fml),
      Ls₁[i].2.r.2.1.out.val s' = some (zz, p) → Jr zz p := by
    intro i hi s' zz p h
    rw [mfr_opq_eq (hO i hi), frel_out_none (hrel i hi)] at h
    cases h
  have ho' : ∀ i (hi : i < Ls₁.length), (Rf i hi).2.2.1.pool ≠ FMap.empty →
      (Rf i hi).2.1.out = FMap.empty := fun i hi _ => by
    rw [mfr_opq_eq (hRf i hi).1]
    exact sf_fmap_empty (frel_out_none (hrel' i (hiN i hi)))

  obtain ⟨Ps, hPsl, hPmap, hPs⟩ : ∃ Ps : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) ×
      (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
        (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q)),
      Ps.length = Ls₁.length ∧ Ps.map Prod.fst = NL ∧
      ∀ (i : ℕ) (hi : i < Ps.length) (hi' : i < Ls₁.length),
        Ps[i] = (NL[i]'(hiN i hi'), Rf i hi') :=
    ⟨List.ofFn fun j : Fin Ls₁.length => (NL[j.1]'(hiN j.1 j.2), Rf j.1 j.2), by simp,
      List.ext_getElem (by simp [hlen']) (fun i h1 h2 => by simp), fun i hi hi' => by simp⟩
  have hiP : ∀ i, i < Ls₁.length → i < Ps.length := fun i hi => by rw [hPsl]; exact hi
  refine ⟨.thr s n, u', Ps, hkd, ⟨hn, hstep, hPsl, fun p hp => ?_, fun i hi hi' => ?_⟩, ?_⟩
  · rw [List.getElem?_eq_getElem hn, Option.mem_def, Option.some.injEq] at hp
    subst hp
    exact hsn
  · rw [hPs i hi' hi]
    refine ⟨fun hin => ?_, fun hin => ?_, fun hin => ?_⟩
    · have hsR : s ∈ Ls₁[i].2.r.2.2.1.pool.dom := (hold i hi s).2 (Or.inl ⟨n, hn, hin, hsnP⟩)
      refine mfr_mvRd ((hRf i hi).2.1 hsR).1 (hper i hi (hiN i hi)).1 (hJ i hi) (hrout i hi)
        (fun _ => ?_) (ho' i hi)
      have ht : t ∈ (Rf i hi).2.2.1.pool.dom := by
        rw [hnew i hi t]
        by_cases h : ∃ j < Ls₁.length, t ∈ mfrP NL j
        · obtain ⟨j, hj, htj⟩ := h
          have := mfr_col_last hC' j (hiN j hj) htj
          rw [hlen'] at this
          exact Or.inl ⟨j, hj, by omega, htj⟩
        · push Not at h
          exact Or.inr ⟨rfl, h⟩
      exact proof_mfr_ne_empty ht
    · subst hin
      exact ((hRf i hi).2.2.1 hsn).1
    · have hsR : s ∉ Ls₁[i].2.r.2.2.1.pool.dom := by
        rw [hold i hi s]
        rintro (⟨j, hj, hij, hsj⟩ | ⟨rfl, h⟩)
        · exact Finset.disjoint_left.1 (hap j hj n hn (by omega)) hsj hsnP
        · exact h n hn hsnP
      have hsP : s ∉ Ls₁[i].1.2.2.1.pool.dom := by
        rw [← proof_mfrP_map hi]
        exact fun h => Finset.disjoint_left.1 (hap i hi n hn (by omega)) h hsnP
      obtain ⟨hc, hrr⟩ := (hRf i hi).2.2.2 hsR hsP
      exact mfr_mvRd hc (hper i hi (hiN i hi)).1 (hJ i hi) (hrout i hi)
        (fun h => by rw [hrr]; exact h) (ho' i hi)
  · refine proof_mfr_fr' hfr.sdG (by rw [hPmap]; exact ⟨rfl, hA.2⟩) (fun i hi a => ?_) (fun p hp => ?_)
    · have hi' : i < Ls₁.length := by rw [← hPsl]; exact hi
      rw [hPs i hi hi', hnew i hi' a, hPmap, hPsl]
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hi' : i < Ls₁.length := by rw [← hPsl]; exact hi
      rw [hPs i hi hi']
      have h1 : (NL[i]'(hiN i hi')).1 = Ls₁[i].1.1 := (hper i hi' (hiN i hi')).1
      show G ⊆ (NL[i]'(hiN i hi')).1.D ∧ _ ∧ _
      rw [h1]
      exact hfr.startJ _ (List.getElem_mem hi')

theorem proof_mfr_env_asm (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls₁ : List (RdL M sem E G F c τ Jr)} {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {q q' : (Env.goOn M sem E F (Tree.go c)).Q} {B N : Finset 𝔸}
    {lb : MvLbl 𝔸 W Fml (Y ⊕ A)} {z : Part 𝔸 W Fml} {acc acc' : Bool}
    {NL : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))}
    (hfr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls₁ (D, σr, q))
    (hkd : StMvK M sem F c t .env q B N lb acc q')
    (hmv : (sys M sem (Env.liberal M sem E F)).move u acc' u')
    (hA : MfrAfter sem M E G F J c t ot (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') u'
      (Ls₁.map Prod.fst) NL)
    (hpeq : ∀ j, mfrP NL j = mfrP (Ls₁.map Prod.fst) j)
    (hper : ∀ (i : ℕ) (hi : i < Ls₁.length) (hi' : i < NL.length),
      MfrEnv sem M E F Ls₁[i].1 NL[i]) :
    ∃ (kd : S4K 𝔸) (u'' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
      (Ps : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
        (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q))),
      StMvK M sem F c t kd q B N lb acc q' ∧ MFElR M sem E G F c τ Jr kd u u'' Ls₁ Ps ∧
      MFFr M sem E own G F Jr J c τ sd t ot u'' Ps (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') := by
  have hA' := hA
  obtain ⟨hlen, hR', -, -, -, hout'⟩ := hA'
  have hb := H.fwd.back
  have hN : (Env.liberal M sem E F).Named G :=
    Env.Named.liberal hb.w1 hb.pers hb.equiv hb.noInv hb.semEq hb.named H.fwd.fEq
  have hlen' : NL.length = Ls₁.length := by rw [hlen, List.length_map]
  have hiN : ∀ i, i < Ls₁.length → i < NL.length := fun i hi => by rw [hlen']; exact hi
  have hO : ∀ i (hi : i < Ls₁.length), OpaqueRd M sem F c Ls₁[i].1.2 Ls₁[i].2.r :=
    fun i hi => (hfr.i1 _ (List.getElem_mem hi)).real
  have hrel : ∀ i (hi : i < Ls₁.length), FRelOf sem (Env.liberal M sem E F)
      (Sound M sem (Env.liberal M sem E F)) (Tree.go c) u Ls₁[i].1.2 :=
    fun i hi => (hfr.rounds.rounds _ (List.mem_map_of_mem (List.getElem_mem hi))).rel
  have hrel' : ∀ i (hi : i < NL.length), FRelOf sem (Env.liberal M sem E F)
      (Sound M sem (Env.liberal M sem E F)) (Tree.go c) u' NL[i].2 :=
    fun i hi => (hR'.rounds _ (List.getElem_mem hi)).rel
  have hex := fun i (hi : i < Ls₁.length) => mfr_round_env hN (hO i hi)
    (frel_rdOpq hfr.rounds.known (hrel i hi)) (hper i hi (hiN i hi)) (hrel' i (hiN i hi))
  choose Rf hRf using hex
  have hold := proof_mfr_later_old hfr
  have hnew : ∀ i (hi : i < Ls₁.length) (a : 𝔸), a ∈ (Rf i hi).2.2.1.pool.dom ↔
      (∃ j < Ls₁.length, i < j ∧ a ∈ mfrP NL j) ∨ (a = t ∧ ∀ j < Ls₁.length, t ∉ mfrP NL j) :=
    fun i hi => proof_mfr_later_same (fun j _ _ => hpeq j)
      ⟨fun h j hj => by rw [hpeq j]; exact h j hj, fun h j hj => by rw [← hpeq j]; exact h j hj⟩
      (fun a => by rw [(hRf i hi).2]) (hold i hi)
  have hO' : ∀ i (hi : i < Ls₁.length), OpaqueRd M sem F c (NL[i]'(hiN i hi)).2 (Rf i hi) :=
    fun i hi => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩ := (hRf i hi).1
      exact h
  have hrout : ∀ i (hi : i < Ls₁.length), (Rf i hi).2.2.1.out = FMap.empty := by
    intro i hi
    refine proof_mfr_empty fun a ha => ?_
    have h1 := (mfr_opq_rest (hO' i hi)).2 ha
    rw [frel_rest_out (hrel' i (hiN i hi)), hout'] at h1
    simp [FMap.empty] at h1
  obtain ⟨Ps, hPsl, hPmap, hPs⟩ : ∃ Ps : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) ×
      (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
        (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q)),
      Ps.length = Ls₁.length ∧ Ps.map Prod.fst = NL ∧
      ∀ (i : ℕ) (hi : i < Ps.length) (hi' : i < Ls₁.length),
        Ps[i] = (NL[i]'(hiN i hi'), Rf i hi') :=
    ⟨List.ofFn fun j : Fin Ls₁.length => (NL[j.1]'(hiN j.1 j.2), Rf j.1 j.2), by simp,
      List.ext_getElem (by simp [hlen']) (fun i h1 h2 => by simp), fun i hi hi' => by simp⟩
  refine ⟨.env, u', Ps, hkd, ⟨⟨acc', hmv⟩, hPsl, fun i hi hi' => ?_⟩, ?_⟩
  · rw [hPs i hi' hi]
    refine mfr_mvRd (hRf i hi).1 (hper i hi (hiN i hi)).1 (fun s' zz p h => ?_) (hrout i hi)
      (fun h => by rw [(hRf i hi).2]; exact h) (fun _ => ?_)
    · rw [mfr_opq_eq (hO i hi), frel_out_none (hrel i hi)] at h
      cases h
    · rw [mfr_opq_eq (hO' i hi)]
      exact sf_fmap_empty (frel_out_none (hrel' i (hiN i hi)))
  · refine proof_mfr_fr' hfr.sdG (by rw [hPmap]; exact ⟨rfl, hA.2⟩) (fun i hi a => ?_) (fun p hp => ?_)
    · have hi' : i < Ls₁.length := by rw [← hPsl]; exact hi
      rw [hPs i hi hi', hnew i hi' a, hPmap, hPsl]
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hi' : i < Ls₁.length := by rw [← hPsl]; exact hi
      rw [hPs i hi hi']
      have h1 : (NL[i]'(hiN i hi')).1 = Ls₁[i].1.1 := (hper i hi' (hiN i hi')).1
      show G ⊆ (NL[i]'(hiN i hi')).1.D ∧ _ ∧ _
      rw [h1]
      exact hfr.startJ _ (List.getElem_mem hi')

theorem proof_mfr_rdEnv_now
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls₁ : List (RdL M sem E G F c τ Jr)} {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {q q' : (Env.goOn M sem E F (Tree.go c)).Q} {B N : Finset 𝔸}
    {lb : MvLbl 𝔸 W Fml (Y ⊕ A)} {z : Part 𝔸 W Fml} {acc : Bool} {l₀ : MvLbl 𝔸 W Fml Y}
    (hfr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls₁ (D, σr, q))
    (hF : FitsAt sem σr q.2.1 z) (hMv : Move sem σr q.2.1 lb σr' q'.2.1)
    (hfit : Fits sem σr' q'.2.1) (hd : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (ho : q'.1.out = FMap.empty) (hl : LRel NoRes lb l₀)
    (hbe : BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q') (hσo : σr.out = FMap.empty) :
    ∃ (u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
      (NL : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))) (acc' : Bool),
      (sys M sem (Env.liberal M sem E F)).move u acc' u' ∧
      MfrAfter sem M E G F J c t ot (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') u'
        (Ls₁.map Prod.fst) NL ∧
      (∀ j, mfrP NL j = mfrP (Ls₁.map Prod.fst) j) ∧
      ∀ (i : ℕ) (hi : i < Ls₁.length) (hi' : i < NL.length),
        MfrEnv sem M E F Ls₁[i].1 NL[i] := by
  obtain ⟨p₀, hp₀, v, hv, hv1, hv2⟩ := hfr.head
  have hvp : v = p₀.1.2 := hv.resolve_right fun h => h.2.1 hσo
  subst hvp
  obtain ⟨Lt, rfl⟩ : ∃ Lt, Ls₁ = p₀ :: Lt := by
    cases Ls₁ with
    | nil => simp at hp₀
    | cons a L =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp₀
      exact ⟨L, by rw [hp₀]⟩
  have hR0 := hfr.rounds.rounds p₀.1 (List.mem_map_of_mem List.mem_cons_self)
  obtain ⟨⟨st, Dv, σv, qv⟩, O⟩ := p₀
  simp only at hv2
  obtain ⟨rfl, rfl⟩ := hv2
  simp only at hv1 hR0
  obtain ⟨Du, σu, qu⟩ := u
  have hd' : Disjoint B (Dv ∪ supp (𝔸 := 𝔸) z.1) :=
    hd.mono_right (Finset.union_subset_union_left hv1)
  obtain ⟨σ', l', hFu, hmE, hmv', hfit', hdu, hvm, hrel'⟩ :=
    mfr_merge_env (F₀ := fun x : LibSt 𝔸 S W Fml Y E.Q => F x.env) hR0.rel hF hl hbe hMv hfit hd'
  simp only at hFu hmE hmv' hfit' hdu hrel' hvm
  have hmu : (sys M sem (Env.liberal M sem E F)).move (Du, σu, qu) acc
      (Du ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q'.2.2) := EMove.mk hFu hmE hmv' hfit' hdu
  obtain ⟨L', hRL', hCL', hfa⟩ := Colours.move hfr.rounds hfr.colours hFu hmE hmv' hfit' hdu
  change List.Forall₂ _ ((st, Dv, σr, q) :: Lt.map Prod.fst) L' at hfa
  obtain ⟨a, L'', h0, hfa', rfl⟩ := List.forall₂_cons_left_iff.1 hfa
  have hr : (sys M sem ((Env.liberal M sem E F).resume M sem (Tree.go c) fun x => F x.env)).Reach
      (Dv, σr, q) (Dv ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') :=
    Relation.ReflTransGen.single (Or.inr ⟨acc, hvm⟩)
  have hpool0 : σr'.pool = σr.pool := hMv.ids.1
  refine ⟨_, (st, (Dv ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q')) :: L'', acc, hmu,
    ⟨congrArg (· + 1) hfa'.length_eq.symm,
      Rounds.of_move hfr.rounds hmu fun e he => ?_,
      mfr_colours_head hCL' ?_, ⟨_, rfl, _, Or.inl rfl,
        Finset.union_subset_union_left (Finset.union_subset_union_left hv1), rfl⟩,
      by show t ∈ σ'.pool.dom; rw [hmv'.ids.1]; exact hfr.tin, ?_⟩, ?_, ?_⟩
  · rcases List.mem_cons.1 he with rfl | he
    · exact ⟨hR0.start, hR0.sup, hR0.fits, hR0.reach.trans hr, hR0.valid.reach hr, hrel'⟩
    · exact hRL'.rounds e (List.mem_cons_of_mem _ he)
  · obtain ⟨-, σ₁', x', -, -, he2, -, hp, -⟩ := h0
    rw [he2]
    exact hpool0.trans hp.symm
  · refine proof_mfr_empty fun b hb => ?_
    rw [← frel_rest_out hrel'] at hb
    change b ∈ q'.1.out.dom at hb
    rw [ho] at hb
    simp [FMap.empty] at hb
  · refine proof_mfr_P_forall₂ (List.Forall₂.cons hpool0 (hfa'.imp fun e e' h => ?_))
    obtain ⟨-, σ₁', x', -, -, he2, -, hp, -⟩ := h
    rw [he2]
    exact hp
  · have hall : List.Forall₂ (MfrEnv sem M E F) (List.map Prod.fst (⟨(st, Dv, σr, q), O⟩ :: Lt))
        ((st, (Dv ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q')) :: L'') := by
      rw [List.map_cons]
      refine List.Forall₂.cons ⟨rfl, B, N, z, lb, l₀, acc, q', hF, hl, hbe, hMv, hd', rfl⟩
        (hfa'.imp fun e e' h => ?_)
      obtain ⟨h1, σ₁', x', l₁, l₀', he2, hD, -, -, hF₁, hl₁, -, hbe₁, hm₁⟩ := h
      refine ⟨h1, B, N, z, l₁, l₀', acc, x', hF₁, hl₁, hbe₁, ?_, ?_, ?_⟩
      · rw [he2]
        exact hm₁
      · rw [hD]
        exact hdu
      · rw [he2, hD]
        rfl
    intro i hi hi'
    have := proof_mfr_forall₂_idx hall i (by simpa using hi) hi'
    rwa [List.getElem_map] at this

theorem proof_mfRealOk_of (hT : MfrRdThrOk sem M E own G Rs F Jr J J' sd c c' τ)
    (hE : MfrRdEnvOk sem M E own G Rs F Jr J J' sd c c' τ) :
    MFRealOk sem M E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls₁ D σr σr' q q' B N lb z acc hfr hrd hF hmv hMv hfit hd _ ho hkp ho' hnc
  rcases id hmv with ⟨hrs, -⟩ | ⟨l₀, hl, hbe⟩
  · cases hrs with
    | @thr x x' _ _ _ l₀ hl hbs =>
      cases hbs with
      | @mk σ₂ σ₂' g₁ g₁' q₀ s _ _ _ hst hbj =>
        obtain ⟨n, u', NL, hn0, hstep, hA, ⟨hn, hsn⟩, hpeq, htn, hper⟩ :=
          hT H t ot u Ls₁ D σr σr' (σ₂, g₁, q₀) (σ₂', g₁', q₀) B N lb z acc s l₀ hfr hrd hF hmv
            hMv hfit hd ho hkp ho' hl hst rfl
        exact proof_mfr_thr_asm H hfr ⟨hn0, l₀, hl, BsThr.mk hst hbj⟩ hstep hA hn hsn hpeq htn hper
    | resume _ _ _ => exact absurd rfl (hnc _ _ _ _)
  · obtain ⟨u', NL, acc', hmu, hA, hpeq, hper⟩ :=
      hE H t ot u Ls₁ D σr σr' q q' B N lb z acc l₀ hfr hF hmv hMv hfit hd ho hkp ho' hnc hl hbe
    exact proof_mfr_env_asm H hfr ⟨l₀, hl, hbe⟩ hmu hA hpeq hper

theorem proof_mfrRdEnvOk (hL : MfrRdEnvLagOk sem M E own G Rs F Jr J J' sd c c' τ) :
    MfrRdEnvOk sem M E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls₁ D σr σr' q q' B N lb z acc l₀ hfr hF hmv hMv hfit hd ho hkp ho' hnc hl hbe
  by_cases hσo : σr.out = FMap.empty
  · exact proof_mfr_rdEnv_now hfr hF hMv hfit hd ho hl hbe hσo
  · exact hL H t ot u Ls₁ D σr σr' q q' B N lb z acc l₀ hfr hF hmv hMv hfit hd ho hkp ho' hnc hl hbe
      hσo

theorem proof_mfRealOk (hT : MfrRdThrOk sem M E own G Rs F Jr J J' sd c c' τ)
    (hL : MfrRdEnvLagOk sem M E own G Rs F Jr J J' sd c c' τ) :
    MFRealOk sem M E own G Rs F Jr J J' sd c c' τ :=
  proof_mfRealOk_of hT (proof_mfrRdEnvOk hL)

end

end SSA.V7f394f5c.SC.Pool

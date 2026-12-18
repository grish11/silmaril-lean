module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KOpqA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarry.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KRdOpq.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCarryK
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V76b54c82.SC.Pool (RdL roundEnv_liberal_part_start)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (roundF slotOwn)

section

variable {L : Type*} [SepAlg L]

theorem proof_kl_split_sub {ι : Type*} [DecidableEq ι] {f : ι → L} {s t : Finset ι} {x : L}
    (hts : t ⊆ s) (hx : BigJoin f s x) : ∃ y z, BigJoin f t y ∧ Join y z x := by
  rw [← Finset.union_sdiff_of_subset hts] at hx
  obtain ⟨a, b, ha, -, hj⟩ := BigJoin.split Finset.disjoint_sdiff hx
  exact ⟨a, b, ha, hj⟩

theorem proof_kl_rest {σj Bj ρj s2j U σi ρi Bi s2i a c : L}
    (h1 : Join σj s2j U) (h2 : Join ρj Bj s2j) (h3 : Join σi s2i U) (h4 : Join ρi Bi s2i)
    (h5 : Join σi ρi a) (h6 : Join c a ρj) : ∃ rj, Join σj Bj rj ∧ Join rj c Bi := by
  obtain ⟨cB, hcB, haCB⟩ := join_assoc (join_comm h6) h2
  obtain ⟨X, hX, haX⟩ := join_assoc haCB (join_comm h1)
  obtain ⟨a', ha', ha'B⟩ := join_assoc' h3 h4
  obtain rfl := join_func h5 ha'
  obtain rfl : X = Bi := join_cancel (join_comm haX) (join_comm ha'B)
  exact join_assoc' (join_comm hX) (join_comm hcB)

theorem proof_kl_sub {lL gBj y g σj xs yb Bj xb gBi yc Bi xc rj c xsb xd : L}
    (hg : Join gBj y g) (hy : Join σj xs y) (hgBj : Join lL yb gBj) (hyb : Join Bj xb yb)
    (hgi : Join lL yc gBi) (hyc : Join Bi xc yc) (hBi : Join rj c Bi) (hrj : Join σj Bj rj)
    (hxc : Join xsb xd xc) (hxsb : Join xs xb xsb) : Sub g gBi := by
  obtain ⟨P, Q, hP, -, hPQ⟩ := join_inter hBi hxc hyc
  obtain ⟨P1, P2, h1, h2, hP12⟩ := join_inter hrj hxsb hP
  obtain rfl := join_func h1 hy
  obtain rfl := join_func h2 hyb
  obtain ⟨LP, hLP, hLPQ⟩ := join_assoc' hgi hPQ
  obtain ⟨hf, hhf, hhfy⟩ := join_assoc' hLP (join_comm hP12)
  obtain rfl := join_func hhf hgBj
  obtain rfl := join_func hhfy hg
  exact ⟨Q, join_comm hLPQ⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

theorem proof_kl_po_left {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} (h : Split σ σ₁ σ₂) {s : 𝔸}
    (hs : s ∈ σ.pool.dom ∪ σ.out.dom) (hk : s ∈ σ₁.tok.dom) : s ∈ σ₁.pool.dom ∪ σ₁.out.dom := by
  by_contra hn
  have h2 : s ∈ σ₂.pool.dom ∪ σ₂.out.dom := by
    simp only [Finset.mem_union] at hs hn ⊢
    rcases hs with hs | hs
    · exact Or.inl ((h.pool.mem_dom.1 hs).resolve_left fun h' => hn (Or.inl h'))
    · exact Or.inr ((h.out.mem_dom.1 hs).resolve_left fun h' => hn (Or.inr h'))
  obtain ⟨Q, hQ⟩ := FMap.mem_dom_iff.1 hk
  rw [h.tokL s h2] at hQ
  cases hQ

theorem proof_kl_po_right {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} (h : Split σ σ₁ σ₂) {s : 𝔸}
    (hs : s ∈ σ.pool.dom ∪ σ.out.dom) (hk : s ∈ σ₂.tok.dom) : s ∈ σ₂.pool.dom ∪ σ₂.out.dom := by
  by_contra hn
  have h1 : s ∈ σ₁.pool.dom ∪ σ₁.out.dom := by
    simp only [Finset.mem_union] at hs hn ⊢
    rcases hs with hs | hs
    · exact Or.inl ((h.pool.mem_dom.1 hs).resolve_right fun h' => hn (Or.inl h'))
    · exact Or.inr ((h.out.mem_dom.1 hs).resolve_right fun h' => hn (Or.inr h'))
  obtain ⟨Q, hQ⟩ := FMap.mem_dom_iff.1 hk
  rw [h.tokR s h1] at hQ
  cases hQ

theorem proof_kl_tok_right {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} (h : Split σ σ₁ σ₂) {s : 𝔸}
    (hs : s ∈ σ₂.pool.dom ∪ σ₂.out.dom) (hk : s ∈ σ.tok.dom) : s ∈ σ₂.tok.dom := by
  refine (h.tok.mem_dom.1 hk).resolve_left fun h1 => ?_
  obtain ⟨Q, hQ⟩ := FMap.mem_dom_iff.1 h1
  rw [h.tokL s hs] at hQ
  cases hQ

theorem proof_kl_out_B {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {σ₂ ρ B : Cfg 𝔸 S W Fml X} (h : Split σ₂ ρ B) (hρ : ρ.out = FMap.empty) :
    B.out.dom = σ₂.out.dom := by
  ext s
  refine ⟨fun hs => h.out.dom_right hs, fun hs => ?_⟩
  rcases h.out.mem_dom.1 hs with h1 | h1
  · rw [hρ] at h1
    simp at h1
  · exact h1

theorem proof_kl_frel {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) :
    ∃ ρ₁ : Cfg 𝔸 S W Fml Y, PRel (Cont d) NoRes v.2.1 ρ₁ ∧ Split u.2.1 ρ₁ v.2.2.1 ∧
      v.2.2.2.2 = u.2.2 := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨ρ₁, hP, hJ, -⟩ := h
  cases hJ with
  | mk hsp _ _ _ _ => exact ⟨ρ₁, hP, hsp, rfl⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}

theorem proof_kl_cut {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r) {p : RdL M sem E G F c τ Jr}
    (hp : p ∈ Ls) :
    ∃ (ρ₁ ρ B : Cfg 𝔸 S W Fml Y) (gB : Part 𝔸 W Fml),
      ρ₁.pool.dom = p.1.2.2.1.pool.dom ∧ ρ₁.tok = p.1.2.2.1.tok ∧ ρ₁.rest = p.1.2.2.1.rest ∧
      ρ₁.slots = p.1.2.2.1.slots ∧ (∀ g, ρ₁.part g = p.1.2.2.1.part g) ∧
      (∀ a, ρ₁.out.val a = none) ∧ (∀ a, p.1.2.2.1.out.val a = none) ∧
      Split u.2.1 ρ₁ p.1.2.2.2.1 ∧ Split p.1.2.2.2.1 ρ B ∧
      BigJoin (B.part ((Env.liberal M sem E F).part u.2.2)) B.slots gB ∧
      p.2.r.2.1 = p.1.2.2.1 ∧ p.2.r.2.2.1 = ρ ∧
      (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part p.2.r.2.2.2.2 = gB ∧
      ρ.out = FMap.empty ∧ p.1.2.2.2.1.out.dom = u.2.1.out.dom := by
  have hO := hFr.i1 p hp
  have hR := (hFr.rounds.rounds p.1 (List.mem_map_of_mem hp)).rel
  obtain ⟨ρ, B, gB, hsp, hbj, -, hr1, hr2⟩ := hO.real
  have hro : p.2.r.2.2.1.out = FMap.empty := hO.fwd.toFwdAtW.restOut
  have hout := frel_out_none hR
  obtain ⟨ρ₁, hP, hsp₁, hq⟩ := proof_kl_frel hR
  rw [hq] at hbj
  refine ⟨ρ₁, ρ, B, gB, hP.pool.dom_eq, hP.tok, hP.rest, hP.slots_eq, hP.part_eq,
    fun a => hP.out.none_left (hout a), hout, hsp₁, hsp, hbj, hr1, by rw [hr2], ?_, ?_,
    frel_rest_out hR⟩
  · rw [hr2]
    exact roundEnv_liberal_part_start F gB B _
  · rw [hr2] at hro
    exact hro

theorem proof_s4EnvLaterOk : S4EnvLaterOk M sem E own G F Jr J sd c τ := by
  intro t ot u Ls r hFr hTk hRc L₁ L₂ pj hL pi hpi g hg
  have hpjL : pj ∈ Ls := by rw [hL]; simp
  have hpiL : pi ∈ Ls := by rw [hL]; simp [hpi]
  obtain ⟨A₀, B₀, hL₂⟩ := List.append_of_mem hpi
  have hLi : Ls = (L₁ ++ pj :: A₀) ++ pi :: B₀ := by rw [hL, hL₂]; simp
  have hap : ∀ p' ∈ L₂, Disjoint pj.1.2.2.1.pool.dom p'.1.2.2.1.pool.dom := by
    have h := hFr.colours.apart
    rw [List.pairwise_map, hL, List.pairwise_append] at h
    exact (List.pairwise_cons.1 h.2.1).1
  have hB₀ : ∀ p' ∈ B₀, p' ∈ L₂ := fun p' hp' => by rw [hL₂]; simp [hp']
  obtain ⟨ρ₁j, ρj, Bj, gBj, hdomj, htokj, hrestj, hslotsj, hpartj, hρ₁jout, houtj, hoj, hij,
    hbjj, hr1j, hr2j, hgBj, hroj, hrdj⟩ := proof_kl_cut hFr hpjL
  obtain ⟨ρ₁i, ρi, Bi, gBi, hdomi, -, hresti, -, -, -, -, hoi, hii, hbji,
    hr1i, hr2i, hgBi, hroi, hrdi⟩ := proof_kl_cut hFr hpiL
  rw [hgBi]
  rw [hgBj, hr1j] at hg
  have hlatj := hFr.later L₁ L₂ pj hL
  have hlati := hFr.later _ _ pi hLi

  have hinBi : ∀ s, s ∈ u.2.1.pool.dom → s ∉ pi.1.2.2.1.pool.dom → s ∉ ρi.pool.dom →
      s ∈ Bi.pool.dom := by
    intro s hs h1 h2
    rcases hoi.pool.mem_dom.1 hs with h | h
    · rw [hdomi] at h
      exact absurd h h1
    · exact (hii.pool.mem_dom.1 h).resolve_left h2
  have hthr : ∀ s, s ∈ pj.1.2.2.1.pool.dom ∨ s ∈ Bj.pool.dom → s ∈ Bi.pool.dom := by
    rintro s (hs | hs)
    · have hs₁ : s ∈ ρ₁j.pool.dom := by rw [hdomj]; exact hs
      refine hinBi s (hoj.pool.dom_left hs₁) (Finset.disjoint_left.1 (hap pi hpi) hs)
        fun hρ => ?_
      rcases (hlati s).1 (by rw [hr2i]; exact hρ) with ⟨p', hp', hs'⟩ | ⟨rfl, -, hn⟩
      · exact Finset.disjoint_left.1 (hap p' (hB₀ p' hp')) hs hs'
      · exact hn pj hpjL hs
    · have hnρ : s ∉ ρj.pool.dom := fun h => Finset.disjoint_left.1 hij.pool.disjoint h hs
      have hn : ¬ ((∃ p' ∈ L₂, s ∈ p'.1.2.2.1.pool.dom) ∨
          (s = t ∧ t ∈ u.2.1.pool.dom ∧ ∀ p' ∈ Ls, t ∉ p'.1.2.2.1.pool.dom)) := fun h => by
        have := (hlatj s).2 h
        rw [hr2j] at this
        exact hnρ this
      refine hinBi s (hoj.pool.dom_right (hij.pool.dom_right hs))
        (fun h => hn (Or.inl ⟨pi, hpi, h⟩)) fun hρ => ?_
      rcases (hlati s).1 (by rw [hr2i]; exact hρ) with ⟨p', hp', hs'⟩ | h
      · exact hn (Or.inl ⟨p', hB₀ p' hp', hs'⟩)
      · exact hn (Or.inr h)

  have hBoutj : Bj.out.dom = u.2.1.out.dom := (proof_kl_out_B hij hroj).trans hrdj
  have hBouti : Bi.out.dom = u.2.1.out.dom := (proof_kl_out_B hii hroi).trans hrdi

  have hpoU : ∀ s, s ∈ Bi.pool.dom ∪ Bi.out.dom → s ∈ u.2.1.tok.dom → s ∈ Bi.tok.dom := by
    intro s hs hk
    have h2 : s ∈ pi.1.2.2.2.1.pool.dom ∪ pi.1.2.2.2.1.out.dom := by
      simp only [Finset.mem_union] at hs ⊢
      exact hs.imp (fun h => hii.pool.dom_right h) (fun h => hii.out.dom_right h)
    exact proof_kl_tok_right hii hs (proof_kl_tok_right hoi h2 hk)
  have htok : ∀ s, s ∈ ρ₁j.tok.dom ∨ s ∈ Bj.tok.dom → s ∈ Bi.tok.dom := by
    intro s hs
    have hkU : s ∈ u.2.1.tok.dom :=
      hs.elim (fun h => hoj.tok.dom_left h) (fun h => hoj.tok.dom_right (hij.tok.dom_right h))
    have hU := hTk hkU
    refine hpoU s ?_ hkU
    rcases hs with hs | hs
    · rcases Finset.mem_union.1 (proof_kl_po_left hoj hU hs) with h | h
      · exact Finset.mem_union_left _ (hthr s (Or.inl (by rw [← hdomj]; exact h)))
      · exact absurd h (FMap.not_mem_dom_iff.2 (hρ₁jout s))
    · have h1 := proof_kl_po_right hoj hU (hij.tok.dom_right hs)
      rcases Finset.mem_union.1 (proof_kl_po_right hij h1 hs) with h | h
      · exact Finset.mem_union_left _ (hthr s (Or.inr h))
      · exact Finset.mem_union_right _ (by rw [hBouti, ← hBoutj]; exact h)

  set lL := (Env.liberal M sem E F).part u.2.2 with hlL
  set f := u.2.1.part lL with hf
  set σj := pj.1.2.2.1 with hσj
  set Sj := ((σj.slots.filter fun i => slotOwn i).erase .env).erase .rest with hSj
  have hSjc : Sj ⊆ ρ₁j.core := by
    intro i hi
    obtain ⟨hir, hi⟩ := Finset.mem_erase.1 hi
    obtain ⟨hie, hi⟩ := Finset.mem_erase.1 hi
    refine Finset.mem_erase.2 ⟨hir, Finset.mem_erase.2 ⟨hie, ?_⟩⟩
    rw [hslotsj]
    exact (Finset.mem_filter.1 hi).1
  obtain ⟨y, hy, hgy⟩ := hg.take (Finset.mem_filter.2 ⟨Cfg.env_mem_slots, rfl⟩)
  obtain ⟨xs, hxs, hrx⟩ := hy.take (Finset.mem_erase.2 ⟨by simp,
    Finset.mem_filter.2 ⟨Cfg.rest_mem_slots, rfl⟩⟩)
  have hxs' : BigJoin f Sj xs := hxs.congr fun i hi => by
    rw [← hpartj]
    exact (hoj.part_left lL gBj (hSjc hi)).symm
  obtain ⟨xb, yb, hxb, hyb, hgb⟩ := Cfg.prod_iff.1 hbjj
  have hxb' : BigJoin f Bj.core xb := hxb.congr fun i hi => by
    have hi' : i ∈ pj.1.2.2.2.1.core := by rw [hij.core_eq]; exact Finset.mem_union_right _ hi
    rw [← hij.part_right lL lL hi]
    exact (hoj.part_right lL lL hi').symm
  obtain ⟨xc, yc, hxc, hyc, hgc⟩ := Cfg.prod_iff.1 hbji
  have hxc' : BigJoin f Bi.core xc := hxc.congr fun i hi => by
    have hi' : i ∈ pi.1.2.2.2.1.core := by rw [hii.core_eq]; exact Finset.mem_union_right _ hi
    rw [← hii.part_right lL lL hi]
    exact (hoi.part_right lL lL hi').symm
  have hdisj : Disjoint Sj Bj.core := by
    refine (hoj.core_disj.mono_left hSjc).mono_right fun i hi => ?_
    rw [hij.core_eq]
    exact Finset.mem_union_right _ hi
  have hsub : Sj ∪ Bj.core ⊆ Bi.core := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨hir, hi⟩ := Finset.mem_erase.1 hi
      obtain ⟨hie, hi⟩ := Finset.mem_erase.1 hi
      obtain ⟨hi, hio⟩ := Finset.mem_filter.1 hi
      cases i with
      | thr s => exact Cfg.mem_core_thr.2 (hthr s (Or.inl (Cfg.thr_mem_slots.1 hi)))
      | tok s =>
        refine Cfg.mem_core_tok.2 (htok s (Or.inl ?_))
        rw [htokj]
        exact Cfg.tok_mem_slots.1 hi
      | lock ℓ => exact absurd hio (by delta slotOwn; simp)
      | ent a => exact absurd hio (by delta slotOwn; simp)
      | out s =>
        exact absurd (Cfg.out_mem_slots.1 hi) (FMap.not_mem_dom_iff.2 (houtj s))
      | rest => exact absurd rfl hir
      | env => exact absurd rfl hie
    · cases i with
      | thr s => exact Cfg.mem_core_thr.2 (hthr s (Or.inr (Cfg.mem_core_thr.1 hi)))
      | tok s => exact Cfg.mem_core_tok.2 (htok s (Or.inr (Cfg.mem_core_tok.1 hi)))
      | lock ℓ =>
        have h := Cfg.mem_core_lock.1 hi
        rw [hij.lk_right] at h
        simp at h
      | ent a =>
        have h := Cfg.mem_core_ent.1 hi
        rw [hij.th_right] at h
        simp at h
      | out s =>
        refine Cfg.mem_core_out.2 ?_
        rw [hBouti, ← hBoutj]
        exact Cfg.mem_core_out.1 hi
      | rest => exact absurd hi Cfg.rest_not_mem_core
      | env => exact absurd hi Cfg.env_not_mem_core
  obtain ⟨xsb, xd, hxsb, hxd⟩ := proof_kl_split_sub hsub hxc'
  obtain ⟨x1, x2, h1, h2, hx12⟩ := BigJoin.split hdisj hxsb
  obtain rfl := h1.func hxs'
  obtain rfl := h2.func hxb'

  obtain ⟨a, ha, cR, hcR⟩ := hRc L₁ L₂ pj hL pi hpi
  rw [hr1i, hr2i] at ha
  rw [hr2j] at hcR
  have h1r : Join σj.rest pj.1.2.2.2.1.rest u.2.1.rest := by rw [← hrestj]; exact hoj.rest
  have h3r : Join pi.1.2.2.1.rest pi.1.2.2.2.1.rest u.2.1.rest := by rw [← hresti]; exact hoi.rest
  obtain ⟨rj, hrj, hrjc⟩ := proof_kl_rest h1r hij.rest h3r hii.rest ha hcR
  exact proof_kl_sub hgy hrx hgb hyb hgc hyc hrjc hrj hxd hx12

end

end SSA.V7f394f5c.SC.Pool

module

public import Silmaril.SSA.FixedFrame.Defs
import Silmaril.Proofs.SSA.FixedFrame.Pools
import Silmaril.SSA.Krishnaswami.Run.Prefix.Thms

/-!
# Fixed-frame agreement beside a persistent peer

The raw-pool sequentialization below adapts Neel Krishnaswami's proofs of
`Sched.exitsD_inter_seq` and `Sched.out_inter_seq` in *ssa-v2*,
`lean/SSA/Par/{Seq,SeqDiv}.lean`. Silmaril adds the replacement argument for
§7.4(c) of `notes/lab-assertions-par.md`. See `NOTICES/KrishnaswamiSSA`.
-/

public section
universe u
namespace SSA.FixedFrame.Proofs
open Nom SepAlg Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
  {c c' : Tree S.R X} {t : Tree S.R Y} {D : Finset 𝔸} {h k u r w : W}
  {L L' : Tree S.R X → W → Prop} {J : Tree S.R Y → W → Prop}

/-- Keep the peer in the first result slot, but run the local thread first. -/
private noncomputable abbrev serial (t : Tree S.R Y) (c : Tree S.R X) :=
  c.bind fun x => t.bind fun y => Tree.ret (y, x)

private theorem exit_names (hI : M.NoInvent) (g : Known D t c w)
    {B : Finset 𝔸} {x : X} {v : W} (he : M.ExitsD D c w B x v) :
    supp x ⊆ D ∪ B ∧ supp v ⊆ D ∪ B := by
  have hs := he.exits.supp_subset_union hI g.s₂
  rw [supp_prod, Finset.union_eq_left.mpr g.sw, Finset.union_subset_iff] at hs
  exact hs

private theorem exitsD_serial (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hJ : M.PersInv J) (hL : M.LocalInv L) (ht : J t k) (hc : L c h)
    (hu : Join h u r) (hw : Join k r w) (g : Known D t c w)
    {B : Finset 𝔸} {y : Y} {x : X} {v : W} :
    M.PExits D t c w B y x v ↔ M.ExitsD D (serial t c) w B (y, x) v := by
  rw [pExits_iff_seq hI hW hJ hL ht hc hu hw g.s₁ g.s₂
    (Finset.union_subset (Finset.union_subset subset_rfl subset_rfl) g.sw)]
  constructor
  · rintro ⟨Bc, Bt, z, ec, et, rfl⟩
    refine ec.bind (funSupports_seqImage g.s₁) ?_
    have hs := (exit_names hI g ec).1
    have hr : FunSupports (↑(D ∪ Bc) : Set 𝔸)
        (fun y : Y => (Tree.ret (y, x) : Tree S.R (Y × X))) :=
      fun π hπ => funSupports_pairRet x π (fun a ha => hπ a (hs ha))
    simpa only [Finset.union_empty] using et.bind hr (ExitsD.ret _ (y, x) v)
  · intro he
    obtain ⟨Bc, x', z, _, ec, enext, rfl⟩ := he.of_bind hI c rfl g.s₂ g.sw
    obtain ⟨Bt, y', _, _, et, eret, rfl⟩ := enext.of_bind hI t rfl
      (Known.sup_mono g.s₁ Finset.subset_union_left) (exit_names hI g ec).2
    obtain ⟨rfl, eq, rfl⟩ := M.exits_ret_iff.mp eret.exits
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨Bc, Bt, z, ec, et, by rw [Finset.union_empty]⟩

/-- Freshen a serial run before splitting it. Its restricted outcome stays the same. -/
private theorem exits_serial (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hJ : M.PersInv J) (hL : M.LocalInv L) (ht : J t k) (hc : L c h)
    (hu : Join h u r) (hw : Join k r w) (g : Known D t c w) (o : Res 𝔸 ((Y × X) × W)) :
    M.PExitsTo D t c w o ↔ M.ExitsTo (serial t c) w o := by
  constructor
  · rintro ⟨B, y, x, v, he, rfl⟩
    exact ⟨B, (y, x), v, ((exitsD_serial hI hW hJ hL ht hc hu hw g).mp he).exits, rfl⟩
  · rintro ⟨_, _, _, he, rfl⟩
    obtain ⟨B, ⟨y, x⟩, v, he', eq⟩ := he.exitsD hE D
    exact ⟨B, y, x, v, (exitsD_serial hI hW hJ hL ht hc hu hw g).mpr he', eq⟩

private theorem div_serial (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hJ : M.PersInv J) (hL : M.LocalInv L) (hn : M.Unblocked L)
    (ht : J t k) (hc : L c h) (hu : Join h u r) (hw : Join k r w) (g : Known D t c w) :
    M.PDiv D t c w ↔ M.Diverges (serial t c) w := by
  have hs : Supports (↑D : Set 𝔸) (serial t c) := by
    simpa only [Set.union_self] using Tree.supports_bind g.s₂ (funSupports_seqImage g.s₁)
  exact ⟨fun hd => hd.seq hE hI hW hJ hL hn ht hc hu hw g.s₁ g.s₂ g.sw,
    fun hd => (hd.divD hE hI hs D).pDiv_of_seq hI g.s₁ g.s₂ g.sw⟩

/-- A fault would erase all observations in `out`. The local exit preserves the
peer's part, so the peer remains safe even with the new frame. -/
private theorem safe_serial (hE : M.Equivariant) (hJ : M.PersInv J) (hL : M.LocalInv L)
    (ht : J t k) (hc : L c h) (hu : Join h u r) (hw : Join k r w) (g : Known D t c w) :
    ¬ M.Faults (serial t c) w := by
  intro hf
  obtain ⟨_, hu', hw'⟩ := join_swap hu hw
  rcases Halts.of_bind hE (fun π a v h => hE.fault π a v h) g.s₂
      ((faults_iff_halts M _ _).mp hf) ∅ with h | ⟨_, x, _, ec, _, hnext⟩
  · exact hL.persInv.not_faults hc hw' ((faults_iff_halts M _ _).mpr h)
  · obtain ⟨_, he⟩ := hL.exits_frame ec hc hw'
    obtain ⟨_, _, hj⟩ := join_swap hu' he
    rcases Halts.of_bind hE (fun π a v h => hE.fault π a v h) g.s₁ hnext ∅ with
      h | ⟨_, y, _, _, _, hret⟩
    · exact hJ.not_faults ht hj ((faults_iff_halts M _ _).mpr h)
    · exact M.not_faults_ret ((faults_iff_halts M _ _).mpr hret)

theorem par_congr_at (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : M.LocalInv L) (hL' : M.LocalInv L') (hn : M.Unblocked L) (hn' : M.Unblocked L')
    (hJ : M.PersInv J) (hc : L c h) (hc' : L' c' h) (ht : J t k)
    (hu : Join k u r) (hw : Join h r w) (g : Known D c t w) (sc' : Supports (↑D : Set 𝔸) c')
    (eq : M.out c w = M.out c' w) : PoolAgree M D c t c' t w := by
  have e : M.out (serial t c) w = M.out (serial t c') w :=
    out_bind_congr hE hI g.s₁ sc' (funSupports_seqImage g.s₂) eq
  obtain ⟨_, hu', hw'⟩ := join_swap hu hw
  have g₁ : Known D t c w := ⟨g.s₂, g.s₁, g.sw⟩
  have g₂ : Known D t c' w := ⟨g.s₂, sc', g.sw⟩
  obtain ⟨he, hd⟩ := (out_eq_iff.mp e).2 (safe_serial hE hJ hL ht hc hu' hw' g₁)
  apply swap
  refine ⟨fun _ _ _ hr => hr.safe hJ hL.persInv ht hc hu' hw',
    fun _ _ _ hr => hr.safe hJ hL'.persInv ht hc' hu' hw', ?_, ?_⟩
  · intro o
    rw [exits_serial hE hI hW hJ hL ht hc hu' hw' g₁,
      exits_serial hE hI hW hJ hL' ht hc' hu' hw' g₂, he]
  · rw [div_serial hE hI hW hJ hL hn ht hc hu' hw' g₁,
      div_serial hE hI hW hJ hL' hn' ht hc' hu' hw' g₂, hd]

theorem par_congr (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : M.LocalInv L) (hL' : M.LocalInv L') (hn : M.Unblocked L) (hn' : M.Unblocked L')
    (hc : L c h) (hc' : L' c' h) {s : Finset 𝔸} (sc : Supports (↑s : Set 𝔸) c)
    (sc' : Supports (↑s : Set 𝔸) c') (ha : M.Agree c c' {h}) : Beside M s c c' h := by
  intro Y _ J hJ t k u r w ht hu hw D hs st sw
  exact par_congr_at hE hI hW hL hL' hn hn' hJ hc hc' ht hu hw
    ⟨Known.sup_mono sc hs, st, sw⟩ (Known.sup_mono sc' hs) (ha h rfl r w hw)

theorem agree_inter (𝒮 : M.Sched) (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : M.LocalInv L) (hL' : M.LocalInv L') (hn : M.Unblocked L) (hn' : M.Unblocked L')
    (hJ : M.PersInv J) {P Q : Set W} (hc : ∀ h ∈ P, L c h) (hc' : ∀ h ∈ P, L' c' h)
    (ht : ∀ k ∈ Q, J t k) {s : Finset 𝔸} (sc : Supports (↑s : Set 𝔸) c)
    (sc' : Supports (↑s : Set 𝔸) c') (st : Supports (↑s : Set 𝔸) t) (ha : M.Agree c c' P) :
    M.Agree (𝒮.inter c t) (𝒮.inter c' t) (star P Q) ∧
      M.Agree (𝒮.inter t c) (𝒮.inter t c') (star P Q) := by
  have both : ∀ v ∈ star P Q, ∀ u w, Join v u w →
      M.out (𝒮.inter c t) w = M.out (𝒮.inter c' t) w ∧
      M.out (𝒮.inter t c) w = M.out (𝒮.inter t c') w := by
    rintro v ⟨h, k, hp, hq, hj⟩ u w hw
    obtain ⟨r, hu, hr⟩ := join_assoc hj hw
    have g : Known (s ∪ supp w) c t w :=
      ⟨Known.sup_mono sc Finset.subset_union_left, Known.sup_mono st Finset.subset_union_left,
        Finset.subset_union_right⟩
    have g' : Known (s ∪ supp w) c' t w := ⟨Known.sup_mono sc' Finset.subset_union_left, g.s₂, g.sw⟩
    have e := par_congr_at hE hI hW hL hL' hn hn' hJ (hc h hp) (hc' h hp) (ht k hq)
      hu hr g g'.s₁ (ha h hp r w hr)
    exact ⟨inter e 𝒮 hE hI g g', inter (swap e) 𝒮 hE hI ⟨g.s₂, g.s₁, g.sw⟩ ⟨g.s₂, g'.s₁, g.sw⟩⟩
  exact ⟨fun v hv u w hj => (both v hv u w hj).1, fun v hv u w hj => (both v hv u w hj).2⟩

end SSA.FixedFrame.Proofs

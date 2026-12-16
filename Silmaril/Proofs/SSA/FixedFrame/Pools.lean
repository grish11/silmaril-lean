module

public import Silmaril.SSA.FixedFrame.Defs
public import Silmaril.SSA.Krishnaswami.Par.AlongNom.Thms

/-! Silmaril proofs about the pool and scheduler of Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

public section
universe u
namespace SSA.FixedFrame.Proofs
open Nom SepAlg Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
  {c c' : Tree S.R X} {t t' : Tree S.R Y} {D : Finset 𝔸} {w : W}

/-- Exchanging the result slots preserves the permutation witness and the set of
names on which the private-name condition must hold. -/
private theorem swap_mk {B B' : Finset 𝔸} {x x' : X} {y y' : Y} {v v' : W}
    (he : Res.mk B ((x, y), v) = Res.mk B' ((x', y'), v')) :
    Res.mk B ((y, x), v) = Res.mk B' ((y', x'), v') := by
  obtain ⟨π, he, hn⟩ := Res.mk_eq_mk.mp he
  refine Res.mk_eq_mk.mpr ⟨π, congrArg (fun p : (X × Y) × W => (p.1.swap, p.2)) he, ?_⟩
  simpa only [supp_prod, Finset.union_comm] using hn

private theorem swap_exits (he : ∀ o, M.PExitsTo D c t w o → M.PExitsTo D c' t' w o)
    {o : Res 𝔸 ((Y × X) × W)} (hp : M.PExitsTo D t c w o) :
    M.PExitsTo D t' c' w o := by
  obtain ⟨B, y, x, v, hr, rfl⟩ := hp
  obtain ⟨B', x', y', v', hr', eq⟩ := he _ ⟨B, x, y, v, hr.swap, rfl⟩
  exact ⟨B', y', x', v', hr'.swap, swap_mk eq⟩

theorem swap (ha : PoolAgree M D c t c' t' w) : PoolAgree M D t c t' c' w where
  safe := fun _ _ _ hr => (ha.safe _ _ _ hr.swap).symm
  safe' := fun _ _ _ hr => (ha.safe' _ _ _ hr.swap).symm
  exits := fun _ => ⟨swap_exits (fun o => (ha.exits o).mp), swap_exits (fun o => (ha.exits o).mpr)⟩
  div := ⟨fun hd => (ha.div.mp hd.swap).swap, fun hd => (ha.div.mpr hd.swap).swap⟩

private theorem inter_div (𝒮 : M.Sched) (hE : M.Equivariant) (hI : M.NoInvent)
    (g : Known D c t w) : M.Diverges (𝒮.inter c t) w ↔ M.PDiv D c t w := by
  have hs : Supports (↑D : Set 𝔸) (𝒮.inter c t) := fun π hπ => by
    rw [𝒮.smul_inter, g.s₁ π hπ, g.s₂ π hπ]
  exact ⟨fun hd => 𝒮.pDiv_of_divD hI (hd.divD hE hI hs D) g,
    fun hd => (𝒮.divD_of_pDiv hI hd g).diverges⟩

theorem inter (ha : PoolAgree M D c t c' t' w) (𝒮 : M.Sched)
    (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D c t w) (g' : Known D c' t' w) :
    M.out (𝒮.inter c t) w = M.out (𝒮.inter c' t') w := by
  have hf := 𝒮.not_faults_inter hE hI g ha.safe
  have hf' := 𝒮.not_faults_inter hE hI g' ha.safe'
  refine out_eq_iff.mpr ⟨iff_of_false hf hf', fun _ => ⟨?_, ?_⟩⟩
  · intro o
    rw [𝒮.exitsTo_inter_iff hE hI g, 𝒮.exitsTo_inter_iff hE hI g', ha.exits]
  · rw [inter_div 𝒮 hE hI g, inter_div 𝒮 hE hI g', ha.div]

theorem beside_of_agreeNom (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {L L' : Tree S.R X → W → Prop} (hL : M.PersInv L) (hL' : M.PersInv L')
    {h : W} (hc : L c h) (hc' : L' c' h) {s : Finset 𝔸} (ha : M.AgreeNom s c c' h) :
    Beside M s c c' h := by
  intro Y _ J hJ t k u r w ht hu hw D hs st sw
  obtain ⟨he, hd⟩ := par_congr_nom hE hI hW hL hL' hJ ha hc hc' ht hu hw st
    (Finset.union_subset (Finset.union_subset hs subset_rfl) sw)
  exact ⟨fun _ _ _ hr => hr.safe hL hJ hc ht hu hw,
    fun _ _ _ hr => hr.safe hL' hJ hc' ht hu hw, he, hd⟩

end SSA.FixedFrame.Proofs

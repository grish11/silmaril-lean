module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRet.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KRetB
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

variable {X : Type u} [Nominal 𝔸 X] {sem : Fml → Set (Part 𝔸 W Fml)}

theorem proof_fitsAt_unret {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X] {sem : Fml → Set (Part 𝔸 W Fml)}
    {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸} {x : X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (Tree.ret x, p)) (ho : σ.out.val t = none)
    (hF : FitsAt sem ((σ.dropThr t).putOut t x p) g z) : FitsAt sem σ g z := by
  set σr := (σ.dropThr t).putOut t x p with hσr
  have hjs : Slot.out t ∈ σr.slots := by simp [σr, Cfg.putOut]
  have hks : Slot.thr t ∉ σr.slots := by simp [σr, Cfg.putOut, Cfg.dropThr]
  have hm := BigJoin.move hjs hks hF.prod
  have hos : Slot.out t ∉ σ.slots := fun h => by
    have := Cfg.out_mem_slots.1 h
    obtain ⟨b, hb⟩ := FMap.mem_dom_iff.1 this
    rw [ho] at hb; cases hb
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  have hS : Insert.insert (Slot.thr t) (σr.slots.erase (Slot.out t)) = σ.slots := by
    rw [hσr, Cfg.slots_putOut, Cfg.slots_dropThr, Finset.erase_insert
      (fun h => hos (Finset.mem_of_mem_erase h)), Finset.insert_erase hts]
  have hf : Function.update (Function.update (σr.part g) (Slot.out t) emp) (Slot.thr t)
      (σr.part g (Slot.out t)) = σ.part g := by
    rw [hσr, Cfg.part_putOut, Cfg.part_dropThr]
    funext i
    by_cases h1 : i = Slot.thr t
    · subst h1; simp [Cfg.part_thr_of ht]
    · rw [Function.update_of_ne h1]
      by_cases h2 : i = Slot.out t
      · subst h2; simp [Cfg.part, ho]
      · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h1]
  rw [hf, hS] at hm
  refine ⟨hm, hF.agree, hF.good, ?_⟩
  refine Finset.disjoint_left.2 fun b hb hb' => ?_
  by_cases hbt : b = t
  · subst hbt
    obtain ⟨c, hc⟩ := FMap.mem_dom_iff.1 hb'
    rw [ho] at hc; cases hc
  · have h1 : b ∈ σr.pool.dom := by
      show b ∈ (σ.pool.erase t).dom
      rw [FMap.dom_erase]; exact Finset.mem_erase.2 ⟨hbt, hb⟩
    have h2 : b ∈ σr.out.dom := by
      show b ∈ (σ.out.insert t (x, p)).dom
      rw [FMap.dom_insert]; exact Finset.mem_insert_of_mem hb'
    exact Finset.disjoint_left.1 hF.out h1 h2

theorem proof_fitsAt_doret {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X] {sem : Fml → Set (Part 𝔸 W Fml)}
    {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸} {x : X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (Tree.ret x, p)) (hF : FitsAt sem σ g z) :
    FitsAt sem ((σ.dropThr t).putOut t x p) g z := by
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
  have hto : t ∉ σ.out.dom := Finset.disjoint_left.1 hF.out htm
  have hos : Slot.out t ∉ σ.slots := fun h => hto (Cfg.out_mem_slots.1 h)
  refine ⟨?_, hF.agree, hF.good, ?_⟩
  · have hm := BigJoin.move hts hos hF.prod
    rw [Cfg.part_thr_of ht] at hm
    rw [Cfg.part_putOut, Cfg.slots_putOut, Cfg.part_dropThr, Cfg.slots_dropThr]
    exact hm
  · show Disjoint (σ.pool.erase t).dom (σ.out.insert t (x, p)).dom
    rw [FMap.dom_erase, FMap.dom_insert]
    refine Finset.disjoint_left.2 fun b hb hb' => ?_
    rcases Finset.mem_insert.1 hb' with rfl | hb'
    · exact Finset.notMem_erase _ _ hb
    · exact Finset.disjoint_left.1 hF.out (Finset.mem_of_mem_erase hb) hb'

theorem proof_move_unret {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X] {sem : Fml → Set (Part 𝔸 W Fml)}
    {σ σ₁ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X} {t : 𝔸}
    {x : X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (Tree.ret x, p))
    (ho : σ.out.val t = none) (h : Move sem ((σ.dropThr t).putOut t x p) g l σ₁ g')
    (hout : σ₁.out.val t = some (x, p)) :
    ∃ σ', Move sem σ g l σ' g' ∧ σ'.pool.val t = some (Tree.ret x, p) ∧
      σ'.out.val t = none ∧ σ₁ = (σ'.dropThr t).putOut t x p := by
  generalize hs : (σ.dropThr t).putOut t x p = σr at h
  cases h with
  | quiet hq =>
    exact ⟨σ, .quiet hq, ht, ho, hs.symm⟩
  | @node _ _ T' hact hnew =>
    subst hs
    refine ⟨σ.withTbl T', .node hact ?_, ht, ho, rfl⟩
    refine Finset.disjoint_left.2 fun a ha hb => ?_
    refine Finset.disjoint_left.1 hnew ha ?_
    by_cases hat : a = t
    · subst hat
      show a ∈ (σ.pool.erase a).dom ∪ (σ.out.insert a (x, p)).dom
      simp
    · rcases Finset.mem_union.1 hb with hb | hb
      · show a ∈ (σ.pool.erase t).dom ∪ (σ.out.insert t (x, p)).dom
        exact Finset.mem_union_left _ (by rw [FMap.dom_erase]; exact Finset.mem_erase.2 ⟨hat, hb⟩)
      · show a ∈ (σ.pool.erase t).dom ∪ (σ.out.insert t (x, p)).dom
        exact Finset.mem_union_right _
          (by rw [FMap.dom_insert]; exact Finset.mem_insert_of_mem hb)
  | @cont _ t' x' p' p₁ hv hj hj' =>
    subst hs
    have htt : t' ≠ t := by
      rintro rfl
      simp [Cfg.dropTok, Cfg.dropOut] at hout
    have hv' : σ.out.val t' = some (x', p') := by
      have e : ((σ.dropThr t).putOut t x p).out.val t' = σ.out.val t' :=
        FMap.val_insert_of_ne _ htt _
      rw [← e]; exact hv
    refine ⟨(σ.dropOut t').dropTok t', Move.cont hv' hj hj', ht, ?_, ?_⟩
    · show (σ.out.erase t').val t = none
      rw [FMap.val_erase_of_ne _ (Ne.symm htt)]; exact ho
    · have e : (σ.out.insert t (x, p)).erase t' = (σ.out.erase t').insert t (x, p) := by
        apply FMap.ext_val; funext b
        by_cases h1 : b = t'
        · subst h1; simp [htt]
        · by_cases h2 : b = t
          · subst h2; simp [Ne.symm htt]
          · simp [h1, h2]
      simp only [Cfg.dropThr, Cfg.putOut, Cfg.dropOut, Cfg.dropTok, e]

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem proof_retMoveOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (X : Type u)
    [Nominal 𝔸 X] : RetMoveOk M sem X := by
  intro hW E₀ _ D σ q t x p acc r' hK hFit ht hmv hout
  obtain ⟨z₀, hF₀⟩ := hFit
  have ho : σ.out.val t = none := by
    have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
    have hto : t ∉ σ.out.dom := Finset.disjoint_left.1 hF₀.out htm
    cases e : σ.out.val t with
    | none => rfl
    | some b => exact absurd (FMap.mem_dom_of_eq_some e) hto
  cases hmv with
  | @mk D' σr σ₁ q₀ q' B N l z hF hm hmov hfit hd =>
    obtain ⟨σ', hmov', ht', ho', rfl⟩ := proof_move_unret ht ho hmov hout
    have hFb : FitsAt sem σ (E₀.part q) z := proof_fitsAt_unret ht ho hF
    obtain ⟨z', hz'⟩ := hfit
    have hfit' : Fits sem σ' (E₀.part q') := ⟨z', proof_fitsAt_unret ht' ho' hz'⟩
    have hmv' : (sys M sem E₀).move (D, σ, q) acc (D ∪ N ∪ supp z.1, σ', q') :=
      EMove.mk hFb hm hmov' hfit' hd
    refine ⟨(D ∪ N ∪ supp z.1, σ', q'), hmv', ht', rfl, ?_⟩
    have hK' : Known E₀ (D ∪ N ∪ supp z.1) σ' q' := Known.move (s := (D, σ, q)) hK hmv'
    have hFz : FitsAt sem σ' (E₀.part q') z' := proof_fitsAt_unret ht' ho' hz'
    have hsub : supp z'.1 ⊆ D ∪ N ∪ supp z.1 := hK'.supp_whole hFz
    have hst : (sys M sem E₀).step (D ∪ N ∪ supp z.1, σ', q')
        (D ∪ N ∪ supp z.1 ∪ ∅ ∪ supp z'.1, (σ'.dropThr t).putOut t x p, q') :=
      EStep.mk hFz (Step.ret ht') (by simp)
    have e : D ∪ N ∪ supp z.1 ∪ ∅ ∪ supp z'.1 = D ∪ N ∪ supp z.1 := by
      rw [Finset.union_empty]; exact Finset.union_eq_left.2 hsub
    rw [e] at hst
    exact hst

end

end SSA.V76b54c82.SC.Pool

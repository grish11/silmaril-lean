module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarry.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KChReal.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCarryL
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal markHeld)
open _root_.SSA.V6807f849.SC.Pool (stripTok_eq_of_disjoint stripTok_join)
open _root_.SSA.Ve2a996fe.SC.Pool ( LzSt.shown_start)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]

theorem proof_lsh_markHeld_join_nocell {H : Finset 𝔸} {e a b : Part 𝔸 W Fml} (h : Join e a b)
    (he : ∀ m ∈ H, e.2.2.1.val m = none) : Join e (markHeld H a) (markHeld H b) := by
  obtain ⟨j1, j2, j3, j4⟩ := part_join_iff.1 h
  refine part_join_iff.2 ⟨j1, j2, FMap.join_iff.2 fun m => ?_, j4⟩
  have hm3 := FMap.join_iff.1 j3 m
  show OJoin (e.2.2.1.val m) ((a.2.2.1.mapOn H fun c => c.setHeld true).val m)
    ((b.2.2.1.mapOn H fun c => c.setHeld true).val m)
  simp only [FMap.mapOn]
  by_cases hm : m ∈ H
  · rw [ite_eq_left hm, ite_eq_left hm, he m hm]
    rw [he m hm] at hm3
    rw [OJoin.none_left_iff.1 hm3]
    exact OJoin.none_left _
  · rw [ite_eq_right hm, ite_eq_right hm]
    exact hm3

theorem proof_s4LibShownOk {M : Machine 𝔸 S W} {own : W → Finset 𝔸} :
    S4LibShownOk (Y := Y) M sem own := by
  intro Z Zr _ _ E₀ _ G Rs F τz d θ pre gh x r l hat hne
  rcases hat.phase with ⟨-, g, sn, hx, hg, -⟩ | ⟨-, -, hB⟩
  · have hs : (shown x) = g := by rw [hx]; exact LzSt.shown_start g _ sn
    rw [hs, hg]
    exact ⟨emp, join_comm (join_emp _)⟩
  · set gL := (Env.liberal M sem E₀ F).part x.env with hgL
    have hprod : BigJoin (x.pool.part gL) x.pool.slots x.prod := hB.prodOk
    obtain ⟨z, -, hj⟩ := hprod.take Cfg.env_mem_slots
    have hj' : Join gL z x.prod := hj
    have hs := stripTok_join (P := x.priv) hj'
    rw [stripTok_eq_of_disjoint hat.privTk] at hs
    have hnc : ∀ m ∈ (x.pool.lk.dom \ x.priv).filter (fun ℓ =>
        (x.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false), gL.2.2.1.val m = none := by
      intro m hm
      obtain ⟨hmd, hmf⟩ := Finset.mem_filter.1 hm
      have hfree : ∀ e, x.pool.lk.val m = some e → e.2.isHeld = false := by
        intro e he
        rw [he] at hmf
        exact Option.some.inj hmf
      have h1 := mh_noExp_lib hat hne hmd hfree
      rw [chr_key_fix hat hB (Finset.mem_union_left _ (Finset.mem_sdiff.1 hmd).1)] at h1
      exact FMap.val_eq_none h1
    exact ⟨_, join_comm (proof_lsh_markHeld_join_nocell hs hnc)⟩

end

end SSA.V7f394f5c.SC.Pool

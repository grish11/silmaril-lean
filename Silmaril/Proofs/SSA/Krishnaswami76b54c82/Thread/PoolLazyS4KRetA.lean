module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRet.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRetA.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KRetA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool.RetA

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (tk)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

variable {X : Type u}

theorem proof_cfgExt {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W Fml X : Type u}
    {σ τ : Cfg 𝔸 S W Fml X} (h1 : σ.toTbl = τ.toTbl) (h2 : σ.pool.val = τ.pool.val)
    (h3 : σ.tok.val = τ.tok.val) (h4 : σ.out = τ.out) (h5 : σ.rest = τ.rest) : σ = τ := by
  obtain ⟨T, pl, tk, o, r⟩ := σ
  obtain ⟨T', pl', tk', o', r'⟩ := τ
  obtain rfl : T = T' := h1
  obtain rfl : pl = pl' := FMap.ext_val h2
  obtain rfl : tk = tk' := FMap.ext_val h3
  obtain rfl : o = o' := h4
  obtain rfl : r = r' := h5
  rfl

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

variable {X : Type u}

variable {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}

theorem proof_unret_setThr {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    {τ : Cfg 𝔸 S W Fml X} {s : 𝔸} (hs : s ≠ t)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (q : Part 𝔸 W Fml) :
    unret (τ.setThr s c q) t x p = (unret τ t x p).setThr s c q := by
  refine proof_cfgExt rfl (funext fun b => ?_) rfl rfl rfl
  simp only [unret, Cfg.setThr, Cfg.dropOut, FMap.val_insert]
  by_cases hb : b = t
  · subst hb; simp [hs.symm]
  · simp [hb]

theorem proof_unret_dropThr {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    {τ : Cfg 𝔸 S W Fml X} {s : 𝔸} (hs : s ≠ t) :
    unret (τ.dropThr s) t x p = (unret τ t x p).dropThr s := by
  refine proof_cfgExt rfl (funext fun b => ?_) rfl rfl rfl
  simp only [unret, Cfg.setThr, Cfg.dropOut, Cfg.dropThr, FMap.val_insert, FMap.val_erase]
  by_cases hb : b = t
  · subst hb; simp [hs.symm]
  · simp [hb]

theorem proof_unret_putOut {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    {τ : Cfg 𝔸 S W Fml X} {s : 𝔸} (hs : s ≠ t) (y : X) (q : Part 𝔸 W Fml) :
    unret (τ.putOut s y q) t x p = (unret τ t x p).putOut s y q := by
  refine proof_cfgExt rfl rfl rfl (FMap.ext_val (funext fun b => ?_)) rfl
  simp only [unret, Cfg.setThr, Cfg.dropOut, Cfg.putOut, FMap.val_insert, FMap.val_erase]
  by_cases hb : b = t
  · subst hb; simp [hs.symm]
  · simp [hb]

theorem proof_unret_withTbl {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    {τ : Cfg 𝔸 S W Fml X} (T : Tbl 𝔸 W Fml) :
    unret (τ.withTbl T) t x p = (unret τ t x p).withTbl T := rfl

theorem proof_unret_setTok {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    {τ : Cfg 𝔸 S W Fml X} (a : 𝔸) (Q : Fml) :
    unret (τ.setTok a Q) t x p = (unret τ t x p).setTok a Q := rfl

theorem proof_unret_dropTok {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    {τ : Cfg 𝔸 S W Fml X} (a : 𝔸) :
    unret (τ.dropTok a) t x p = (unret τ t x p).dropTok a := rfl

theorem proof_unret_setRest {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    {τ : Cfg 𝔸 S W Fml X} (r : Part 𝔸 W Fml) :
    unret (τ.setRest r) t x p = (unret τ t x p).setRest r := rfl

theorem proof_unret_pool_ne {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    {τ : Cfg 𝔸 S W Fml X} {s : 𝔸} (hs : s ≠ t) :
    (unret τ t x p).pool.val s = τ.pool.val s := by
  simp [unret, Cfg.setThr, Cfg.dropOut, hs]

theorem proof_unret_pool_self {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    (τ : Cfg 𝔸 S W Fml X) :
    (unret τ t x p).pool.val t = some (Tree.ret x, p) := by
  simp [unret, Cfg.setThr, Cfg.dropOut]

theorem proof_unret_slots {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    (τ : Cfg 𝔸 S W Fml X) :
    (unret τ t x p).slots = insert (Slot.thr t) (τ.slots.erase (Slot.out t)) := by
  rw [unret, Cfg.slots_setThr, Cfg.slots_dropOut]

theorem proof_ret_unret {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    {τ : Cfg 𝔸 S W Fml X} (hp : τ.pool.val t = none)
    (ho : τ.out.val t = some (x, p)) : ((unret τ t x p).dropThr t).putOut t x p = τ := by
  refine proof_cfgExt rfl (funext fun b => ?_) rfl (FMap.ext_val (funext fun b => ?_)) rfl
  · simp only [unret, Cfg.setThr, Cfg.dropOut, Cfg.dropThr, Cfg.putOut, FMap.val_insert,
      FMap.val_erase]
    by_cases hb : b = t
    · subst hb; simp [hp]
    · simp [hb]
  · simp only [unret, Cfg.setThr, Cfg.dropOut, Cfg.dropThr, Cfg.putOut, FMap.val_insert,
      FMap.val_erase]
    by_cases hb : b = t
    · subst hb; simp [ho]
    · simp [hb]

theorem proof_unret_ret {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    {σ : Cfg 𝔸 S W Fml X} (hp : σ.pool.val t = some (Tree.ret x, p))
    (ho : σ.out.val t = none) : unret ((σ.dropThr t).putOut t x p) t x p = σ := by
  refine proof_cfgExt rfl (funext fun b => ?_) rfl (FMap.ext_val (funext fun b => ?_)) rfl
  · simp only [unret, Cfg.setThr, Cfg.dropOut, Cfg.dropThr, Cfg.putOut, FMap.val_insert,
      FMap.val_erase]
    by_cases hb : b = t
    · subst hb; simp [hp]
    · simp [hb]
  · simp only [unret, Cfg.setThr, Cfg.dropOut, Cfg.dropThr, Cfg.putOut, FMap.val_insert,
      FMap.val_erase]
    by_cases hb : b = t
    · subst hb; simp [ho]
    · simp [hb]

theorem proof_bigJoin_unret {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    {τ : Cfg 𝔸 S W Fml X} {g e : Part 𝔸 W Fml} {I : Finset (Slot 𝔸)}
    (ho : τ.out.val t = some (x, p)) (hI : Slot.out t ∈ I) (hI' : Slot.thr t ∉ I)
    (h : BigJoin (τ.part g) I e) :
    BigJoin ((unret τ t x p).part g) (insert (Slot.thr t) (I.erase (Slot.out t))) e := by
  have hm := BigJoin.move hI hI' h
  rw [Cfg.part_out_of ho] at hm
  rw [unret, Cfg.part_setThr, Cfg.part_dropOut]
  exact hm

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

variable {X : Type u}

variable {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}

variable [Nominal 𝔸 X] {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

theorem proof_step_unret {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml} [Nominal 𝔸 X]
    {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
    {ρ ρ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem ρ g s B N ρ') (hp : ρ.pool.val t = none) (ho : ρ.out.val t = some (x, p)) :
    Step M sem (unret ρ t x p) g s B N (unret ρ' t x p) ∧ ρ'.pool.val t = none ∧
      ρ'.out.val t = some (x, p) := by
  have hne : ∀ {e}, ρ.pool.val s = some e → s ≠ t := fun he hst => by
    subst hst; rw [hp] at he; cases he
  have hto : t ∈ ρ.out.dom := FMap.mem_dom_of_eq_some ho
  have hos : Slot.out t ∈ ρ.slots := Cfg.out_mem_slots.2 hto
  have hts : Slot.thr t ∉ ρ.slots := fun hm =>
    (FMap.not_mem_dom_iff.2 hp) (Cfg.thr_mem_slots.1 hm)
  cases h with
  | @base k v κ q e z B b w' h' ht he hpe hact hj' =>
    have hst := hne ht
    refine ⟨?_, ?_, ho⟩
    · rw [proof_unret_setThr hst]
      refine Step.base (by rw [proof_unret_pool_ne hst]; exact ht) ?_ hpe hact hj'
      have hI : Slot.out t ∈ ρ.slots.erase (.thr s) := Finset.mem_erase.2 ⟨by simp, hos⟩
      have hI' : Slot.thr t ∉ ρ.slots.erase (.thr s) := fun hm => hts (Finset.mem_of_mem_erase hm)
      have h2 := proof_bigJoin_unret ho hI hI' he
      have hS : (unret ρ t x p).slots.erase (.thr s) =
          insert (Slot.thr t) ((ρ.slots.erase (.thr s)).erase (Slot.out t)) := by
        rw [proof_unret_slots, Finset.erase_insert_of_ne (by simp [hst.symm]), Finset.erase_right_comm]
      rw [hS]; exact h2
    · simp [Cfg.setThr, hst.symm, hp]
  | @fork P Q κ q pc pp pp' z a T' ht hP hpc hsplit hap hao hact hz haz =>
    have hst := hne ht
    have hat : a ≠ t := fun e => hao (e ▸ hto)
    refine ⟨?_, ?_, ?_⟩
    · rw [proof_unret_setTok, proof_unret_setThr hst, proof_unret_withTbl, proof_unret_setThr hat]
      refine Step.fork (by rw [proof_unret_pool_ne hst]; exact ht) hP hpc hsplit ?_ ?_ hact ?_ haz
      · show a ∉ ((ρ.dropOut t).pool.insert t _).dom
        rw [FMap.dom_insert]
        exact fun hm => (Finset.mem_insert.1 hm).elim hat hap
      · show a ∉ (ρ.out.erase t).dom
        rw [FMap.dom_erase]
        exact fun hm => hao (Finset.mem_of_mem_erase hm)
      · rw [proof_unret_slots]; exact proof_bigJoin_unret ho hos hts hz
    · show ((ρ.pool.insert a _).insert s _).val t = none
      simp [hst.symm, hat.symm, hp]
    · exact ho
  | @stop κ q Q ht htok hth hpQ =>
    have hst := hne ht
    refine ⟨?_, ?_, ho⟩
    · rw [proof_unret_dropTok, proof_unret_dropThr hst, proof_unret_withTbl]
      exact Step.stop (by rw [proof_unret_pool_ne hst]; exact ht) htok hth hpQ
    · show (ρ.pool.erase s).val t = none
      simp [hst.symm, hp]
  | @stopRest κ q r' Q ht htok hpQ hth hr =>
    have hst := hne ht
    refine ⟨?_, ?_, ho⟩
    · rw [proof_unret_dropTok, proof_unret_setRest, proof_unret_dropThr hst]
      exact Step.stopRest (by rw [proof_unret_pool_ne hst]; exact ht) htok hpQ hth hr
    · show (ρ.pool.erase s).val t = none
      simp [hst.symm, hp]
  | @ret y q ht =>
    have hst := hne ht
    refine ⟨?_, ?_, ?_⟩
    · rw [proof_unret_putOut hst, proof_unret_dropThr hst]
      exact Step.ret (by rw [proof_unret_pool_ne hst]; exact ht)
    · show (ρ.pool.erase s).val t = none
      simp [hst.symm, hp]
    · show (ρ.out.insert s _).val t = some (x, p)
      simp [hst.symm, ho]
  | join ht hact =>
    have hst := hne ht
    refine ⟨?_, ?_, ho⟩
    · rw [proof_unret_setThr hst, proof_unret_withTbl]
      exact Step.join (by rw [proof_unret_pool_ne hst]; exact ht) hact
    · show (ρ.pool.insert s _).val t = none
      simp [hst.symm, hp]
  | detach ht hact =>
    have hst := hne ht
    refine ⟨?_, ?_, ho⟩
    · rw [proof_unret_setThr hst, proof_unret_withTbl]
      exact Step.detach (by rw [proof_unret_pool_ne hst]; exact ht) hact
    · show (ρ.pool.insert s _).val t = none
      simp [hst.symm, hp]
  | newlock ht hact =>
    have hst := hne ht
    refine ⟨?_, ?_, ho⟩
    · rw [proof_unret_setThr hst, proof_unret_withTbl]
      exact Step.newlock (by rw [proof_unret_pool_ne hst]; exact ht) hact
    · show (ρ.pool.insert s _).val t = none
      simp [hst.symm, hp]
  | acquire ht hact =>
    have hst := hne ht
    refine ⟨?_, ?_, ho⟩
    · rw [proof_unret_setThr hst, proof_unret_withTbl]
      exact Step.acquire (by rw [proof_unret_pool_ne hst]; exact ht) hact
    · show (ρ.pool.insert s _).val t = none
      simp [hst.symm, hp]
  | release ht hact =>
    have hst := hne ht
    refine ⟨?_, ?_, ho⟩
    · rw [proof_unret_setThr hst, proof_unret_withTbl]
      exact Step.release (by rw [proof_unret_pool_ne hst]; exact ht) hact
    · show (ρ.pool.insert s _).val t = none
      simp [hst.symm, hp]
  | destroy ht hact =>
    have hst := hne ht
    refine ⟨?_, ?_, ho⟩
    · rw [proof_unret_setThr hst, proof_unret_withTbl]
      exact Step.destroy (by rw [proof_unret_pool_ne hst]; exact ht) hact
    · show (ρ.pool.insert s _).val t = none
      simp [hst.symm, hp]

end

end SSA.V76b54c82.SC.Pool.RetA

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

open RetA in
theorem proof_retStepOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (X : Type u)
    [Nominal 𝔸 X] : RetStepOk M sem X := by
  intro hW E₀ _ D σ q t x p r' hK hFit hσt h
  obtain ⟨z₀, hF₀⟩ := hFit
  have hσo : σ.out.val t = none :=
    FMap.not_mem_dom_iff.1 (Finset.disjoint_left.1 hF₀.out (FMap.mem_dom_of_eq_some hσt))

  obtain ⟨z₁, hF₁, hz₁, -⟩ := (Step.ret (M := M) (g := E₀.part q) hσt).fitsAt hF₀
  have hz₁' : z₁.1 = z₀.1 := hz₁ fun k v κ q' e => by
    rw [hσt] at e
    exact Tree.ret_ne_node _ _ _ (congrArg Prod.fst (Option.some.inj e))
  cases h with
  | @mk _ _ ρ' _ s B N z hF hs hd =>
    obtain rfl := hF₁.unique hF
    have hp : ((σ.dropThr t).putOut t x p).pool.val t = none := by
      show (σ.pool.erase t).val t = none
      simp
    have ho : ((σ.dropThr t).putOut t x p).out.val t = some (x, p) := by
      show (σ.out.insert t (x, p)).val t = some (x, p)
      simp
    obtain ⟨hs', hp', ho'⟩ := proof_step_unret hs hp ho
    rw [proof_unret_ret hσt hσo] at hs'

    have h1 : (sys M sem E₀).step (D, σ, q) (D ∪ N ∪ supp z₀.1, unret ρ' t x p, q) :=
      EStep.mk hF₀ hs' (by rw [← hz₁']; exact hd)
    refine ⟨(D ∪ N ∪ supp z₁.1, unret ρ' t x p, q), by rw [hz₁']; exact h1,
      proof_unret_pool_self ρ', by simp only [proof_ret_unret hp' ho'], ?_⟩

    have hK' : Known E₀ (D ∪ N ∪ supp z₀.1) (unret ρ' t x p) q := hK.step hW h1
    obtain ⟨z', hF', -⟩ := hs'.fitsAt hF₀
    have hsub : supp z'.1 ⊆ D ∪ N ∪ supp z₀.1 := hK'.supp_whole hF'
    have h2 := EStep.mk (M := M) (D := D ∪ N ∪ supp z₀.1) hF'
      (Step.ret (M := M) (proof_unret_pool_self (t := t) (x := x) (p := p) ρ'))
      (Finset.disjoint_empty_left _)
    rw [proof_ret_unret hp' ho', Finset.union_empty, Finset.union_eq_left.2 hsub] at h2
    rw [hz₁']
    exact h2

end

end SSA.V76b54c82.SC.Pool

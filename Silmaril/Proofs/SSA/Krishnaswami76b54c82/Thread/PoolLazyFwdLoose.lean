module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdLoose.Defs
public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundA.Thms
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEFit.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdLoose
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (tk_subset_supp)
open _root_.SSA.V2a3fbcd1.SC.Pool (tkn)
open _root_.SSA.V2d0080c6.SC.Pool (PEFit.supp_part_sub)
open _root_.SSA.V6807f849.SC.Pool (sub_of_slot tkn_emp)
open _root_.SSA.Ve4af7af9.SC.Pool (TokRel TokRel.of_eq)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem proof_loose_empty (σ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml) : Loose sem σ g ∅ :=
  fun _ _ _ _ _ _ _ _ => Finset.disjoint_empty_right _

theorem Loose.proof_mono {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {A A' : Finset 𝔸}
    (h : Loose sem σ g A) (hA : A' ⊆ A) : Loose sem σ g A' :=
  fun i hi n Q hn hth p hp => (h i hi n Q hn hth p hp).mono_right hA

theorem Loose.proof_congr_set {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {A A' : Finset 𝔸}
    (h : Loose sem σ g A) (e : A' = A) : Loose sem σ g A' := e ▸ h

theorem Loose.proof_env_snd {σ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {A : Finset 𝔸}
    (h : Loose sem σ g A) (e : g'.2 = g.2) : Loose sem σ g' A := by
  intro i hi n Q hn hth p hp
  by_cases hie : i = .env
  · subst hie
    refine h _ hi n Q ?_ hth p hp
    have e1 : σ.part g' Slot.env = g' := by rw [Cfg.part_env σ g g']; simp
    have e2 : σ.part g Slot.env = g := by rw [Cfg.part_env σ g' g]; simp
    rw [e1] at hn
    rw [e2, ← e]
    exact hn
  · refine h i hi n Q ?_ hth p hp
    rw [Cfg.part_env σ g g', Function.update_of_ne hie] at hn
    exact hn

theorem proof_loose_runs_sub {a c : Part 𝔸 W Fml} (h : Sub a c) {n : 𝔸} {v : Excl Fml}
    (hn : a.2.2.2.val n = some v) : c.2.2.2.val n = some v := by
  obtain ⟨r, -, -, -, hr⟩ := h
  have h1 := hr n
  rw [hn] at h1
  cases hrn : r.2.2.2.val n with
  | none => rw [hrn] at h1; exact h1
  | some x =>
    rw [hrn] at h1
    obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 h1
    exact (Excl.not_cjoin hc).elim

theorem proof_loose_runs_bigJoin {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {z : Part 𝔸 W Fml} (h : BigJoin f s z) {n : 𝔸} {v : Excl Fml}
    (hn : z.2.2.2.val n = some v) : ∃ i ∈ s, (f i).2.2.2.val n = some v := by
  induction h with
  | empty => exact absurd hn (by rw [part_emp]; simp [FMap.val_empty])
  | @insert i s r x hi _ hj ih =>
    have h1 : OJoin ((f i).2.2.2.val n) (r.2.2.2.val n) (x.2.2.2.val n) :=
      FMap.join_iff.1 (part_join_iff.1 hj).2.2.2 n
    rw [hn] at h1
    cases hf : (f i).2.2.2.val n with
    | some w =>
      cases hr : r.2.2.2.val n with
      | none =>
        rw [hf, hr] at h1
        exact ⟨i, Finset.mem_insert_self i s, hf.trans (OJoin.none_right_iff.1 h1).symm⟩
      | some w' =>
        rw [hf, hr] at h1
        obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 h1
        exact (Excl.not_cjoin hc).elim
    | none =>
      rw [hf] at h1
      obtain ⟨j, hj', hj''⟩ := ih (OJoin.none_left_iff.1 h1).symm
      exact ⟨j, Finset.mem_insert_of_mem hj', hj''⟩

theorem Loose.proof_whole {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {A : Finset 𝔸}
    (h : Loose sem σ g A) (hz : BigJoin (σ.part g) σ.slots z) : LooseW sem σ.toTbl z A := by
  intro n Q hn hth p hp
  obtain ⟨i, hi, hi'⟩ := proof_loose_runs_bigJoin hz hn
  exact h i hi n Q hi' hth p hp

theorem Loose.proof_of_whole {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {A : Finset 𝔸}
    (h : LooseW sem σ.toTbl z A) (hz : BigJoin (σ.part g) σ.slots z) : Loose sem σ g A :=
  fun _ hi n Q hn hth p hp => h n Q (proof_loose_runs_sub (sub_of_slot hz hi) hn) hth p hp

theorem LooseW.proof_of_tokRel {σ σ' : Cfg 𝔸 S W Fml X} {z z' : Part 𝔸 W Fml} {A : Finset 𝔸}
    (h : LooseW sem σ.toTbl z A) (hr : TokRel sem σ σ' z z') : LooseW sem σ'.toTbl z' A := by
  intro n Q hn hth p hp
  rcases hr n ⟨Q⟩ hn hth with ⟨h0, hth0⟩ | hemp
  · exact h n Q h0 hth0 p hp
  · rw [hemp p hp, tkn_emp]
    exact Finset.disjoint_empty_left _

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

theorem Move.proof_tokRel {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ σ' : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (hm : Move sem σ g l σ' g') (hF : FitsAt sem σ g z)
    (hz' : BigJoin (σ'.part g') σ'.slots z') : TokRel sem σ σ' z z' := by
  have hr := hm.whole_runs hF hz'
  cases hm with
  | quiet _ => exact TokRel.of_eq hr fun _ h => h
  | cont _ _ _ => exact TokRel.of_eq hr fun _ h => h
  | @node _ l₀ T' hact _ =>
    cases hact with
    | fork a Q h1 _ =>
      obtain ⟨-, -, rfl⟩ := h1.fork_inv
      intro b x hx hn
      have hba : b ≠ a := by
        rintro rfl
        have : (σ.th.insert b (Q, .running)).val b = none := hn
        rw [FMap.val_insert_self] at this
        cases this
      have hr' : z'.2.2.2 = z.2.2.2.insert a ⟨Q⟩ := hr
      have h0 : (z.2.2.2.insert a ⟨Q⟩).val b = some x := by rw [← hr']; exact hx
      rw [FMap.val_insert_of_ne _ hba] at h0
      refine Or.inl ⟨h0, ?_⟩
      have : (σ.th.insert a (Q, .running)).val b = none := hn
      rwa [FMap.val_insert_of_ne _ hba] at this
    | stop a Q pq _ _ h1 =>
      obtain ⟨Q₀, -, -, -, rfl⟩ := h1.stop_inv
      intro b x hx hn
      have hr' : z'.2.2.2 = z.2.2.2.erase a := hr
      have h0 : (z.2.2.2.erase a).val b = some x := by rw [← hr']; exact hx
      have hba : b ≠ a := by
        rintro rfl
        rw [FMap.val_erase_self] at h0
        cases h0
      rw [FMap.val_erase_of_ne _ hba] at h0
      refine Or.inl ⟨h0, ?_⟩
      have : (σ.th.insert a (Q₀, .stopped pq)).val b = none := hn
      rwa [FMap.val_insert_of_ne _ hba] at this
    | gone a Q pq _ _ _ =>
      intro b x hx hn
      have hr' : z'.2.2.2 = z.2.2.2.erase a := hr
      have h0 : (z.2.2.2.erase a).val b = some x := by rw [← hr']; exact hx
      have hba : b ≠ a := by
        rintro rfl
        rw [FMap.val_erase_self] at h0
        cases h0
      rw [FMap.val_erase_of_ne _ hba] at h0
      exact Or.inl ⟨h0, hn⟩
    | node hl h1 =>
      have hr' : z'.2.2.2 = (l₀.adj z).2.2.2 := hr
      have hz : z'.2.2.2 = z.2.2.2 := by rw [hr', Lbl.adj_plain hl]
      exact SSA.Ve4af7af9.SC.Pool.TAct.tokRel_plain h1 hl hF.agree hz

theorem Loose.proof_move {σ σ' : Cfg 𝔸 S W Fml X} {g g' z : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    {A : Finset 𝔸} (hm : Move sem σ g l σ' g') (hF : FitsAt sem σ g z) (hF' : Fits sem σ' g')
    (h : Loose sem σ g A) : Loose sem σ' g' A := by
  obtain ⟨z', hz'⟩ := hF'
  exact Loose.proof_of_whole (LooseW.proof_of_tokRel (Loose.proof_whole h hF.prod) (Move.proof_tokRel hm hF hz'.prod)) hz'.prod

theorem Loose.proof_step {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸} {B N A : Finset 𝔸}
    (hs : Step M sem σ g t B N σ') (hF : FitsAt sem σ g z) (h : Loose sem σ g A) :
    Loose sem σ' g A := by
  obtain ⟨z', hz', -⟩ := hs.fitsAt hF
  exact Loose.proof_of_whole (LooseW.proof_of_tokRel (Loose.proof_whole h hF.prod) (SSA.Ve4af7af9.SC.Pool.Step.runs hs hF hz'.prod)) hz'.prod

theorem Loose.proof_grow {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    (hN : TokNamed sem) {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml}
    {A B D : Finset 𝔸} (h : Loose sem σ g A)
    (hD : ∀ i ∈ σ.slots, supp (𝔸 := 𝔸) (σ.part g i) ⊆ D) (hB : Disjoint B D) :
    Loose sem σ g (A ∪ B) := by
  intro i hi n Q hn hth p hp
  refine Finset.disjoint_union_right.2 ⟨h i hi n Q hn hth p hp, ?_⟩
  have h1 : supp (𝔸 := 𝔸) Q ⊆ D := by
    have e1 : supp (𝔸 := 𝔸) (⟨Q⟩ : Excl Fml) = supp Q := Excl.supp_mk Q
    have h2 := FMap.supp_val_subset hn
    rw [e1] at h2
    have e2 : supp (𝔸 := 𝔸) (σ.part g i) =
        supp (σ.part g i).1 ∪ (supp (σ.part g i).2.1 ∪
          (supp (σ.part g i).2.2.1 ∪ supp (σ.part g i).2.2.2)) := by
      rw [supp_prod, supp_prod, supp_prod]
    refine h2.trans (Finset.Subset.trans ?_ (hD i hi))
    rw [e2]
    intro a ha
    simp only [Finset.mem_union]
    tauto
  have h3 : tkn p ⊆ D := (tk_subset_supp p).trans ((hN Q p hp).trans h1)
  exact (hB.mono_right h3).symm

theorem Loose.proof_grow_known (hN : TokNamed sem) {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {A B : Finset 𝔸} (hK : Known E D σ q)
    (h : Loose sem σ (E.part q) A) (hB : Disjoint B D) : Loose sem σ (E.part q) (A ∪ B) :=
  Loose.proof_grow hN h (fun i _ => PEFit.supp_part_sub hK.pool (hK.env.supp_part subset_rfl hK.state) i) hB

end

end SSA.V76b54c82.SC.Pool

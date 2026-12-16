module

public import Silmaril.SSA.MergeRuns.Atomic.Thms
public import Silmaril.SSA.SpawnLaws.Thms
import Silmaril.SSA.FixedFrame.Thms

/-!
# Actual two-thread pools, including faults in a shared continuation

Silmaril proof over Neel Krishnaswami's pool relations and `PersInv.right_step`
and `PersInv.pool_step`. Only the peer needs an invariant. After the merged
actions, both pools can run the same suffix in the same world.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
universe u
namespace SSA.MergeRuns.Proofs
open Nom SepAlg Machine
open Silmaril.SSA.SpawnLaws (PoolFault AtFault)

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
  {c d e x : Tree S.R X} {t t' : Tree S.R Y} {L : Tree S.R Y → W → Prop}
  {h i j k p g u v w : W} {D B : Finset 𝔸}

private theorem atom_next (a : Atom M c h e k) (hj : Join h g w) (hs : M.Step c w B x v) :
    B = ∅ ∧ x = e ∧ Join k g v := by
  obtain ⟨f, κ, rfl, hnext⟩ := a.action
  obtain ⟨_, rfl, st⟩ := hs.of_op_bind
  exact (hnext hj).2 st

private theorem no_fault (a : Atom M c h e k) (hL : M.PersInv L) (ht : L t p)
    (hp : Join p u g) (hw : Join h g w) : ¬ AtFault M c t w := by
  rintro (⟨b, _, eq, hf⟩ | ⟨_, _, eq, hf⟩)
  · obtain ⟨f, κ, rfl, hnext⟩ := a.action
    rw [Tree.op, Tree.bind_node] at eq
    obtain rfl := Tree.node_act_inj eq
    exact (hnext hw).1 hf
  · obtain ⟨_, _, hw'⟩ := join_swap hp hw
    exact hL.safe ht hw' eq hf

private theorem fault_step (s : M.PStep c t w B d t' v) (hd : Disjoint B D)
    (hf : PoolFault M false (D ∪ B) d t' v) : PoolFault M false D c t w := by
  obtain ⟨_, _, _, hr, hcut, ha⟩ := hf
  exact ⟨_, _, _, .step s hd hr, hcut, ha⟩

private structure Incl (M : Machine 𝔸 S W) (D : Finset 𝔸)
    (c d : Tree S.R X) (t : Tree S.R Y) (w v : W) : Prop where
  exits : ∀ {B x y z}, M.PExits D c t w B x y z → M.PExits D d t v B x y z
  fault : PoolFault M false D c t w → PoolFault M false D d t v
  div : M.PDiv D c t w → M.PDiv D d t v

private theorem incl_self : Incl M D c c t w w := ⟨id, id, id⟩

private theorem prepend (a : Atom M d j e k) {v' : W} (hj : Join j g v) (hk : Join k g v')
    (inc : Incl M D c e t w v') : Incl M D c d t w v := by
  have st : M.PStep d t v ∅ e t v' := .left (a.mobile hj hk (Finset.disjoint_empty_left _))
  refine ⟨fun he => ?_, fun hf => ?_, fun hd => ?_⟩
  · have he' := inc.exits he
    rw [← Finset.union_empty D] at he'
    simpa only [Finset.empty_union] using PExits.step st (Finset.disjoint_empty_left D) he'
  · exact fault_step st (Finset.disjoint_empty_left D) (by rw [Finset.union_empty]; exact inc.fault hf)
  · exact PDiv.step st (Finset.disjoint_empty_left D) (by rw [Finset.union_empty]; exact inc.div hd)

/-- Before a pending action fires, replay the peer's step in the alternative frame. -/
private theorem peer_step (hW : NomSepAlg.W1 𝔸 W) (hL : M.PersInv L)
    (le : room h ⊆ room j) (hj : supp j ⊆ D) (ht : L t p) (hp : Join p u g)
    (hw : Join h g w) (hv : Join j g v) {w' : W} (st : M.Step t w B t' w') (hb : Disjoint B D) :
    ∃ p' g' v', L t' p' ∧ Join p' u g' ∧ Join h g' w' ∧ Join j g' v' ∧ M.Step t v B t' v' := by
  obtain ⟨p', g', ht', s, hp', hw', hu, _⟩ := hL.right_step hW ht hp hw st
  obtain ⟨v', hv'⟩ := le ⟨w', hw'⟩
  exact ⟨p', g', v', ht', hp', hw', hv',
    (hL.pool_step hW ht hp hv s hp' hv' hu (hb.mono_right hj)).2⟩

/-- Lift a comparison at the first left step through an arbitrary wait. -/
private theorem pending (hW : NomSepAlg.W1 𝔸 W) (hL : M.PersInv L) (a : Atom M c h e k)
    (le : room h ⊆ room j) (hj : supp j ⊆ D)
    (finish : ∀ {T t p g w v z}, D ⊆ T → L t p → Join p u g → Join h g w → Join j g v →
      Join k g z → Incl M T e d t z v)
    (ht : L t p) (hp : Join p u g) (hw : Join h g w) (hv : Join j g v) :
    Incl M D c d t w v := by
  constructor
  · intro B x y z he
    suffices H : ∀ {T f t w B x y z}, M.PExits T f t w B x y z → f = c → D ⊆ T →
        ∀ {p g v}, L t p → Join p u g → Join h g w → Join j g v → M.PExits T d t v B x y z from
      H he rfl subset_rfl ht hp hw hv
    intro T f t w B x y z run
    induction run with
    | ret =>
      intro eq
      exact (M.not_step_ret (eq.symm ▸ Mobile.alone a.mobile)).elim
    | step st hd tail ih =>
      rintro rfl hT p g v ht hp hw hv
      cases st with
      | left s =>
        obtain ⟨rfl, rfl, jz⟩ := atom_next a hw s
        rw [Finset.union_empty] at tail
        rw [Finset.empty_union]
        exact (finish hT ht hp hw hv jz).exits tail
      | right s =>
        obtain ⟨_, _, _, ht', hp', hw', hv', st'⟩ :=
          peer_step hW hL le (hj.trans hT) ht hp hw hv s hd
        exact .step (.right st') hd (ih rfl (hT.trans Finset.subset_union_left) ht' hp' hw' hv')
  · rintro ⟨_, _, _, run, _, fault⟩
    suffices H : ∀ {T f t w x y z}, M.PReaches T f t w x y z → AtFault M x y z → f = c → D ⊆ T →
        ∀ {p g v}, L t p → Join p u g → Join h g w → Join j g v → PoolFault M false T d t v from
      H run fault rfl subset_rfl ht hp hw hv
    intro T f t w x y z hr
    induction hr with
    | refl =>
      rintro hf rfl _ _ _ _ ht hp hw _
      exact (no_fault a hL ht hp hw hf).elim
    | step st hd tail ih =>
      rintro hf rfl hT p g v ht hp hw hv
      cases st with
      | left s =>
        obtain ⟨rfl, rfl, jz⟩ := atom_next a hw s
        rw [Finset.union_empty] at tail
        exact (finish hT ht hp hw hv jz).fault ⟨_, _, _, tail, by simp, hf⟩
      | right s =>
        obtain ⟨_, _, _, ht', hp', hw', hv', st'⟩ :=
          peer_step hW hL le (hj.trans hT) ht hp hw hv s hd
        exact fault_step (.right st') hd (ih hf rfl (hT.trans Finset.subset_union_left) ht' hp' hw' hv')
  · intro hd
    let R := fun T f t v => M.PDiv T f t v ∨ f = d ∧ D ⊆ T ∧
      ∃ p g w, L t p ∧ Join p u g ∧ Join h g w ∧ Join j g v ∧ M.PDiv T c t w
    refine ⟨R, .inr ⟨rfl, subset_rfl, p, g, w, ht, hp, hw, hv, hd⟩, ?_⟩
    intro T f t v rel
    have done : M.PDiv T f t v → f = ⊥ ∨ t = ⊥ ∨
        ∃ B x y z, M.PStep f t v B x y z ∧ Disjoint B T ∧ R (T ∪ B) x y z := by
      intro div
      rcases div.unfold with hb | hb | ⟨_, _, _, _, st, hd, tail⟩
      · exact .inl hb
      · exact .inr (.inl hb)
      · exact .inr (.inr ⟨_, _, _, _, st, hd, .inl tail⟩)
    rcases rel with div | ⟨rfl, hT, p, g, w, ht, hp, hw, hv, div⟩
    · exact done div
    rcases div.unfold with hb | hb | ⟨_, _, _, _, st, hd, tail⟩
    · exact (M.not_step_bot (hb ▸ Mobile.alone a.mobile)).elim
    · exact .inr (.inl hb)
    cases st with
    | left s =>
      obtain ⟨rfl, rfl, jz⟩ := atom_next a hw s
      rw [Finset.union_empty] at tail
      exact done ((finish hT ht hp hw hv jz).div tail)
    | right s =>
      obtain ⟨p', g', v', ht', hp', hw', hv', st'⟩ :=
        peer_step hW hL le (hj.trans hT) ht hp hw hv s hd
      exact .inr (.inr ⟨_, _, _, _, .right st', hd,
        .inr ⟨rfl, hT.trans Finset.subset_union_left, p', g', _, ht', hp', hw', hv', tail⟩⟩)

private theorem pool_drop (a : Atom M c h x i) (b : Atom M x i e k) (s : Atom M d h e k)
    (le : room i ⊆ room h ∨ room i ⊆ room k)
    (hW : NomSepAlg.W1 𝔸 W) (hL : M.PersInv L) (hh : supp h ⊆ D) (hk : supp k ⊆ D)
    (ht : L t p) (hp : Join p u g) (hw : Join h g w) : Incl M D c d t w w := by
  refine pending hW hL a subset_rfl hh ?_ ht hp hw hw
  intro T t p g w v z hT ht hp _ hv hz
  rcases le with left | right
  · refine pending hW hL b left (hh.trans hT) ?_ ht hp hz hv
    intro _ _ _ _ _ _ _ _ _ _ _ hj hk
    exact prepend s hj hk incl_self
  · obtain ⟨v', hv'⟩ := right ⟨_, hz⟩
    refine prepend s hv hv' (pending hW hL b right (hk.trans hT) ?_ ht hp hz hv')
    intro _ _ _ _ _ _ _ _ _ _ _ hj hk
    obtain rfl := join_func hj hk
    exact incl_self

private theorem pool_insert (a : Atom M c h x i) (b : Atom M x i e k) (s : Atom M d h e k)
    (ge : room h ∩ room k ⊆ room i)
    (hW : NomSepAlg.W1 𝔸 W) (hL : M.PersInv L) (hh : supp h ⊆ D)
    (ht : L t p) (hp : Join p u g) (hw : Join h g w) : Incl M D d c t w w := by
  refine pending hW hL s subset_rfl hh ?_ ht hp hw hw
  intro _ _ _ _ _ _ _ _ _ _ _ hj hk
  obtain ⟨_, hi⟩ := ge ⟨⟨_, hj⟩, ⟨_, hk⟩⟩
  exact prepend a hj hi (prepend b hi hk incl_self)

theorem atom_pool (a : Atom M c h x i) (b : Atom M x i e k) (s : Atom M d h e k)
    (le : room i ⊆ room h ∨ room i ⊆ room k) (ge : room h ∩ room k ⊆ room i)
    (hW : NomSepAlg.W1 𝔸 W) (hL : M.PersInv L) (hh : supp h ⊆ D) (hk : supp k ⊆ D)
    (ht : L t p) (hp : Join p u g) (hw : Join h g w) :
    (∀ B y z v, M.PExits D c t w B y z v ↔ M.PExits D d t w B y z v) ∧
      (PoolFault M false D c t w ↔ PoolFault M false D d t w) ∧
      (M.PDiv D c t w ↔ M.PDiv D d t w) := by
  have f := pool_drop a b s le hW hL hh hk ht hp hw
  have r := pool_insert a b s ge hW hL hh ht hp hw
  exact ⟨fun _ _ _ _ => ⟨f.exits, r.exits⟩, ⟨f.fault, r.fault⟩, ⟨f.div, r.div⟩⟩

private theorem flip_fault (hf : PoolFault M false D c t w) : PoolFault M false D t c w := by
  obtain ⟨_, _, _, hr, _, ha⟩ := hf
  exact ⟨_, _, _, hr.swap, by simp, ha.symm⟩

private theorem fault_free (hf : ¬ PoolFault M false D c t w) : FixedFrame.FaultFree M D c t w := by
  intro c' t' w' hr
  exact ⟨fun a κ eq h => hf ⟨_, _, _, hr, by simp, .inl ⟨a, κ, eq, h⟩⟩,
    fun a κ eq h => hf ⟨_, _, _, hr, by simp, .inr ⟨a, κ, eq, h⟩⟩⟩

private theorem inter_fault (𝒮 : M.Sched) (hE : M.Equivariant) (hI : M.NoInvent)
    (g : Known D c t w) (hf : PoolFault M false D c t w) : M.out (𝒮.inter c t) w = none := by
  have h := (Silmaril.SSA.SpawnLaws.faults_inter_iff 𝒮 hE hI g).mpr hf
  simp only [Machine.out, ite_eq_left h]

theorem atom_inter (a : Atom M c h x i) (b : Atom M x i e k) (s : Atom M d h e k)
    (le : room i ⊆ room h ∨ room i ⊆ room k) (ge : room h ∩ room k ⊆ room i)
    (hW : NomSepAlg.W1 𝔸 W) (hL : M.PersInv L) (hh : supp h ⊆ D) (hk : supp k ⊆ D)
    (ht : L t p) (hp : Join p u g) (hw : Join h g w)
    (𝒮 : M.Sched) (hE : M.Equivariant) (hI : M.NoInvent) (gc : Known D c t w)
    (gd : Known D d t w) :
    M.out (𝒮.inter c t) w = M.out (𝒮.inter d t) w ∧
      M.out (𝒮.inter t c) w = M.out (𝒮.inter t d) w := by
  obtain ⟨ex, fault, div⟩ := atom_pool a b s le ge hW hL hh hk ht hp hw
  have gc' : Known D t c w := ⟨gc.s₂, gc.s₁, gc.sw⟩
  have gd' : Known D t d w := ⟨gd.s₂, gd.s₁, gd.sw⟩
  by_cases hf : PoolFault M false D c t w
  · have hf' := fault.mp hf
    exact ⟨(inter_fault 𝒮 hE hI gc hf).trans (inter_fault 𝒮 hE hI gd hf').symm,
      (inter_fault 𝒮 hE hI gc' (flip_fault hf)).trans (inter_fault 𝒮 hE hI gd' (flip_fault hf')).symm⟩
  have eq : FixedFrame.PoolAgree M D c t d t w :=
    ⟨fault_free hf, fault_free (mt fault.mpr hf), fun o => by simp only [PExitsTo, ex], div⟩
  exact ⟨eq.inter 𝒮 hE hI gc gd, eq.swap.inter 𝒮 hE hI gc' gd'⟩

end SSA.MergeRuns.Proofs

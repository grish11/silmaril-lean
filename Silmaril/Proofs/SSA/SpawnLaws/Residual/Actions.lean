module

public import Silmaril.SSA.SpawnLaws.Residual.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Bounds

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Machine

universe u

variable {S : ActSig.{u}} {X Y Z : Type u} {c : Tree S.R X} {A : S.Act → Prop}
  {P : X → Prop} {Q : Y → Prop}

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}

attribute [local instance] Machine.instNominalPUnit

variable (s : M.Sched) (ch : A s.ch)

include ch in
theorem bounds_inter {d : Tree S.R Y} (hc : Bounds A P c) (hd : Bounds A Q d) :
    Bounds A (fun p => P p.1 ∧ Q p.2) (s.inter c d) := by
  classical
  let R := fun p : X × Y => P p.1 ∧ Q p.2
  let J := fun t => Bounds A R t ∨ ∃ c d, Bounds A P c ∧ Bounds A Q d ∧
    (t = s.inter c d ∨ t = s.interL c d ∨ t = s.interR c d)
  refine ⟨J, .inr ⟨c, d, hc, hd, .inl rfl⟩, ?_, ?_⟩
  · rintro p (h | ⟨c, d, hc, hd, eq⟩)
    · exact bounds_leaf (P := R) h
    rcases s.form_norm eq with ⟨eq, n, m⟩ | eq | eq
    · rw [s.inter_eq n m] at eq
      exact (Tree.ret_ne_node _ _ _ eq).elim
    · obtain ⟨x, y, rfl, rfl, rfl⟩ := Tree.side_eq_ret eq.symm
      exact ⟨bounds_leaf hc, bounds_leaf hd⟩
    · obtain ⟨y, x, rfl, rfl, rfl⟩ := Tree.side_eq_ret eq.symm
      exact ⟨bounds_leaf hc, bounds_leaf hd⟩
  · intro a κ h
    have done (b : Bounds A R (_root_.SSA.Tree.node a κ)) : A a ∧ ∀ r, J (κ r) :=
      ⟨(bounds_node b).1, fun r => .inl ((bounds_node b).2 r)⟩
    rcases h with h | ⟨c, d, hc, hd, eq⟩
    · exact done h
    rcases s.form_norm eq with ⟨eq, n, m⟩ | eq | eq
    · rw [s.inter_eq n m] at eq
      obtain rfl := Tree.node_act_inj eq
      obtain rfl := Tree.node_inj eq
      refine ⟨ch, fun r => .inr ⟨c, d, hc, hd, ?_⟩⟩
      by_cases e : r = s.l
      · exact .inr (.inl (ite_eq_left e))
      · exact .inr (.inr (ite_eq_right e))
    · rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a', κ', rfl⟩
      · exact (Tree.bot_ne_node _ _ (Tree.side_bot _ _ _ |>.symm.trans eq.symm)).elim
      · apply done
        rw [eq, s.interL_ret]
        exact bounds_bind hd fun _ hy => bounds_ret ⟨bounds_leaf hc, hy⟩
      · rw [s.interL_node] at eq
        obtain rfl := Tree.node_act_inj eq
        obtain rfl := Tree.node_inj eq
        exact ⟨(bounds_node hc).1, fun r => .inr ⟨_, d, (bounds_node hc).2 r, hd, .inl rfl⟩⟩
    · rcases Tree.cases d with rfl | ⟨y, rfl⟩ | ⟨a', κ', rfl⟩
      · exact (Tree.bot_ne_node _ _ (Tree.side_bot _ _ _ |>.symm.trans eq.symm)).elim
      · apply done
        rw [eq, s.interR_ret]
        exact bounds_bind hc fun _ hx => bounds_ret ⟨hx, bounds_leaf hd⟩
      · rw [s.interR_node] at eq
        obtain rfl := Tree.node_act_inj eq
        obtain rfl := Tree.node_inj eq
        exact ⟨(bounds_node hd).1, fun r => .inr ⟨c, _, hc, (bounds_node hd).2 r, .inl rfl⟩⟩

variable {t : Tree S.R (X × Th 𝔸 S)}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem bounds_close : Acts A (Sched.close t) ↔ Bounds A (fun p => Acts A p.2.1) t := by
  constructor
  · intro h
    exact bounds_mono (bounds_prefix h) fun _ ht => bounds_acts (bounds_prefix ht)
  · intro h
    exact bounds_acts (bounds_bind h fun _ ht =>
      bounds_of_acts (ht.bind fun _ => Acts.ret _ _))

include ch in
theorem acts_seq {k : X → Tree S.R (Y × Th 𝔸 S)}
    (ht : Acts A (Sched.close t)) (hk : ∀ x, Acts A (Sched.close (k x))) :
    Acts A (Sched.close (s.seqS t k)) := by
  rw [close_seq]
  exact bounds_acts (bounds_bind (bounds_close.mp ht) fun p h =>
    bounds_of_acts ((Acts.inter s ch h (hk p.1)).bind fun _ => Acts.ret _ _))

include ch in
theorem acts_join {d : Tree S.R (Y × Th 𝔸 S)}
    (ht : Acts A (Sched.close t)) (hd : Acts A (Sched.close d)) :
    Acts A (Sched.close (s.joinP t d)) := by
  refine bounds_close.mpr (bounds_bind (bounds_inter s ch (bounds_close.mp ht) (bounds_close.mp hd))
    fun p hp => bounds_ret ?_)
  obtain ⟨_, hs⟩ := s.finSupp_join2 p.1.2.2 p.2.2.2
  change Acts A (Tree.fs 𝔸 (s.join2 p.1.2.1 p.2.2.1)).1
  rw [Tree.fs_val hs]
  exact (Acts.inter s ch hp.1 hp.2).bind fun _ => Acts.ret _ _

include ch in
theorem acts_iter {d : X → Tree S.R ((Y ⊕ X) × Th 𝔸 S)} (hd : ∀ x, Acts A (Sched.close (d x)))
    (p : X × Th 𝔸 S) (hp : Acts A p.2.1) : Acts A (Sched.close (s.iterS d p)) := by
  refine bounds_close.mpr (bounds_dagger (P := fun p : X × Th 𝔸 S => Acts A p.2.1) ?_ hp)
  intro q hq
  have hr : Acts A (Sched.close (Tree.ret q)) := bounds_close.mpr (bounds_ret hq)
  refine bounds_bind (bounds_close.mp (acts_seq s ch hr hd)) fun v hv => bounds_ret ?_
  cases v.1 <;> exact hv

end Silmaril.SSA.SpawnLaws.Proofs

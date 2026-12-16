module

public import Silmaril.Proofs.SSA.BasePreservation.Tightening.Regular
public import Silmaril.SSA.BasePreservation.Expansion.Embedded.Thms
public import Silmaril.SSA.BasePreservation.Escape.Thms

/-! Recover the requested effects by the base equations and apply tightening
to S2 and S7 in Neel Krishnaswami's pinned calculus. -/

@[expose] public section

namespace SSA.BasePreservation.Tightening.Proofs
open Ref Nom SSA.Std SepAlg BaseStructure Conservativity.Sequential
open Silmaril.SSA.RestrictiveExits.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {A B : sig.Ty} {μ : Mode}

open Expansion Escape

variable {E : EffAlg (model N)} {L X : LTyR (model N) Γ l} {M Y : LTyR (model N) Γ k}
  {u : Reg sig Γ l} {v : Lbl sig Γ l k} {P Q : Assn (model N) Γ} {δ : E.E Γ} {ε : Fx}
  {s : RTm (model N) Γ l .reg} {t : RTm (model N) Γ l (.lab k)}

theorem tighten_lab (d : Der (specs N) E (.lab μ L (embed (model N) v) M))
    (hp : ∀ γ, Y.at γ ≤ M.at γ) (hx : Admits (specs N) B X (embed (model N) v) Y) :
    Core (.lab μ X (embed (model N) v) (Y.set .none)) := by
  refine change_lab (regular_lab d) (real_embed v) ?_ hx
  intro γ x
  rw [LTyR.at_set]
  exact hp γ x

theorem combine_reg (d : Der (specs N) E (.reg μ L (embed (model N) u) P δ))
    (hp : Q.Entails P) (p : Proven (.reg .part X (embed (model N) u) Q ε)) :
    Proven (.reg μ X (embed (model N) u) Q ε) := by
  obtain ⟨_, h⟩ := admits (show Typed (specs N) (HeapTypicality.effects N) .part X u Q from ⟨ε, p⟩)
  have dt := change_reg (regular_reg d) (real_embed u) hp h
  exact .eqEffectReg (toDer dt) (.reflReg p) p

theorem combine_lab (d : Der (specs N) E (.lab μ L (embed (model N) v) M))
    (hp : ∀ γ, Y.at γ ≤ M.at γ) (p : Proven (.lab .part X (embed (model N) v) Y)) :
    Proven (.lab μ X (embed (model N) v) Y) := by
  obtain ⟨_, h⟩ := admits (show Typed (specs N) (HeapTypicality.effects N) .part X v Y from p)
  exact .eqEffectLab (toDer (tighten_lab d hp h)) (LTyR.set_set _ _ _) (.reflLab p) p

theorem contract_reg (c : Contract (embed (model N) u) s) (d : Proven (.reg μ L (embed (model N) u) P ε)) :
    Proven (.reg μ L s P ε) ∧ Proven (.eqReg L (embed (model N) u) s P) := by
  obtain ⟨_, eq, rfl⟩ := c.reflect
  obtain ⟨e, h⟩ := rewrite_reg eq d (c.heap_reg (mono (regular_reg d) fun _ a => a.1))
  exact ⟨h, e⟩

theorem contract_lab (c : Contract (embed (model N) v) t) (d : Proven (.lab μ L (embed (model N) v) M)) :
    Proven (.lab μ L t M) ∧ Proven (.eqLab L (embed (model N) v) t M) := by
  obtain ⟨_, eq, rfl⟩ := c.reflect
  have h := c.heap_lab (mono (regular_lab d) fun _ a => a.1)
  have e := lift_heap eq (show Typed (specs N) (HeapTypicality.effects N) μ L v M from d)
  exact ⟨relabel e (LTyR.set_set _ _ _) d h, e⟩

theorem expand_reg {ν : Mode} (c : Extract ν s (embed (model N) u)) (d : Proven (.reg μ L s P ε)) :
    Proven (.reg μ L (embed (model N) u) P ε) ∧ Proven (.eqReg L s (embed (model N) u) P) := by
  obtain ⟨_, eq, rfl⟩ := c.contract.reflect
  have h := (c.at_mode μ).reg (Mode.Below.refl μ) (mono (regular_reg d) fun _ a => a.1)
  obtain ⟨e, ht⟩ := rewrite_reg eq.symm d h
  exact ⟨ht, e⟩

theorem expand_lab {ν : Mode} (c : Extract ν t (embed (model N) v)) (d : Proven (.lab μ L t M)) :
    Proven (.lab μ L (embed (model N) v) M) ∧ Proven (.eqLab L t (embed (model N) v) M) := by
  obtain ⟨z, eq, rfl⟩ := c.contract.reflect
  have h := (c.at_mode μ).lab (Mode.Below.refl μ) (mono (regular_lab d) fun _ a => a.1)
  have e := lift_heap eq.symm (show Typed (specs N) (HeapTypicality.effects N) μ L z M from d)
  exact ⟨relabel e (LTyR.set_set _ _ _) d h, e⟩

private theorem code {p} (u : LTm sig Γ l p) : Standard.HeapCode (embed (model N) u) := by
  induction u <;> simp_all [embed, Standard.HeapCode]

variable {R : Assn (model N) (A :: Addr :: Γ)} {w : Reg sig Γ (.arr A)}

theorem producer (d : Der (specs N) E (.reg .tot (.arr A (Standard.freshExit R) .one)
    (embed (model N) w) P δ)) : Standard.Producer R (embed (model N) w) P :=
  Standard.code_producer (code w) (mono (regular_reg d) fun _ h => h.1.1)

theorem obstruction (o : Obstruction N) (w : Reg sig o.site.Γ (.arr o.site.A)) :
    o.site.c ≠ embed (model N) w := by
  intro e
  have h := o.produce (Subst.id _)
  simp only [Site.produce, BaseStructure.subst, e, ← embed_subst, LTm.subst_id, Assn.substS_id,
    LTyR.substS_id] at h
  exact o.noCertificate (e.symm ▸ producer h)

end SSA.BasePreservation.Tightening.Proofs

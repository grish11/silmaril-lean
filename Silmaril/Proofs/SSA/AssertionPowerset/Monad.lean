module

public import Silmaril.SSA.AssertionPowerset.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.Proofs

open Silmaril.Relational.UB
open OmegaCompletePartialOrder

universe u
variable {H X Y Z : Type u}

theorem wp_le (d : Catastrophic X) (Q : X → Prop) :
    Catastrophic.wp Q d ↔ d ≤ Catastrophic.defined {x | Q x} := by
  induction d using WithTop.recTopCoe with
  | top => simp [Catastrophic.defined]
  | coe s => rw [Catastrophic.defined, WithTop.coe_le_coe]; rfl

theorem wp_ext {d d' : Catastrophic X}
    (h : ∀ Q, Catastrophic.wp Q d ↔ Catastrophic.wp Q d') : d = d' := by
  have le (a b : Catastrophic X)
      (sub : ∀ Q, Catastrophic.wp Q b → Catastrophic.wp Q a) : a ≤ b := by
    induction b using WithTop.recTopCoe with
    | top => exact le_top
    | coe s => exact (wp_le a (· ∈ s)).mp (sub _ (fun _ hx => hx))
  exact le_antisymm (le _ _ fun Q => (h Q).mpr) (le _ _ fun Q => (h Q).mp)

theorem wp_iSup {ι : Type*} (f : ι → Catastrophic X) (Q : X → Prop) :
    Catastrophic.wp Q (⨆ i, f i) ↔ ∀ i, Catastrophic.wp Q (f i) := by
  simp only [wp_le, iSup_le_iff]

theorem seq_iSup_left {ι : Type*} (f : ι → Beh H X) (k : X → Beh H Y) :
    seq (⨆ i, f i) k = ⨆ i, seq (f i) k := by
  funext h
  apply wp_ext
  intro Q
  simp only [seq, iSup_apply, Catastrophic.wp_bind, wp_iSup]

theorem seq_iSup_right {ι : Type*} [Nonempty ι] (c : Beh H X) (k : ι → X → Beh H Y) :
    seq c (⨆ i, k i) = ⨆ i, seq c (k i) := by
  funext h
  apply wp_ext
  intro Q
  simp only [seq, iSup_apply, Catastrophic.wp_bind, wp_iSup]
  induction c h using WithTop.recTopCoe with
  | top => simp
  | coe _ => exact ⟨fun ha i a hm => ha a hm i, fun ha a hm i => ha i a hm⟩

theorem seq_mono {c d : Beh H X} {k l : X → Beh H Y} (hc : c ≤ d) (hk : k ≤ l) :
    seq c k ≤ seq d l :=
  fun h => Catastrophic.bind_mono (hc h) fun a => hk a.1 a.2

theorem ret_seq (x : X) (k : X → Beh H Y) : seq (ret x) k = k x :=
  funext fun _ => Catastrophic.pure_bind ..

theorem seq_ret (c : Beh H X) : seq c ret = c :=
  funext fun _ => Catastrophic.bind_pure _

theorem seq_assoc (c : Beh H X) (k : X → Beh H Y) (l : Y → Beh H Z) :
    seq (seq c k) l = seq c fun x => seq (k x) l :=
  funext fun _ => Catastrophic.bind_assoc ..

theorem bot_seq (k : X → Beh H Y) : seq ⊥ k = ⊥ :=
  funext fun _ => Catastrophic.bind_bot _

theorem seq_bot_iff (c : Beh H X) (h : H) :
    seq c (⊥ : X → Beh H Y) h = ⊥ ↔ c h ≠ ⊤ := by
  change Catastrophic.bind (c h) (fun _ => ⊥) = ⊥ ↔ _
  induction c h using WithTop.recTopCoe with
  | top => simp
  | coe s =>
    refine ⟨fun _ => WithTop.coe_ne_top, fun _ => wp_ext fun Q => ?_⟩
    rw [Catastrophic.wp_bind]
    exact ⟨fun _ => Catastrophic.wp_bot, fun _ _ _ => Catastrophic.wp_bot⟩

private theorem chain_sup (c : Chain (Beh H X)) :
    ωSup c = ⨆ i, c i :=
  le_antisymm (ωSup_le _ _ (le_iSup _)) (iSup_le (le_ωSup c))

private theorem chain_sup_fn (c : Chain (Y → Beh H X)) :
    ωSup c = ⨆ i, c i :=
  le_antisymm (ωSup_le _ _ (le_iSup _)) (iSup_le (le_ωSup c))

theorem seq_cont_left (k : X → Beh H Y) : ωScottContinuous fun c => seq c k := by
  refine ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ h => seq_mono h le_rfl, fun c => ?_⟩
  rw [chain_sup, chain_sup]
  exact seq_iSup_left _ _

theorem seq_cont_right (c : Beh H X) : ωScottContinuous fun k : X → Beh H Y => seq c k := by
  refine ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ h => seq_mono le_rfl h, fun k => ?_⟩
  rw [chain_sup_fn, chain_sup]
  exact seq_iSup_right _ _

end Silmaril.SSA.AssertionPowerset.Proofs

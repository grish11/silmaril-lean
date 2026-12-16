module

public import Silmaril.SSA.AssertionPowerset.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.Monad

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset

open Silmaril.Relational.UB
open OmegaCompletePartialOrder

universe u
variable {H X Y Z : Type u}

theorem wp_le (d : Catastrophic X) (Q : X → Prop) :
    Catastrophic.wp Q d ↔ d ≤ Catastrophic.defined {x | Q x} :=
  Proofs.wp_le d Q

/-- All safety-sensitive, demonic postconditions together determine the outcome. -/
theorem wp_ext {d d' : Catastrophic X}
    (h : ∀ Q, Catastrophic.wp Q d ↔ Catastrophic.wp Q d') : d = d' :=
  Proofs.wp_ext h

theorem wp_iSup {ι : Type*} (f : ι → Catastrophic X) (Q : X → Prop) :
    Catastrophic.wp Q (⨆ i, f i) ↔ ∀ i, Catastrophic.wp Q (f i) :=
  Proofs.wp_iSup f Q

theorem ret_seq (x : X) (k : X → Beh H Y) : seq (ret x) k = k x :=
  Proofs.ret_seq x k

theorem seq_ret (c : Beh H X) : seq c ret = c :=
  Proofs.seq_ret c

theorem seq_assoc (c : Beh H X) (k : X → Beh H Y) (l : Y → Beh H Z) :
    seq (seq c k) l = seq c fun x => seq (k x) l :=
  Proofs.seq_assoc c k l

theorem bot_seq (k : X → Beh H Y) : seq ⊥ k = ⊥ :=
  Proofs.bot_seq k

/-- Right strictness holds precisely at safe inputs. -/
theorem seq_bot_iff (c : Beh H X) (h : H) :
    seq c (⊥ : X → Beh H Y) h = ⊥ ↔ c h ≠ ⊤ :=
  Proofs.seq_bot_iff c h

theorem seq_mono {c d : Beh H X} {k l : X → Beh H Y} (hc : c ≤ d) (hk : k ≤ l) :
    seq c k ≤ seq d l :=
  Proofs.seq_mono hc hk

theorem seq_iSup_left {ι : Type*} (f : ι → Beh H X) (k : X → Beh H Y) :
    seq (⨆ i, f i) k = ⨆ i, seq (f i) k :=
  Proofs.seq_iSup_left f k

/-- The continuation family must be nonempty. An earlier fault persists. -/
theorem seq_iSup_right {ι : Type*} [Nonempty ι] (c : Beh H X) (k : ι → X → Beh H Y) :
    seq c (⨆ i, k i) = ⨆ i, seq c (k i) :=
  Proofs.seq_iSup_right c k

theorem seq_cont_left (k : X → Beh H Y) : ωScottContinuous fun c => seq c k :=
  Proofs.seq_cont_left k

theorem seq_cont_right (c : Beh H X) : ωScottContinuous fun k : X → Beh H Y => seq c k :=
  Proofs.seq_cont_right c

/-- (M1) A concrete instance of Krishnaswami's continuous state monad interface. -/
@[reducible] noncomputable def contMonad (H : Type u) : SSA.ContMonad.{u} where
  T := Beh H
  ret := ret
  bind := seq
  ret_bind := ret_seq
  bind_ret := seq_ret
  bind_assoc := seq_assoc
  bot_bind := bot_seq
  bind_cont_left := seq_cont_left
  bind_cont_right := seq_cont_right

/-- (M2) Contextual sequencing and least-fixed-point iteration for λ_lab. -/
@[reducible] noncomputable def model (H : Type u) : SSA.IndexedElgotFreyd.{u} (Type u) :=
  (contMonad H).toIndexedElgotFreyd

end Silmaril.SSA.AssertionPowerset

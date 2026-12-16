module

public import Silmaril.SSA.Krishnaswami.Par.SeqDiv.Thms

/-!
# Two-thread observations in Neel Krishnaswami's SSA machine

Silmaril definitions for *ssa-v2*, `notes/lab-assertions-par.md` §7.4(c,d).
See `NOTICES/KrishnaswamiSSA` for attribution and source revision.
-/

@[expose] public section
universe u
namespace SSA.FixedFrame
open Nom SepAlg Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] (M : Machine 𝔸 S W)

/-- Neither thread has a faulting next action at any reachable pool configuration. -/
def FaultFree (D : Finset 𝔸) (c : Tree S.R X) (t : Tree S.R Y) (w : W) : Prop :=
  ∀ e f v, M.PReaches D c t w e f v →
    (∀ a κ, e = Tree.node a κ → M.step a v ≠ none) ∧
    (∀ a κ, f = Tree.node a κ → M.step a v ≠ none)

/-- Two safe pools have the same nominal exits (including the final world) and may diverge
together. This uses the pool relations directly, even if `M` has no scheduler action. -/
structure PoolAgree (D : Finset 𝔸) (c : Tree S.R X) (t : Tree S.R Y)
    (c' : Tree S.R X) (t' : Tree S.R Y) (w : W) : Prop where
  safe : FaultFree M D c t w
  safe' : FaultFree M D c' t' w
  exits : ∀ o, M.PExitsTo D c t w o ↔ M.PExitsTo D c' t' w o
  div : M.PDiv D c t w ↔ M.PDiv D c' t' w

/-- No two-thread test at part `h` separates the alternatives. A test chooses a peer of
any result type with a persistent invariant on its own part, an outer frame and known
names extending `s`. The peer may block and may inhale. -/
def Beside (s : Finset 𝔸) (c c' : Tree S.R X) (h : W) : Prop :=
  ∀ {Y : Type u} [Nominal 𝔸 Y] {J : Tree S.R Y → W → Prop}, M.PersInv J →
    ∀ {t : Tree S.R Y} {k u r w : W}, J t k → Join k u r → Join h r w →
      ∀ {D : Finset 𝔸}, s ⊆ D → Supports (↑D : Set 𝔸) t → supp w ⊆ D →
        PoolAgree M D c t c' t w

end SSA.FixedFrame

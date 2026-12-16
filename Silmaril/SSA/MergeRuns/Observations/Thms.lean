module

public import Silmaril.SSA.MergeRuns.Thms
import Silmaril.Proofs.SSA.MergeRuns.Observations

/-!
# Finite and infinite observations in terms of traces

Silmaril characterizations for Neel Krishnaswami's *ssa-v2*, §§7.5–7.6.
See `NOTICES/KrishnaswamiSSA`. These criteria require neither mobility
nor safety. Use `replay` to construct each segment from `Cov`.
-/

public section
universe u
namespace SSA.MergeRuns
open Nom SepAlg Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W} {c d e : Tree S.R X} {h i k : W} {q r : E.Q}
  {D B N : Finset 𝔸} {hs : List W} {qs : List E.Q} {ms : List (Finset 𝔸 × Bool)}
  {J : Tree S.R X → W → Prop}

/-- A finite trace must end at the specified return, with the exact two name sets. -/
theorem exits_iff (hf : E.Fits h q) {y : X} :
    M.AExits E D c h q B N y k r ↔
      ∃ hs qs ms, Trace M E D c h q B N (Tree.ret y) k r hs qs ms :=
  Proofs.exits_iff hf

/-- For finite coverage the thread may still be running. -/
theorem covers_iff (hf : E.Fits h q) :
    M.ACovers E D c h q r ↔ ∃ B N e k hs qs ms, Trace M E D c h q B N e k r hs qs ms :=
  Proofs.covers_iff hf

/-- The next operation must be undefined in the joined world. -/
theorem faultAt_iff (hf : E.Fits h q) :
    FaultAt M E D c h q r ↔ ∃ B N a κ k w hs qs ms,
      Trace M E D c h q B N (Tree.node a κ) k r hs qs ms ∧
      Join k (E.frame r) w ∧ M.step a w = none :=
  Proofs.faultAt_iff hf

/-- After a finite trace, the thread can diverge with the environment fixed. -/
theorem divAt_iff (hf : E.Fits h q) :
    M.ADivAt E D c h q r ↔ ∃ B N e k hs qs ms,
      Trace M E D c h q B N e k r hs qs ms ∧ M.ADiv E (D ∪ B ∪ N) e k r :=
  Proofs.divAt_iff hf

/-- At each boundary either the thread is bottom or a **nonempty** finite
sequence of thread steps reaches another boundary. No environment moves are allowed. -/
theorem div_iff :
    M.ADiv E D c h q ↔ ∃ I : Finset 𝔸 → Tree S.R X → W → Prop, I D c h ∧
      ∀ T d i, I T d i → d = ⊥ ∨ ∃ B e k hs,
        Trace M E T d i q B ∅ e k q hs [q] [] ∧ 2 ≤ hs.length ∧ I (T ∪ B) e k :=
  Proofs.div_iff

/-- An infinite run is equivalent to a system of linked finite traces.
Each trace must contain a marked move and land in the system again with the
enlarged name set. The mark can be anywhere in the trace. -/
theorem infs_iff (hf : E.Fits h q) :
    M.AInfs E D c h q ↔ ∃ I : Finset 𝔸 → Tree S.R X → W → E.Q → Prop, I D c h q ∧
      ∀ T d i p, I T d i p → ∃ B N e k r hs qs ms N₀,
        Trace M E T d i p B N e k r hs qs ms ∧ (N₀, true) ∈ ms ∧ I (T ∪ B ∪ N) e k r :=
  Proofs.infs_iff hf

end SSA.MergeRuns

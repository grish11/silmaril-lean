module

public import Silmaril.SSA.RoundNames.CachedName.Defs
public import Silmaril.SSA.RoundNames.Receipt.Thms
import Silmaril.Proofs.SSA.RoundNames.CachedName.Fit
import Silmaril.Proofs.SSA.RoundNames.CachedName.Names
import Silmaril.Proofs.SSA.RoundNames.CachedName.Safe
import Silmaril.Proofs.SSA.RoundNames.CachedName.Lookup
import Silmaril.Proofs.SSA.RoundNames.CachedName.Publish
import Silmaril.Proofs.SSA.RoundNames.CachedName.Compare

/-! A fixed-start coverage counterexample on Neel Krishnaswami's standard
machine of threads. The two programs fail the uniform order. -/

public section
namespace SSA.Pool.RoundNames.Receipt.Cache
open _root_.SSA Nom SepAlg Pool PoolTraces.History
open scoped Pointwise ProdAlg

/-- The single-join script is a named observer. -/
theorem collector : PoolScripts.Visible collect reserve :=
  Proofs.collector

/-- Both cache values give supported starts of that observer. -/
theorem supported {v : Val Nat} (hv : v.names ⊆ reserve) :
    Start (collect.test reserve) reserve (table v) 0 (output (.num 0)) (some result) (collect.atPos reserve 0) :=
  Proofs.supported hv

/-- Every cache value fits with the same outside handle, independently of the tree. -/
theorem fits (v : Val Nat) (c : Code) : Fits Std.Fml.sem (initial v c) frame :=
  Proofs.fits v c

/-- The write and stop are valid on runs. -/
theorem source_valid : ValidRuns machine Std.Fml.sem (fun _ => Set.univ) stopping reserve
    (publish (.name 4)) (output (.num 0)) :=
  Proofs.source_valid

/-- The lock protocol is valid on runs for every value the invariant allows. -/
theorem target_valid : ValidRuns machine Std.Fml.sem (fun _ => Set.univ) stopping reserve
    lookup (output (.num 0)) :=
  Proofs.target_valid

/-- The target tree, part, token and identity omit the secret. -/
theorem apart (v : Val Nat) : Apart 4 (initial v lookup) :=
  Proofs.apart v

variable {E : Env Nat (Heap Nat) Formula PUnit} [MulAction (FinPerm Nat) E.Q] {q : E.Q} {v : Val Nat}

/-- The target can reach the publisher of the cached value without an outside move. -/
theorem prelude (hv : v.names ⊆ reserve) (named : E.Named reserve)
    (state : Supports (↑reserve : Set Nat) q) (eq : E.part q = frame) :
    Along machine Std.Fml.sem E [] (reserve, initial v lookup, q) (reserve, initial v (publish v), q) :=
  Proofs.prelude hv named state eq

/-- At the original start the target covers every named observer with this frame. -/
theorem fixed : CoversAt machine Std.Fml.sem reserve
    (initial (.name 4) (publish (.name 4))) (initial (.name 4) lookup) frame :=
  Proofs.fixed

/-- Before the join, the table contains the stopped payload. -/
theorem publication (v : Val Nat) : ∃ N D,
    Logged machine Std.Fml.sem (collect.test reserve) [] (turns v N)
      (reserve, initial v (publish (.name 4)), collect.atPos reserve 0)
      (D, stopped v, collect.atPos reserve 0) ∧ Fits Std.Fml.sem (stopped v) frame :=
  Proofs.publication v

/-- One public history line collects the very part the source wrote. -/
theorem collection (v : Val Nat) : ∃ N D σ,
    Logged machine Std.Fml.sem (collect.test reserve)
      (collect.history reserve (fun π => ∀ a ∈ reserve, π a = a) 1) (turns v N)
      (reserve, initial v (publish (.name 4)), collect.atPos reserve 0) (D, σ, collect.atPos reserve 1) :=
  Proofs.collection v

/-- The stopped payload is directly accessible and is outside the edit set. -/
theorem exposed (v : Val Nat) : Exposed keys 4 (stopped v).toTbl frame :=
  Proofs.exposed v

/-- Neither of these two private steps receives any payload. -/
theorem no_receipt (v : Val Nat) (N : Finset Nat) (w : Nat) :
    ∀ t ∈ turns v N, ¬ t.took Std.Fml.sem w :=
  Proofs.no_receipt v N w

/-- Fixed-start coverage and an initially separate target do not force a source receipt. -/
theorem counterexample :
    CoversAt machine Std.Fml.sem reserve (initial (.name 4) (publish (.name 4))) (initial (.name 4) lookup) frame ∧
    Apart 4 (initial (.name 4) lookup) ∧ Exposed keys 4 (stopped (.name 4)).toTbl frame ∧
    ∃ N D, Logged machine Std.Fml.sem (collect.test reserve) [] (turns (.name 4) N)
      (reserve, initial (.name 4) (publish (.name 4)), collect.atPos reserve 0)
      (D, stopped (.name 4), collect.atPos reserve 0) ∧ ∀ t ∈ turns (.name 4) N, ¬ t.took Std.Fml.sem 4 :=
  Proofs.counterexample

/-- Changing only the cached name preserves the formula, layout and tokens. -/
theorem edit : Patch Std.Fml.sem 4 keys (table (.name 4)) (table (.name 5)) :=
  Proofs.edit

/-- Conservative supply holds at the original start. -/
theorem supplied : Stored 4 (table (.name 4)) := Proofs.supplied

/-- No initial free or stopped part now supplies 4. -/
theorem cleared : ¬ Stored 4 (table (.name 5)) :=
  Proofs.cleared

/-- The same script cannot collect 4 from the target at the edited start. -/
theorem distinguished :
    ¬ Covers machine Std.Fml.sem (collect.test reserve) reserve (initial (.name 5) lookup)
      (collect.atPos reserve 0) (collect.atPos reserve 1) :=
  Proofs.distinguished

/-- Finite coverage fails there. -/
theorem changed :
    ¬ CoversAt machine Std.Fml.sem reserve
      (initial (.name 5) (publish (.name 4))) (initial (.name 5) lookup) frame :=
  Proofs.changed

/-- Applying the source-receipt theorem excludes the full uniform premise. -/
theorem not_ordered :
    ¬ LeR machine Std.Fml.sem stopping reserve (publish (.name 4)) lookup (output (.num 0)) :=
  Proofs.not_ordered

end SSA.Pool.RoundNames.Receipt.Cache

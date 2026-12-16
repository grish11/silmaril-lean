module

public import Silmaril.SSA.MergeRuns.Defs
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms
import Silmaril.Proofs.SSA.MergeRuns.Trace

/-!
# Merging actual runs beside changing frames

Silmaril proofs for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-par.md`
§§7.5–7.6. See `NOTICES/KrishnaswamiSSA` for attribution and source revision.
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

/-- A mobile edge is a genuine step on the part alone. -/
theorem Mobile.alone (s : Mobile M c h B e k) : M.Step c h B e k :=
  s (join_emp h) (join_emp k) (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)

/-- Obtain a mobile edge from a persistent thread and a step on its own part. -/
theorem Mobile.of_inv (hj : M.PersInv J) (hc : J c h) (s : M.Step c h B e k) :
    Mobile M c h B e k :=
  fun j j' hf => hj.move hc (join_emp h) s (join_emp k) j j' hf

/-- A persistent action suffices on an individual edge, even with an unsafe continuation. -/
theorem Mobile.of_action (hW : NomSepAlg.W1 𝔸 W) {a : S.Act} {κ : S.R a → Tree S.R X}
    (ha : M.PersAct a) (h0 : M.step a h ≠ none) (s : M.Step (Tree.node a κ) h B e k) :
    Mobile M (Tree.node a κ) h B e k :=
  fun j j' hf => ha.step_move hW h0 (join_emp h) s (join_emp k) j j' hf

/-- Erase the two lists and the move labels. -/
theorem Trace.runs (t : Trace M E D c h q B N e k r hs qs ms) : M.ARuns E D c h q B N e k r :=
  Proofs.runs t

/-- Every actual run starting in a compatible frame has a trace. -/
theorem trace_of_runs (t : M.ARuns E D c h q B N e k r) (hf : E.Fits h q) :
    ∃ hs qs ms, Trace M E D c h q B N e k r (h :: hs) (q :: qs) ms :=
  Proofs.trace t hf

/-- Every trace is a witness to the original list criterion. -/
theorem Trace.covers (t : Trace M E D c h q B N e k r hs qs ms) : Cov E.Fits hs qs :=
  Proofs.covers t

/-- Read the exact environment walk, including unmarked moves. -/
theorem Trace.walk (t : Trace M E D c h q B N e k r hs qs ms) : Walk E q N r qs ms :=
  Proofs.walk t

/-- The invariant makes each step of the trace mobile. -/
theorem Trace.path (t : Trace M E D c h q B N e k r hs qs ms) (hj : M.PersInv J) (hc : J c h) :
    Path M c h B e k hs :=
  Proofs.path t hj hc

/-- Realize any compatible shuffle of mobile steps and environment moves.
The names within each path are already pairwise disjoint. -/
theorem replay [MulAction (FinPerm 𝔸) E.Q] (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (g : AKnown E D c h q) (p : Path M c h B e k hs) (a : Walk E q N r qs ms)
    (hb : Disjoint B (D ∪ N)) (hn : Disjoint N D) (cv : Cov E.Fits hs qs) :
    Trace M E D c h q B N e k r hs qs ms :=
  Proofs.replay hI hW g p a hb hn cv

/-- Exact finite criterion. Persistence is only needed for the forward implication. -/
theorem trace_iff [MulAction (FinPerm 𝔸) E.Q] (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (g : AKnown E D c h q) (hj : M.PersInv J) (hc : J c h) :
    Trace M E D c h q B N e k r hs qs ms ↔
      Path M c h B e k hs ∧ Walk E q N r qs ms ∧ Disjoint B (D ∪ N) ∧ Disjoint N D ∧
        Cov E.Fits hs qs :=
  ⟨fun t => ⟨t.path hj hc, t.walk, t.runs.disjoint, t.runs.names_disjoint, t.covers⟩,
    fun ⟨p, a, hb, hn, cv⟩ => replay hI hW g p a hb hn cv⟩

end SSA.MergeRuns

module

public import Silmaril.SSA.MergeRuns.Defs
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostMoves.Thms
import Silmaril.Proofs.SSA.MergeRuns.Trace
import Silmaril.Proofs.SSA.MergeRuns.Room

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

/-- It suffices to check only successful, frame-preserving steps. In particular,
the invariant need not rule out a fault at the next node. -/
theorem Trace.path_of (t : Trace M E D c h q B N e k r hs qs ms)
    (edge : ∀ {c h g w B d i v}, J c h → Join h g w → M.Step c w B d v → Join i g v →
      Mobile M c h B d i ∧ J d i) (hc : J c h) :
    Path M c h B e k hs :=
  Proofs.path_of t edge hc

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

/-- Finite runs characterized without a safety assumption. The forward direction
requires mobility and closure only for successful edges preserving their frame. -/
theorem runs_iff [MulAction (FinPerm 𝔸) E.Q] (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (g : AKnown E D c h q) (hf : E.Fits h q)
    (edge : ∀ {c h g w B d i v}, J c h → Join h g w → M.Step c w B d v → Join i g v →
      Mobile M c h B d i ∧ J d i) (hc : J c h) :
    M.ARuns E D c h q B N e k r ↔
      ∃ hs qs ms, Path M c h B e k hs ∧ Walk E q N r qs ms ∧ Disjoint B (D ∪ N) ∧
        Disjoint N D ∧ Cov E.Fits hs qs :=
  Proofs.runs_iff hI hW g hf edge hc

/-- Necessary and sufficient to drop the middle part of a triple for **all**
finite frame lists. Necessity uses the common compatible frame `emp`. -/
theorem drop_iff {V : Type*} [SepAlg V] (l m r : V) :
    (∀ gs, Cov (fun h g => g ∈ room h) [l, m, r] gs → Cov (fun h g => g ∈ room h) [l, r] gs) ↔
      room m ⊆ room l ∨ room m ⊆ room r :=
  Proofs.drop_iff l m r

/-- Insertion only needs frames fitting both endpoints to fit the middle part.
Either inclusion in the second line of §7.5 implies this sharp condition. -/
theorem insert_iff {V : Type*} [SepAlg V] (l m r : V) :
    (∀ gs, Cov (fun h g => g ∈ room h) [l, r] gs → Cov (fun h g => g ∈ room h) [l, m, r] gs) ↔
      room l ∩ room r ⊆ room m :=
  Proofs.insert_iff l m r

/-- A finite stretch of monotonically growing or shrinking room can be
replaced by its endpoints in any surrounding pair of lists. -/
theorem monotone_cov {V Q' : Type*} [SepAlg V] (f : Q' → V) (pre mid tl : List V) (l r : V)
    (ord : List.Pairwise (fun a b => room a ⊆ room b) (l :: (mid ++ [r])) ∨
      List.Pairwise (fun a b => room b ⊆ room a) (l :: (mid ++ [r]))) (qs : List Q') :
    Cov (fun h q => f q ∈ room h) (pre ++ l :: (mid ++ r :: tl)) qs ↔
      Cov (fun h q => f q ∈ room h) (pre ++ l :: r :: tl) qs :=
  Proofs.monotone_cov f pre mid tl l r ord qs

variable {pre tl : List W} {l m n : W}

/-- Replace the finite thread path, preserving the exact environment walk,
name totals and residual configuration. The original run need not be safe. -/
theorem Trace.replace [MulAction (FinPerm 𝔸) E.Q] (t : Trace M E D c h q B N e k r hs qs ms)
    (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (g : AKnown E D d h q)
    {xs : List W} (p : Path M d h B e k xs) (cv : Cov E.Fits xs qs) :
    Trace M E D d h q B N e k r xs qs ms :=
  replay hI hW g p t.walk t.runs.disjoint t.runs.names_disjoint cv

/-- §7.5, first line, inside any prefix and suffix of an actual run. -/
theorem Trace.drop [MulAction (FinPerm 𝔸) E.Q]
    (t : Trace M E D c h q B N e k r (pre ++ l :: m :: n :: tl) qs ms)
    (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (g : AKnown E D d h q)
    (p : Path M d h B e k (pre ++ l :: n :: tl)) (le : room m ⊆ room l ∨ room m ⊆ room n) :
    Trace M E D d h q B N e k r (pre ++ l :: n :: tl) qs ms :=
  t.replace hI hW g p (Proofs.drop_cov E.frame le t.covers)

/-- §7.5, second line, with the sharp intersection condition. -/
theorem Trace.insert [MulAction (FinPerm 𝔸) E.Q]
    (t : Trace M E D c h q B N e k r (pre ++ l :: n :: tl) qs ms)
    (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (g : AKnown E D d h q)
    (p : Path M d h B e k (pre ++ l :: m :: n :: tl)) (ge : room l ∩ room n ⊆ room m) :
    Trace M E D d h q B N e k r (pre ++ l :: m :: n :: tl) qs ms :=
  t.replace hI hW g p (Proofs.insert_cov E.frame ge t.covers)

/-- If both paths exist, any finite monotone stretch and its shortcut admit
exactly the same environment walks to the common residual. -/
theorem trace_monotone_iff [MulAction (FinPerm 𝔸) E.Q] {mid : List W}
    (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (gc : AKnown E D c h q) (gd : AKnown E D d h q)
    (pc : Path M c h B e k (pre ++ l :: (mid ++ n :: tl)))
    (pd : Path M d h B e k (pre ++ l :: n :: tl))
    (ord : List.Pairwise (fun a b => room a ⊆ room b) (l :: (mid ++ [n])) ∨
      List.Pairwise (fun a b => room b ⊆ room a) (l :: (mid ++ [n]))) :
    Trace M E D c h q B N e k r (pre ++ l :: (mid ++ n :: tl)) qs ms ↔
      Trace M E D d h q B N e k r (pre ++ l :: n :: tl) qs ms := by
  have cv := monotone_cov E.frame pre mid tl l n ord qs
  exact ⟨fun t => t.replace hI hW gd pd (cv.mp t.covers),
    fun t => t.replace hI hW gc pc (cv.mpr t.covers)⟩

/-- Append an observation of the common residual after a finite edit.
This includes divergence after finite interference and infinitely many marked moves. -/
theorem Trace.show (t : Trace M E D c h q B N e k r hs qs ms) {ob : AOb 𝔸 W E.Q X}
    (ho : M.AShow E (D ∪ B ∪ N) e k r ob) : M.AShow E D c h q (ob.pre B N) :=
  t.runs.show ho

/-- A fault reachable from the residual is reachable after the prefix. -/
theorem FaultAt.of_runs (t : M.ARuns E D c h q B N e k r) {z : E.Q}
    (hf : FaultAt M E (D ∪ B ∪ N) e k r z) : FaultAt M E D c h q z := by
  obtain ⟨_, _, _, _, w, a, κ, r', hj, he, hf⟩ := hf
  exact ⟨_, _, _, _, w, a, κ, t.trans r', hj, he, hf⟩

end SSA.MergeRuns

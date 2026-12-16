module

public import Silmaril.SSA.FixedFrame.Thms
public import Silmaril.SSA.Krishnaswami.Thread.DetCounterDiv.Thms
import Silmaril.Proofs.SSA.FixedFrame.Token

/-!
# Moving frames distinguish more than two-thread outcomes

Silmaril proofs for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-par.md`
§7.4(d), on his `Machine.DetCounter` machine. See `NOTICES/KrishnaswamiSSA`.
-/

public section
universe u
namespace SSA.FixedFrame.Token
open Nom Machine DetCounter

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Both alternatives have a common local, never-blocked invariant at the held token. -/
theorem local_unblocked :
    ∃ L : Tree sig.{u}.R PUnit.{u + 1} → DetCounter.Tok.{u} → Prop,
      (mach 𝔸).LocalInv L ∧ (mach 𝔸).Unblocked L ∧ L ⊥ Tok.held ∧ L freeBot Tok.held :=
  Proofs.local_unblocked

/-- With the token held, the only outcome of either tree in any compatible frame
is divergence. In particular, the trees agree in Krishnaswami's fixed-frame sense. -/
theorem agree_bot_freeBot : (mach 𝔸).Agree ⊥ freeBot {Tok.held} :=
  Proofs.agree_bot_freeBot

/-- §7.4(d). The converse of `beside_of_agreeNom` fails for every choice of
known names, even for the local, never-blocked pair in `local_unblocked`. -/
theorem strict (s : Finset 𝔸) :
    Beside (mach 𝔸) s ⊥ freeBot Tok.held ∧ ¬ (mach 𝔸).AgreeNom s ⊥ freeBot Tok.held :=
  Proofs.strict s

/-- The only possible peer part and outer frame are both absent. For every peer
safe on that part, both pools are fault-free, may diverge and have no exits.
No bound on the names of the peer is needed in this machine. -/
theorem pools {Y : Type u} [Nominal 𝔸 Y] (D : Finset 𝔸) (t : Tree sig.{u}.R Y)
    (hf : ¬ (mach 𝔸).Faults t Tok.absent) :
    PoolAgree (mach 𝔸) D ⊥ t freeBot t Tok.held ∧
      (mach 𝔸).PDiv D freeBot t Tok.held ∧ ∀ o, ¬ (mach 𝔸).PExitsTo D freeBot t Tok.held o :=
  Proofs.pools D t hf

/-- A concrete safe peer can finish taking the token only beside the release.
The pool outcomes still agree, since the other thread diverges. -/
theorem take_progress (D : Finset 𝔸) :
    ¬ (mach 𝔸).Faults takeT Tok.absent ∧ PoolAgree (mach 𝔸) D ⊥ takeT freeBot takeT Tok.held ∧
      (mach 𝔸).PReaches D freeBot takeT Tok.held ⊥ (Tree.ret PUnit.unit) Tok.held ∧
      ¬ (mach 𝔸).PReaches D (⊥ : Tree sig.{u}.R PUnit.{u + 1}) takeT Tok.held
        ⊥ (Tree.ret PUnit.unit) Tok.held :=
  Proofs.take_progress D

end SSA.FixedFrame.Token

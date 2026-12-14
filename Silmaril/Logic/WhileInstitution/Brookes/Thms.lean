module

public import Silmaril.Logic.WhileInstitution.Brookes.Defs
public import Silmaril.Logic.WhileInstitution.Programs.Thms
public import Silmaril.Semantics.While.Brookes.Thms

/-! # Contiguous completion and sequential inclusion -/

public section

namespace Silmaril.Logic.WhileInstitution.Brookes

open CategoryTheory
open Institution.Observational (Sentence)
open Silmaril.Semantics.Brookes (Behavior Command Runs)
open Silmaril.Semantics.While.Syntax (Cmd PCmd)
open Silmaril.Semantics.While.Brookes (denotePar_toPar)

variable {Store : Type*}

/-- A single accepted pair is equivalent to some accepted word with no gaps. -/
theorem mem_endpoints_iff (c : Command Store) (s t : Store) :
    (s, t) ∈ endpoints c ↔ ∃ w, c.accepts w () ∧ Runs s w t :=
  ⟨fun h => ⟨[(s, t)], h, .cons (.nil t)⟩,
    fun ⟨_, h, run⟩ => c.stable h (run.reduces_singleton (c.nonempty h))⟩

universe u v a g

variable {Sign : Type u} [Category.{v} Sign] (A : Sign ⥤ Type a) (G : Sign ⥤ Type g)
  (S : Sign) (atom : A.obj S → Command Store) (guard : G.obj S → Behavior Store Bool)

/-- Both models use the same leaf and guard behaviors at this signature. -/
theorem reduct :
    (includeSeqComorphism A G (Store × Store)).mod S (parModel atom guard) =
      seqModel atom guard :=
  funext fun p => congrArg endpoints (denotePar_toPar atom guard p)

/-- Inclusion preserves and reflects both comparisons in these particular models. -/
theorem sat_toPar (φ : Sentence (Cmd (A.obj S) (G.obj S))) :
    (parInst A G (Store × Store)).Sat (S := S) (parModel atom guard) (φ.map Cmd.toPar) ↔
      (seqInst A G (Store × Store)).Sat (S := S) (seqModel atom guard) φ :=
  holds_fold_toPar endpoints _ atom _ _ _ _ φ

/-- An extra final skip leaves every completion unchanged. -/
theorem sat_seq_skip (p : Cmd (A.obj S) (G.obj S)) :
    (seqInst A G (Store × Store)).Sat (S := S) (seqModel atom guard) (.eq (.seq p .skip) p) :=
  congrArg endpoints (Command.seq_skip _)

/-- The guard reads zero, the peer writes one, and the selected arm writes two.
The observed pair (0, 2) refutes refinement by either serial order. -/
theorem byte_interference :
    let write := fun v : UInt8 => Semantics.Brookes.While.effect (fun _ t => t = v)
    let guard := fun _ : Unit => Semantics.Brookes.While.test (fun x : UInt8 => x == 0)
    let check : PCmd UInt8 Unit := .ite () (.atom 2) .skip
    let peer := PCmd.atom 1
    ¬Sentence.Holds (parModel write guard) (.le (.par check peer) (.seq check peer)) ∧
      ¬Sentence.Holds (parModel write guard) (.le (.par check peer) (.seq peer check)) :=
  let h := Semantics.Brookes.While.byte_interference
  ⟨fun le => h.2.1 (le (a := (0, 2)) h.1), fun le => h.2.2 (le (a := (0, 2)) h.1)⟩

end Silmaril.Logic.WhileInstitution.Brookes

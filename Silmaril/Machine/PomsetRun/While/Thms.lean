module

public import Silmaril.Machine.PomsetRun.While.Defs
public import Silmaril.Machine.PomsetRun.Thms
public import Silmaril.Semantics.Pomset.While.Thms
import Silmaril.Proofs.Machine.PomsetRun.While.Composition

/-! # Compositional finite observations and coherent infinite prefixes -/

public section

namespace Silmaril.Machine.PomsetRun.While

open Semantics Semantics.Pomset.While

universe u v w x y

variable {S : Type u} {A : Type v} {L : Type w} {O : Type x} {M : Model S A L O}
variable {C D : Language.{y} L} {g : Bool → Language.{y} L} {s t : S} {os : List O}

theorem finishes_seq_iff :
    Finishes M (seq C D) s os t ↔
      ∃ m xs ys, Finishes M C s xs m ∧ Finishes M D m ys t ∧ xs ++ ys = os :=
  Proofs.finishes_seq_iff

/-- Split the occurrence labels, but check the machine on the entire interleaving.
Neither projected word has to execute in isolation. -/
theorem finishes_par_iff :
    Finishes M (par C D) s os t ↔
      ∃ P ∈ C, ∃ Q ∈ D, ∃ (as : List A) (tags : List (L ⊕ L)),
        as.map M.label = tags.map (Sum.elim id id) ∧
        P.IsLinearization (tags.filterMap Sum.getLeft?) ∧
        Q.IsLinearization (tags.filterMap Sum.getRight?) ∧
        M.lts.MTr s as t ∧ as.flatMap M.emit = os :=
  Proofs.finishes_par_iff

theorem finishes_branch_iff :
    Finishes M (branch g C D) s os t ↔
      Finishes M (seq (g true) C) s os t ∨ Finishes M (seq (g false) D) s os t :=
  Proofs.finishes_branch_iff

theorem finishes_loop_iff (hg : ∀ B ∈ g true, Nonempty B.E) :
    Finishes M (loop g C) s os t ↔ ∃ n, Finishes M (unroll g C n) s os t :=
  Proofs.finishes_loop_iff hg

/-- A single member supplies all finite prefixes of the same state path. -/
theorem RunsForever.prefixes {a : ℕ → A} {path : ℕ → S} (h : RunsForever M C a path) :
    ∃ P ∈ C, ∀ n, PrefixAccepts M P (path 0)
      ((List.ofFn (fun i : Fin n => a i.val)).flatMap M.emit) (path n) :=
  Proofs.RunsForever.prefixes h

end Silmaril.Machine.PomsetRun.While

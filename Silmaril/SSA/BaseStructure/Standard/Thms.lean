module

public import Silmaril.SSA.BaseStructure.Standard.Defs
import Silmaril.Proofs.SSA.BaseStructure.Standard.Erase

/-!
# Structural rules for the standard heap

Extends Neel Krishnaswami's *ssa-v2*, §§1.3–1.8 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Standard

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Sg : Specs (Std.model 𝔸)} {Γ : Ctx Std.sig}

/-! ## Discarding effect guarantees while keeping the refinements -/

section

/-- On any label type the empty suffix forgets all effect guarantees. -/
theorem seq_none {l : Std.sig.LTy} (L : LTyR (Std.model 𝔸) Γ l) :
    L.seq .none = L.set .none :=
  Proofs.seq_none L

variable {m : Mode} {l k : Std.sig.LTy} {L : LTyR (Std.model 𝔸) Γ l}
  {M : LTyR (Std.model 𝔸) Γ k} {P : Assn (Std.model 𝔸) Γ} {ε : Fx}

/-- A region typing with no use of read-only invariance has a regular typing
at the same assertions with unconstrained exit and region effects. -/
theorem erase_reg {r : RTm (Std.model 𝔸) Γ l .reg}
    (h : On Sg (HeapTypicality.effects 𝔸) NoInv (.reg m L r P ε)) :
    On Sg (HeapTypicality.effects 𝔸) Regular (.reg m (L.seq .none) r P Fx.none) :=
  Proofs.erase_reg h

/-- Erase all effects from a label typing while preserving the mode and refinements. -/
theorem erase_lab {t : RTm (Std.model 𝔸) Γ l (.lab k)}
    (h : On Sg (HeapTypicality.effects 𝔸) NoInv (.lab m L t M)) :
    On Sg (HeapTypicality.effects 𝔸) Regular (.lab m (L.seq .none) t (M.seq .none)) :=
  Proofs.erase_lab h

end

end SSA.BaseStructure.Standard

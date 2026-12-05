module

public import Silmaril.Semantics.SparcTso.Footprint.Thms
public import Silmaril.Semantics.SparcTso.Buffered.Thms

/-!
# SPARC TSO: footprints meet the §3.3 buffers

The environment lists `Ls` of §3.4 and the buffers `Buf` of §3.3 are both
`List (Loc × Val)`. The final global state of an environment footprint is the
§3.3 `β` (`Buf.lookup`) of the list. This is the instance of Cor. 3.16
(`τ↾Loc = β(Λ↾A_w)`) for environment footprints.
-/

public section

namespace Silmaril.Semantics.SparcTso

universe v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

theorem lastWrite_eq_lookup (L : List (Loc × Val)) (x : Loc) :
    lastWrite L x = Buf.lookup L x := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [← List.singleton_append, Buf.lookup_append, ← ih]; rfl

/-- For `(σ, τ) ∈ ⟦L⟧*`, `τ(x) = β_L(x)`. -/
theorem envFp_final_eq_lookup {L : List (Loc × Val)} {s : Footstep Loc Val}
    (h : s ∈ envFp L) (x : Loc) : s.2 (.glob x) = Buf.lookup L x := by
  rw [← lastWrite_eq_lookup]; exact ((mem_envFp_iff L s).1 h).2.2.2 x

end Silmaril.Semantics.SparcTso

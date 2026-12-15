module

public import Silmaril.Logic.WhileInstitution.SparcTso.Defs
import Silmaril.Semantics.Pomset.Thms

/-! # Comparing isomorphism-closed buffered observations -/

public section

namespace Silmaril.Proofs.Logic.WhileInstitution.SparcTso

open Silmaril.Logic.WhileInstitution.SparcTso Silmaril.Semantics
open Silmaril.Semantics.SparcTso

variable {Loc V : Type*} [DecidableEq Loc]

theorem buffered_subset_iff (c d : Cmd Loc V) :
    buffered c ⊆ buffered d ↔ ∀ L, SetSim (c.pt L) (d.pt L) := by
  constructor
  · rintro h L ⟨P, K⟩ hP
    have obs : (L, P, K) ∈ buffered c := ⟨P, hP, ⟨Pomset.Iso.refl P⟩⟩
    obtain ⟨Q, hQ, ⟨i⟩⟩ := h obs
    exact ⟨(Q, K), hQ, ⟨i.symm⟩, rfl⟩
  · rintro h ⟨L, R, K⟩ ⟨P, hP, ⟨i⟩⟩
    obtain ⟨⟨Q, J⟩, hQ, ⟨j⟩, eq⟩ := h L (P, K) hP
    change K = J at eq
    subst J
    exact ⟨Q, hQ, ⟨j.symm.trans i⟩⟩

end Silmaril.Proofs.Logic.WhileInstitution.SparcTso

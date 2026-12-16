module

public import Silmaril.SSA.Krishnaswami.Complete.Complete.Thms

/-!
# The identification used in the syntactic model

New Silmaril results for Neel Krishnaswami, *ssa-v2*, notes/proofs.md
§§9.3–9.4. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace SSA.SequentialFoundations

open CategoryTheory

variable {S : Sig}

/-- The actual maps used by the interpreter on the syntax quotient. -/
def typeIso (A : Syn S) : A ≅ Syn.ty A where
  hom := Syn.mk (Syn.enc A)
  inv := Syn.mk (Syn.dec A)
  hom_inv_id := Syn.mk_eq_mk.mpr (Syn.dec_enc A)
  inv_hom_id := Syn.mk_eq_mk.mpr (Syn.enc_dec A)

end SSA.SequentialFoundations

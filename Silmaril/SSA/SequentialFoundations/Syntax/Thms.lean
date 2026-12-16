module

public import Silmaril.SSA.SequentialFoundations.Syntax.Defs
import Silmaril.Proofs.SSA.SequentialFoundations.Syntax

/-! # Recovery of terms in Neel Krishnaswami's syntactic model -/

@[expose] public section

namespace SSA.SequentialFoundations

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {S : Sig} {Γ : Ctx S} {A B : Syn S}

/-- Type interpretation in the syntactic model is propositionally the identity. -/
theorem type_eq (A : Syn S) : A = Syn.ty A :=
  Proofs.type_eq A

/-- Faithfulness here uses the definition of the pure quotient by subsumed equations. -/
theorem pure_injective : Function.Injective ((Syn.K S).pure : (A ⟶ B) → Syn.KHom S A B) :=
  Proofs.pure_injective

theorem interpP_iff (v w : Tm S .pure Γ A) :
    (Syn.interp S).interpP v = (Syn.interp S).interpP w ↔ PEqv v w :=
  Proofs.interpP_iff v w

theorem interpP_decode (v : Tm S .pure Γ A) :
    (Syn.interp S).interpP v ≫ (typeIso A).inv = Syn.mk (v.subst (Syn.unpackAt (.var .z))) :=
  Proofs.interpP_decode v

/-- The inverse terms implement transport, with no hidden automorphism of the syntax. -/
theorem typeIso_eq (A : Syn S) : typeIso A = eqToIso (type_eq A) :=
  Proofs.typeIso_eq A

/-- The packed term itself gives the denotation, after transport of the result type. -/
theorem interp_packed (a : Tm S .imp Γ A) :
    HEq ((Syn.interp S).interp a) (Syn.kmk (a.subst (Syn.unpackAt (.var .z)))) :=
  Proofs.interp_packed a

theorem interpP_packed (v : Tm S .pure Γ A) :
    HEq ((Syn.interp S).interpP v) (Syn.mk (v.subst (Syn.unpackAt (.var .z)))) :=
  Proofs.interpP_packed v

/-- A primitive effect denotes its own one-variable application. -/
theorem interp_eop (f : S.EOp) :
    HEq ((Syn.interp S).eop f) (Syn.kmk (.eop f (.var .z) : Tm S .imp [S.esrc f] _)) :=
  Proofs.interp_eop f

theorem interp_pop (p : S.POp) :
    HEq ((Syn.interp S).pop p) (Syn.mk (.pop p (.var .z) : Tm S .pure [S.psrc p] _)) :=
  Proofs.interp_pop p

end SSA.SequentialFoundations

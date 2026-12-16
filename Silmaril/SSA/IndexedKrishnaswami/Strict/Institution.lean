module

public import Silmaril.SSA.IndexedKrishnaswami.Strict.Retract
public import Silmaril.SSA.IndexedKrishnaswami.Validation
public import Silmaril.SSA.CalculusInstitution.ModelTransport

/-!
# Indexed institutions for Krishnaswami's ANF and strict tree equations

At each normalized judgment, quotient operands by identical expansion
in the corresponding grammar. The groupoids below retain all changes of
effect representation over a common value category.
-/

@[expose] public section

namespace SSA.Indexed

open CategoryTheory Silmaril.Logic.Institution
open Silmaril.SSA.CalculusInstitution Silmaril.SSA.IndexedProducts

def anfTrees (d : Dialect) : TermPresentation anf where
  Raw {S} j := AnfTree d S j.1 j.2
  split _ := AnfTree.split d

def strictTrees (d : Dialect) : TermPresentation strict where
  Raw {S} j := StrictTree d S j.1 j.2
  split _ := StrictTree.split d

universe u v w i
variable (d : Dialect) {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
  [Distributive V] {H : Type i} (K : H → IndexedElgotFreyd.{w} V)

namespace AnfTree

def institution : Signature d ⥤ Room :=
  Indexed.institution d (anfTrees d) (Freyd.anfRegion.withIsos K)

def binaryIso :
    institution d K ≅ expansion d ⋙ (Freyd.anfRegion.withIsos K).institution :=
  expansionIso d _ _

def dialectIso (e : Dialect) :
    institution d K ≅ ((signatureEquivalence d).trans (signatureEquivalence e).symm).functor ⋙
      institution e K :=
  changeDialect d _ _ e _

variable {d} {P Q : Signature d} {S : Sig} {Γ L : Ctx S}

/-- Import two trees through an arbitrary vocabulary map. -/
def equate (f : S ⟶ Profile.expand P) (r s : AnfTree d S Γ L) :
    Sentence (anfTrees d).language (Profile.expand P) :=
  ⟨S, f, ⟨(Γ, L), (split d).classOf r, (split d).classOf s⟩⟩

theorem map_equate (g : P ⟶ Q) (f : S ⟶ Profile.expand P) (r s : AnfTree d S Γ L) :
    ((institution d K).map g).sen (equate f r s) = equate (f ≫ (expansion d).map g) r s := rfl

theorem reduct (g : P ⟶ Q) :
    ((institution d K).map g).mod = Freyd.reduct K ((expansion d).map g) := rfl

theorem sat_equate (M : Freyd.Model K (Profile.expand P)) (f : S ⟶ Profile.expand P)
    (r s : AnfTree d S Γ L) :
    ((institution d K).obj P).Sat M (equate f r s) ↔
      (M.restrict f).interp.interpL r.rgn.tr = (M.restrict f).interp.interpL s.rgn.tr := Iff.rfl

theorem sat_iso {M N : Freyd.Model K (Profile.expand P)} (e : Freyd.ModelIso M N)
    (p : Sentence (anfTrees d).language (Profile.expand P)) :
    ((institution d K).obj P).Sat N p ↔ ((institution d K).obj P).Sat M p :=
  e.sat_anf (decode (anfTrees d) p)

/-- Inline the link only after decoding the operands in the local vocabulary. -/
def inline (p : Sentence (anfTrees d).language (Profile.expand P)) :
    Equation Silmaril.SSA.CalculusInstitution.labels (Profile.expand P) :=
  Freyd.inlineRegion ((decode (anfTrees d) p).translate anfToRegion.equation)

theorem valid_iff (p : Sentence (anfTrees d).language (Profile.expand P)) :
    (∀ M, ((Indexed.institution d (anfTrees d) Freyd.anfRegion.{0,0,0}.categorical).obj P).Sat M p) ↔
      LEqv (inline p).lhs (inline p).rhs :=
  Freyd.lexical_linked_iff ((decode (anfTrees d) p).translate anfToRegion.equation)

end AnfTree

namespace StrictTree

def institution : Signature d ⥤ Room :=
  Indexed.institution d (strictTrees d) (Freyd.strictRegion.withIsos K)

def binaryIso :
    institution d K ≅ expansion d ⋙ (Freyd.strictRegion.withIsos K).institution :=
  expansionIso d _ _

def dialectIso (e : Dialect) :
    institution d K ≅ ((signatureEquivalence d).trans (signatureEquivalence e).symm).functor ⋙
      institution e K :=
  changeDialect d _ _ e _

variable {d} {P Q : Signature d} {S : Sig} {Γ L : Ctx S}

/-- Import two trees through an arbitrary vocabulary map. -/
def equate (f : S ⟶ Profile.expand P) (r s : StrictTree d S Γ L) :
    Sentence (strictTrees d).language (Profile.expand P) :=
  ⟨S, f, ⟨(Γ, L), (split d).classOf r, (split d).classOf s⟩⟩

theorem map_equate (g : P ⟶ Q) (f : S ⟶ Profile.expand P) (r s : StrictTree d S Γ L) :
    ((institution d K).map g).sen (equate f r s) = equate (f ≫ (expansion d).map g) r s := rfl

theorem reduct (g : P ⟶ Q) :
    ((institution d K).map g).mod = Freyd.reduct K ((expansion d).map g) := rfl

theorem sat_equate (M : Freyd.Model K (Profile.expand P)) (f : S ⟶ Profile.expand P)
    (r s : StrictTree d S Γ L) :
    ((institution d K).obj P).Sat M (equate f r s) ↔
      (M.restrict f).interp.interpL r.rgn.tr = (M.restrict f).interp.interpL s.rgn.tr := Iff.rfl

theorem sat_iso {M N : Freyd.Model K (Profile.expand P)} (e : Freyd.ModelIso M N)
    (p : Sentence (strictTrees d).language (Profile.expand P)) :
    ((institution d K).obj P).Sat N p ↔ ((institution d K).obj P).Sat M p :=
  e.sat_strict (decode (strictTrees d) p)

/-- Inline the link only after decoding the operands in the local vocabulary. -/
def inline (p : Sentence (strictTrees d).language (Profile.expand P)) :
    Equation Silmaril.SSA.CalculusInstitution.labels (Profile.expand P) :=
  Freyd.inlineRegion ((decode (strictTrees d) p).translate strictToRegion.equation)

theorem valid_iff (p : Sentence (strictTrees d).language (Profile.expand P)) :
    (∀ M, ((Indexed.institution d (strictTrees d) Freyd.strictRegion.{0,0,0}.categorical).obj P).Sat M p) ↔
      LEqv (inline p).lhs (inline p).rhs :=
  Freyd.lexical_linked_iff ((decode (strictTrees d) p).translate strictToRegion.equation)

end StrictTree

end SSA.Indexed

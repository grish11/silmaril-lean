module

public import Silmaril.SSA.IndexedKrishnaswami.Strict.Institution
public import Silmaril.SSA.IndexedKrishnaswami.Nesting

/-!
# Comparing lexical, ANF, strict and checked flat presentations

Changing grammar changes the shape of the binary syntax. For this
comparison use Krishnaswami's provable equality of lexical regions.
-/

@[expose] public section

namespace SSA.Indexed

open CategoryTheory Silmaril.SSA.CalculusInstitution Silmaril.SSA.IndexedProducts

variable {S : Sig} {Γ L : Ctx S} {d : Dialect}

/-- Use the checked graph's own dominance derivation. -/
def Flat.strictTree (p : Flat d S Γ L) : StrictTree d S Γ L :=
  StrictTree.quote d (p.der.sreg p.expand.prog)

theorem Flat.strictTree_rgn (p : Flat d S Γ L) : p.strictTree.rgn = p.region.expand :=
  (congrArg SSA.Ord.SRgn.rgn (StrictTree.expand_quote d (p.der.sreg p.expand.prog))).trans
    ((SSA.Ord.Iface.Der.rgn_sreg p.expand.prog p.der).trans p.expand_region.symm)

/-- Erase directly, without a second normalization pass. Krishnaswami's
erasure chooses a dominance derivation for the resulting program. -/
noncomputable def StrictTree.flat (t : StrictTree d S Γ L) : Flat d S Γ L :=
  Flat.quote d t.expand.erase

theorem StrictTree.flat_strictTree (t : StrictTree d S Γ L) : t.flat.strictTree.rgn = t.rgn := by
  rw [Flat.strictTree_rgn, Flat.expand_region]
  change programToRegion.term (j := (Γ, L)) t.flat.expand = _
  rw [flat, Flat.expand_quote]
  exact t.expand.reg_erase

namespace Provable

def anfMeaning (r : AnfTree d S Γ L) : Meaning S Γ L := Quotient.mk _ r.rgn

def strictMeaning (r : StrictTree d S Γ L) : Meaning S Γ L := Quotient.mk _ r.rgn

theorem meaning_anfTree (r : Region d S Γ L) : anfMeaning r.anfTree = tree r :=
  Quotient.sound r.anfTree_eqv

theorem meaning_strict (r : AnfTree d S Γ L) : strictMeaning r.strict = anfMeaning r :=
  Quotient.sound r.strict_eqv

theorem meaning_strictTree (p : Flat d S Γ L) : strictMeaning p.strictTree = graph p :=
  congrArg (Quotient.mk _) p.strictTree_rgn

theorem meaning_flat (r : StrictTree d S Γ L) : graph r.flat = strictMeaning r :=
  (meaning_strictTree r.flat).symm.trans (congrArg (Quotient.mk _) r.flat_strictTree)

noncomputable def anfSplit (d : Dialect) : Split (AnfTree d S Γ L) (Meaning S Γ L) where
  expand := anfMeaning
  quote m := ((treeSplit d).quote m).anfTree
  expand_quote m := (meaning_anfTree _).trans ((treeSplit d).expand_quote m)

noncomputable def strictSplit (d : Dialect) : Split (StrictTree d S Γ L) (Meaning S Γ L) where
  expand := strictMeaning
  quote m := ((anfSplit d).quote m).strict
  expand_quote m := (meaning_strict _).trans ((anfSplit d).expand_quote m)

noncomputable def anfTrees (d : Dialect) : TermPresentation language where
  Raw {S} j := AnfTree d S j.1 j.2
  split _ := anfSplit d

noncomputable def strictTrees (d : Dialect) : TermPresentation language where
  Raw {S} j := StrictTree d S j.1 j.2
  split _ := strictSplit d

private theorem compare_to {X Y Z : Type} (s : Split X Z) (t : Split Y Z)
    (x : X) (y : Y) (h : t.expand y = s.expand x) : s.compare t (s.classOf x) = t.classOf y :=
  (congrArg t.equiv.symm h.symm).trans (t.equiv.symm_apply_apply (t.classOf y))

theorem compare_anfTree (t : Region d S Γ L) :
    ((treeSplit d).compare (anfSplit d)) ((treeSplit d).classOf t) =
      (anfSplit d).classOf t.anfTree :=
  compare_to (treeSplit d) (anfSplit d) t t.anfTree (meaning_anfTree t)

theorem compare_strictTree (p : Flat d S Γ L) :
    ((graphSplit d).compare (strictSplit d)) ((graphSplit d).classOf p) =
      (strictSplit d).classOf p.strictTree :=
  compare_to (graphSplit d) (strictSplit d) p p.strictTree (meaning_strictTree p)

theorem compare_anf (t : AnfTree d S Γ L) :
    ((anfSplit d).compare (strictSplit d)) ((anfSplit d).classOf t) =
      (strictSplit d).classOf t.strict :=
  compare_to (anfSplit d) (strictSplit d) t t.strict (meaning_strict t)

theorem compare_strict (t : StrictTree d S Γ L) :
    ((strictSplit d).compare (graphSplit d)) ((strictSplit d).classOf t) =
      (graphSplit d).classOf t.flat :=
  compare_to (strictSplit d) (graphSplit d) t t.flat (meaning_flat t)

universe u v w i
variable (d : Dialect) {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
  [Distributive V] {H : Type i} (K : H → IndexedElgotFreyd.{w} V)

noncomputable def anfIso :
    institution d (trees d) (fragment.withIsos K) ≅
      institution d (anfTrees d) (fragment.withIsos K) :=
  expansionIso d _ _ ≪≫ (expansionIso d _ _).symm

noncomputable def strictIso :
    institution d (anfTrees d) (fragment.withIsos K) ≅
      institution d (strictTrees d) (fragment.withIsos K) :=
  expansionIso d _ _ ≪≫ (expansionIso d _ _).symm

noncomputable def flattenIso :
    institution d (strictTrees d) (fragment.withIsos K) ≅
      institution d (programs d) (fragment.withIsos K) :=
  expansionIso d _ _ ≪≫ (expansionIso d _ _).symm

end Provable
end SSA.Indexed

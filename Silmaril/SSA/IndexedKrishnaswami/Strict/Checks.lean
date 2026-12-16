module

import Silmaril.SSA.IndexedKrishnaswami.Strict.Thms
import Silmaril.SSA.Krishnaswami.Model.Rel.Thms

/-! # Clients of the strict and ANF public header -/

namespace SSA.Indexed.NormalTree.Tests

open CategoryTheory Silmaril.SSA.CalculusInstitution

variable {S : Sig} {Γ L : Ctx S} (a b : S.Ty)

private abbrev indexed {n : Nat} : Form .mixed n := .indexed (.inr rfl)
private abbrev triple : Fin 3 → S.Ty := Fin.cases a (two b a)

-- An empty switch typechecks even with no outer exits.
example (v : Atom .mixed S Γ .zero) :
    (AnfTree.cases indexed Fin.elim0 v (L := []) (fun i => i.elim0)).expand =
      .let_ v.expand impossible := rfl

example (v : Atom .mixed S Γ .zero) :
    Rgn.Eqv (StrictTree.finish (.cases indexed Fin.elim0 v (J := []) (fun i => i.elim0))).rgn
      (Rgn.abort v.expand.tm) :=
  StrictTree.finish_eqv _

-- An empty pattern still binds unit. A singleton ANF switch binds its argument.
example (k : StrictTree .mixed S (.unit :: Γ) L) :
    (StrictTree.unpack indexed Fin.elim0 (.tuple indexed Fin.elim0 fun i => i.elim0) k).expand =
      .let_ .unit k.expand := rfl

example (v : Atom .unaryBinary S Γ a) (r : AnfTree .unaryBinary S (a :: Γ) L) :
    (AnfTree.cases .unary (fun _ => a) v (fun _ => r)).expand = .let_ v.expand r.expand := rfl

-- No let is legal in the corresponding strict terminator.
example (v : Atom .unaryBinary S Γ a) (r : Exit .unaryBinary S (a :: Γ) L) :
    (Exit.cases .unary (fun _ => a) v (fun _ => r)).expand =
      .case (.inl v.expand) r.expand (.abort (.var .z)) := rfl

-- Distinct mixed binary spellings become identical operands in the institution.
example (v : Atom .mixed S Γ (.prod a b)) (r : StrictTree .mixed S (b :: a :: Γ) L) :
    StrictTree.unpack indexed (two a b) v r ≠ StrictTree.unpack (.binary (by decide)) (two a b) v r := by
  intro h
  cases h

example (v : Atom .mixed S Γ (.prod a b)) (r : StrictTree .mixed S (b :: a :: Γ) L) :
    (StrictTree.split .mixed).classOf (.unpack indexed (two a b) v r) =
      (StrictTree.split .mixed).classOf (.unpack (.binary (by decide)) (two a b) v r) :=
  ((StrictTree.split .mixed).classOf_eq_iff _ _).mpr rfl

-- Binary switch, indexed tag and mixed arms in one ANF node.
example (v : Atom .mixed S Γ b) (k : ∀ i, AnfTree .mixed S (two a b i :: Γ) L) :
    Rgn.Eqv (AnfTree.cases (.binary (by decide)) (two a b) (.tag indexed (two a b) 1 v) k).rgn
      ((k 1).rgn.subst₁ v.expand.tm) :=
  AnfTree.cases_tag _ (two a b) indexed 1 v k

-- A three-field pattern lowers to two pair lets with the residual
-- product in the newest slot after the first split.
example (v : Atom .mixed S Γ (product.fold (triple a b)))
    (k : StrictTree .mixed S (a :: b :: .prod b a :: a :: Γ) L) :
    (StrictTree.unpack indexed (triple a b) v k).expand =
      .letpair v.expand (.letpair (.var .z) k.expand) := rfl

-- Retrieve the middle field past the intermediate tail and the last field.
example (v : ∀ i, Atom .mixed S Γ (triple a b i)) :
    Rgn.Eqv (AnfTree.unpack indexed (triple a b) (.tuple indexed (triple a b) v)
      (.br (.z : Var [b] b) (.var (field (triple a b) 1)))).rgn (.br .z (v 1).expand.tm) := by
  refine (AnfTree.unpack_tuple _ _ _ _ _).trans (.of_eq ?_)
  simp only [AnfTree.rgn, AnfTree.expand, SSA.Ord.ARgn.rgn, Atom.expand, SSA.Ord.Val.tm,
    Rgn.subst, Tm.subst, Tm.up_pure]
  exact congrArg _ (fill_field (Subst.id Γ) (triple a b) (fun i => (v i).expand.tm) 1)

-- Endpoints share a payload type, but only the third arm executes.
private def arms (e : S.EOp) (l : AnfTree .mixed S (S.esrc e :: Γ) [S.etrg e])
    (m : AnfTree .mixed S (b :: Γ) [S.etrg e]) :
    (i : Fin 3) → AnfTree .mixed S (triple (S.esrc e) b i :: Γ) [S.etrg e] :=
  Fin.cases l (Fin.cases m fun _ => .eop e (.var .z) (.br .z (.var .z)))

example (e : S.EOp) (v : Atom .mixed S Γ (S.esrc e))
    (l : AnfTree .mixed S (S.esrc e :: Γ) [S.etrg e]) (m : AnfTree .mixed S (b :: Γ) [S.etrg e]) :
    Rgn.Eqv (AnfTree.cases indexed (triple (S.esrc e) b)
      (.tag indexed (triple (S.esrc e) b) 2 v) (arms b e l m)).strict.rgn
      ((AnfTree.eop e (.var .z) (.br .z (.var .z)) : AnfTree .mixed S (S.esrc e :: Γ) [S.etrg e]).rgn.subst₁
        v.expand.tm) :=
  AnfTree.strict_cases_tag indexed (triple (S.esrc e) b) indexed 2 v (arms b e l m)

-- Two effectful instructions with the same mixed profile. A signature
-- map may identify them. Before the map, a relation separates them.
private abbrev profile : Signature .mixed where
  Base := Empty
  POp := Empty
  EOp := Bool
  psrc := Empty.elim
  ptrg := Empty.elim
  esrc _ := .prod (.nullary (by decide)) Fin.elim0
  etrg _ := .prod indexed Fin.elim0

private abbrev sig := Profile.expand profile

private def collapse : sig ⟶ sig :=
  { SigMap.identity sig with eop := fun _ => true }

private def signal (x : Bool) : AnfTree .mixed sig [] [.unit] :=
  .eop x (.tuple indexed Fin.elim0 (fun i => i.elim0)) (.br .z (.var .z))

private abbrev K (_ : Unit) := TypeModel.rel.{0}

private def witness : Freyd.Model K sig where
  bg := ()
  interp.base := Empty.elim
  interp.pop p := p.elim
  interp.eop e := fun _ => {_a | e = true}

private theorem identified (M : Freyd.Model K sig) :
    ((AnfTree.institution .mixed K).obj profile).Sat M
      (AnfTree.equate (P := profile) collapse (signal false) (signal true)) := by
  apply (AnfTree.sat_equate K M collapse _ _).mpr
  simp only [signal, AnfTree.rgn, AnfTree.expand, SSA.Ord.ARgn.rgn, Rgn.tr, Interp.interpL_C, Interp.interp]
  rfl

private theorem unit_mem : () ∈ witness.interp.interp ((Tm.unit : Tm sig .pure [] .unit).up (ε := .imp)) () := by
  rw [witness.interp.interp_up]
  exact Set.mem_singleton _

private theorem exits (x : Bool) :
    Sum.inr () ∈ witness.interp.interpL (signal x).rgn.tr () ↔ x = true := by
  simp only [signal, AnfTree.rgn, AnfTree.expand, SSA.Ord.ARgn.rgn, Rgn.tr, Interp.interpL_C,
    Atom.expand, Ord.tuple, Connective.pack, SSA.Ord.Val.tm, Interp.interp]
  exact ⟨fun ⟨_, ⟨_, _, h⟩, _⟩ => h, fun h => ⟨(), ⟨(), unit_mem, h⟩, rfl⟩⟩

private theorem separated : ¬ ((AnfTree.institution .mixed K).obj profile).Sat witness
    (AnfTree.equate (P := profile) (𝟙 sig) (signal false) (signal true)) := by
  intro h
  have e : witness.interp.interpL (signal false).rgn.tr = witness.interp.interpL (signal true).rgn.tr := h
  exact Bool.false_ne_true ((exits false).mp (e.symm ▸ (exits true).mpr rfl))

example (M : Freyd.Model K sig) :
    ((StrictTree.institution .mixed K).obj profile).Sat M
      (StrictTree.equate (P := profile) collapse (signal false).strict (signal true).strict) :=
  (AnfTree.sat_strict K M collapse _ _).mpr (identified M)

example : ¬ ((StrictTree.institution .mixed K).obj profile).Sat witness
    (StrictTree.equate (P := profile) (𝟙 sig) (signal false).strict (signal true).strict) :=
  fun h => separated ((AnfTree.sat_strict K witness (𝟙 sig) _ _).mp h)

end SSA.Indexed.NormalTree.Tests

module

public import Silmaril.SSA.LexicalComparison.Loops.Thms
public import Silmaril.SSA.Krishnaswami.Lex.Sem.Thms
public import Silmaril.SSA.Krishnaswami.Complete.Freyd.Thms

/-! Semantic clients of Neel Krishnaswami's soundness and completeness theorems. -/

public section

universe u v w

namespace SSA.LexicalComparison

open CategoryTheory

variable {S : Sig} {Γ L : Ctx S}

/-- The structured term denotes the translated region in any indexed model. -/
theorem interp_lower {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
    [Distributive V] {K : IndexedElgotFreyd.{w} V} (I : Interp S K) (r : Rgn S Γ L) :
    I.interp (lower r) = I.interpL r.tr :=
  (I.sound (lower_eqv r)).symm.trans (I.interp_D_reg r.tr)

/-- Small unindexed Elgot Freyd models suffice to separate inherited classes. -/
theorem inherited_iff_freyd {r s : Rgn S Γ L} :
    Rgn.Eqv r s ↔ ∀ (V : Type) [Category.{0} V] [CartesianMonoidalCategory V] [Distributive V]
      (F : ElgotFreyd.{0} V) (I : Interp S F.toIndexed), I.interpL r.tr = I.interpL s.tr :=
  LEqv.iff_interp_elgotFreyd

end SSA.LexicalComparison

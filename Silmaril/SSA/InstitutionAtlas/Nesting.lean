module

public import Silmaril.SSA.IndexedKrishnaswami.Nesting

/-!
# Nest before or after changing dialect

Use Neel Krishnaswami's ordinary and lexical SSA modulo inherited
λ_lab equality. The two paths agree on linked equations and on model
reducts, including the signature coherence for a change of dialect.
-/

public section

namespace Silmaril.SSA.InstitutionAtlas

open CategoryTheory _root_.SSA.Indexed
open Silmaril.SSA.CalculusInstitution

universe i w v u

/-- This square commutes as natural isomorphisms of the room functors.
The target spelling need not be the source spelling. -/
theorem nest_change (d e : Dialect) {H : Type i} (K : H → World.{w,v,u}) :
    Provable.nestingIso d K ≪≫
      changeDialect d (Provable.trees d) (Provable.fragment.inFamily K) e (Provable.trees e) =
    changeDialect d (Provable.programs d) (Provable.fragment.inFamily K) e (Provable.programs e) ≪≫
      Functor.isoWhiskerLeft ((signatureEquivalence d).trans (signatureEquivalence e).symm).functor
        (Provable.nestingIso e K) := by
  unfold Provable.nestingIso changeDialect quotationIso IndexedProducts.reverseIso
  ext X : 3
  simp [expansion]

end Silmaril.SSA.InstitutionAtlas

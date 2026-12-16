module

public import Silmaril.SSA.FiniteConsequence.Principal.Defs
import Silmaril.Proofs.SSA.FiniteConsequence.Principal.Closure

/-! # Restricting the indexed Elgot Freyd structure to principal ideals -/

@[expose] public section

namespace Silmaril.SSA.FiniteConsequence.Principal

universe u
variable {D A B C : Type u}

theorem pure (v : D → A) : (Arrow.pure v).Principal :=
  ⟨Set.univ, fun X => ⟨fun _ => Set.subset_univ X, fun _ => trivial⟩⟩

theorem reidx (v : C → D) (f : Hom D A) : (Arrow.reidx v f.val).Principal :=
  Silmaril.Proofs.SSA.FiniteConsequence.Principal.reidx v f

theorem bind (f : Hom D A) (g : Hom (D × A) B) : (f.val.bind g.val).Principal :=
  Silmaril.Proofs.SSA.FiniteConsequence.Principal.bind f g

theorem case (f : Hom (D × A) C) (g : Hom (D × B) C) : (f.val.case g.val).Principal :=
  Silmaril.Proofs.SSA.FiniteConsequence.Principal.case f g

theorem iter (f : Hom (D × A) (B ⊕ A)) : f.val.iter.Principal :=
  Silmaril.Proofs.SSA.FiniteConsequence.Principal.iter f

/-- Forgetting the proof of principality commutes definitionally with
all indexed operations, including feedback. -/
def model : _root_.SSA.IndexedElgotFreyd.{u} (Type u) where
  Hom := Hom
  pure v := ⟨ideals.pure v, pure v⟩
  reidx v f := ⟨ideals.reidx v f.val, reidx v f⟩
  bind f g := ⟨ideals.bind f.val g.val, bind f g⟩
  case f g := ⟨ideals.case f.val g.val, case f g⟩
  abort := ⟨ideals.abort, pure _⟩
  iter f := ⟨ideals.iter f.val, iter f⟩
  reidx_id f := Subtype.ext (ideals.reidx_id f.val)
  reidx_comp u v f := Subtype.ext (ideals.reidx_comp u v f.val)
  reidx_pure u v := Subtype.ext (ideals.reidx_pure u v)
  pure_bind v f := Subtype.ext (ideals.pure_bind v f.val)
  bind_pure f := Subtype.ext (ideals.bind_pure f.val)
  bind_assoc f g h := Subtype.ext (ideals.bind_assoc f.val g.val h.val)
  reidx_bind u f g := Subtype.ext (ideals.reidx_bind u f.val g.val)
  inl_case f g := Subtype.ext (ideals.inl_case f.val g.val)
  inr_case f g := Subtype.ext (ideals.inr_case f.val g.val)
  case_ext l r := Subtype.ext (ideals.case_ext (congrArg Subtype.val l) (congrArg Subtype.val r))
  abort_ext f g := Subtype.ext (ideals.abort_ext f.val g.val)
  reidx_iter u f := Subtype.ext (ideals.reidx_iter u f.val)
  iter_fix f := Subtype.ext (ideals.iter_fix f.val)
  iter_bind f g := Subtype.ext (ideals.iter_bind f.val g.val)
  iter_codiag f := Subtype.ext (ideals.iter_codiag f.val)
  iter_unif u f g e := Subtype.ext (ideals.iter_unif u f.val g.val (congrArg Subtype.val e))

end Silmaril.SSA.FiniteConsequence.Principal

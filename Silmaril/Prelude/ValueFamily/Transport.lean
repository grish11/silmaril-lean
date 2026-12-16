module

public import Silmaril.Prelude.ValueFamily.Thms
public import Mathlib.Logic.Equiv.Basic

/-! # Changing the representation of tags, payloads and carriers -/

@[expose] public section
namespace Silmaril.ValueFamily

variable {Fam FamG : Type _} (F : Fam) (G : FamG) [Family F] [Family G]

/-- The correspondence need not preserve order, names or storage. -/
structure Reindex where
  tags : Tag F ≃ Tag G
  values : ∀ t, El F t ≃ El G (tags t)

def Reindex.refl : Reindex F F :=
  ⟨Equiv.refl _, fun _ => Equiv.refl _⟩

variable {F G}

def Reindex.trans {FamH : Type _} {H : FamH} [Family H]
    (e : Reindex F G) (d : Reindex G H) : Reindex F H :=
  ⟨e.tags.trans d.tags, fun t => (e.values t).trans (d.values (e.tags t))⟩

def Reindex.symm (e : Reindex F G) : Reindex G F :=
  ⟨e.tags.symm, fun t => (Equiv.cast (congrArg (El G) (e.tags.apply_symm_apply t).symm)).trans
    (e.values (e.tags.symm t)).symm⟩

def Reindex.tuples (e : Reindex F G) : Tuple F ≃ Tuple G :=
  Equiv.piCongr e.tags e.values

def Reindex.payloads (e : Reindex F G) : Payload F ≃ Payload G :=
  Equiv.sigmaCongr e.tags e.values

variable (T : Type _) (F)

def Product.equiv [Intersection T F] [p : Product T F] : T ≃ Tuple F where
  toFun := fields F
  invFun := p.assemble
  left_inv := p.assemble_project
  right_inv f := funext (p.project_assemble f)

def Coproduct.equiv [Union T F] [GetTag T F] [Variant T F] [c : Coproduct T F] : T ≃ Payload F where
  toFun := unpack F
  invFun := pack F
  left_inv := c.inject_unpack
  right_inv s := c.unpack_inject s.1 s.2

variable {T F}

/-- Choose dictionaries explicitly when several interpretations are available. -/
abbrev Intersection.ofEquiv (e : T ≃ Tuple F) : Intersection T F := ⟨fun t x => e x t⟩

abbrev Product.ofEquiv (e : T ≃ Tuple F) : @Product _ T F _ (Intersection.ofEquiv e) :=
  @Product.mk _ T F _ (Intersection.ofEquiv e) e.symm
    (fun f t => congrFun (e.apply_symm_apply f) t) e.symm_apply_apply

abbrev Union.ofEquiv (e : T ≃ Payload F) : Union T F := ⟨fun t a => e.symm ⟨t, a⟩⟩
abbrev GetTag.ofEquiv (e : T ≃ Payload F) : GetTag T F := ⟨fun x => (e x).1⟩
abbrev Variant.ofEquiv (e : T ≃ Payload F) : @Variant _ T F _ (GetTag.ofEquiv e) :=
  @Variant.mk _ T F _ (GetTag.ofEquiv e) fun x => (e x).2

theorem Coproduct.ofEquiv (e : T ≃ Payload F) :
    @Coproduct _ T F _ (Union.ofEquiv e) (GetTag.ofEquiv e) (Variant.ofEquiv e) :=
  @Coproduct.mk _ T F _ (Union.ofEquiv e) (GetTag.ofEquiv e) (Variant.ofEquiv e)
    (fun t a => e.apply_symm_apply ⟨t, a⟩) e.symm_apply_apply

end Silmaril.ValueFamily

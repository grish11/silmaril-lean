module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Defs

/-! # Binary interpretation of operands, results and higher-order region profiles -/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions

open Silmaril.MLIR.Institution Silmaril.SSA.IndexedProducts CategoryTheory

variable {S T : Vocabulary} {a : OpArity true}

abbrev Packet (V : S.Ty → Type) {n} (Γ : Fin n → S.Ty) := BProd (V ∘ Γ)

abbrev Callback (V : S.Ty → Type) (p : Prof S a) (r : a.Region) :=
  Packet V (p.param r) → Packet V (p.yield r)

abbrev BinaryOp (V : S.Ty → Type) (p : Prof S a) :=
  Packet V p.operand → BProd (Callback V p) → Packet V p.result

/-- Independently given total operation functions. Even the family of callbacks
is an unpadded binary product, with the region slots in profile order. -/
structure Packed (S : Vocabulary) where
  carrier : S.Ty → Type
  op : ∀ {a : OpArity true} {p : Prof S a}, S.Op p → BinaryOp carrier p

namespace Packed

/-- Conjugate both ends of each callback before packing the family. -/
def callbacks (V : S.Ty → Type) (p : Prof S a) :
    (∀ r, Assignment V (p.param r) → Assignment V (p.yield r)) ≃ BProd (Callback V p) :=
  (Equiv.piCongrRight fun _ => (prodEquiv _).arrowCongr (prodEquiv _)).trans (prodEquiv _)

def operations (V : S.Ty → Type) (p : Prof S a) :
    (Assignment V p.operand →
      (∀ r, Assignment V (p.param r) → Assignment V (p.yield r)) →
      Assignment V p.result) ≃ BinaryOp V p :=
  (prodEquiv _).arrowCongr ((callbacks V p).arrowCongr (prodEquiv _))

def pack (M : Model S) : Packed S :=
  ⟨M.carrier, fun o => operations M.carrier _ (M.op o)⟩

def unpack (M : Packed S) : Model S :=
  ⟨M.carrier, fun o => (operations M.carrier _).symm (M.op o)⟩

@[simp] theorem unpack_pack (M : Model S) : (pack M).unpack = M := by
  unfold unpack pack
  simp only [Equiv.symm_apply_apply]

@[simp] theorem pack_unpack (M : Packed S) : pack M.unpack = M := by
  unfold unpack pack
  simp only [Equiv.apply_symm_apply]

def reduct (f : S ⟶ T) (M : Packed T) : Packed S :=
  ⟨M.carrier ∘ f.sort, fun o => M.op (f.symbol o)⟩

theorem unpack_reduct (f : S ⟶ T) (M : Packed T) : (M.reduct f).unpack = M.unpack.reduct f := rfl

theorem pack_reduct (f : S ⟶ T) (M : Model T) : pack (M.reduct f) = (pack M).reduct f := rfl

/-- All arrows of the existing MLIR model categories are retained. -/
def iso (S : Vocabulary) : Cat.of (Discrete (Packed S)) ≅ Cat.of (Discrete (Model S)) where
  hom := ⟨Discrete.functor (fun M => Discrete.mk M.unpack)⟩
  inv := ⟨Discrete.functor (fun M => Discrete.mk (pack M))⟩
  hom_inv_id := Cat.Hom.ext (CategoryTheory.Functor.ext (fun M => congrArg Discrete.mk (pack_unpack M.as)))
  inv_hom_id := Cat.Hom.ext (CategoryTheory.Functor.ext (fun M => congrArg Discrete.mk (unpack_pack M.as)))

end Packed
end SSA.Indexed.MLIR.Regions

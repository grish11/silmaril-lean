module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Entry.Defs
public import Silmaril.SSA.IndexedLambdaSSA.Institution.Presentation
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Entry

/-!
# Indexed flat λSSA over native entry signatures

Quotient the directed comparisons by equality of the entire expanded
sentence. Both the model category and the reduct on arrows are native.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Entry

open CategoryTheory Silmaril.Isotope
open LambdaSSA.Semantics.Interaction.Typed LambdaSSA.Semantics.Interaction.Typed.Ordered
open Silmaril.Logic.Institution (Room Inst CoIns)

universe u v
variable {κ : Type (u + 1)} {n e : Nat} {β : BoundCtx (Ty κ) n} {D : Fin e → Ty κ}
  {P Q : FlatInstitution.Signature.{u,v} κ} {p : Profile}

@[simp] theorem Table.expand_quote (p : Profile) (a : EntryInstitution.Table P β D) :
    (quote p a).expand = a :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Entry.expand_quote p a

@[simp] theorem Table.expand_map (a : Table p P β D) (g : P ⟶ Q) :
    (a.map g).expand = a.expand.map g :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Entry.expand_map a g

theorem Table.blocks_expand (a : Table p P β D) :
    a.expand.blocks = if a.blocks + e = 0 then 1 else a.blocks :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Entry.blocks_expand a

@[simp] theorem Sentence.expand_quote (p : Profile) (s : EntryInstitution.Sentence P β) :
    (quote p s).expand = s := by
  simp only [quote, expand, Table.expand_quote]

@[simp] theorem Sentence.expand_map (s : Sentence p P β) (g : P ⟶ Q) :
    (s.map g).expand = s.expand.map g := by
  simp only [map, expand, EntryInstitution.Sentence.map, Table.expand_map]

def split (p : Profile) (β : BoundCtx (Ty κ) n) (P : FlatInstitution.Signature.{u,v} κ) :
    IndexedProducts.Split (Sentence p P β) (EntryInstitution.Sentence P β) :=
  ⟨Sentence.expand, Sentence.quote p, Sentence.expand_quote p⟩

abbrev Sentence.cls (s : Sentence p P β) := (split p β P).classOf s

theorem Sentence.cls_eq_iff (s t : Sentence p P β) : s.cls = t.cls ↔ s.expand = t.expand :=
  (split p β P).classOf_eq_iff s t

@[simp] theorem Sentence.quote_expand (s : Sentence p P β) : (quote p s.expand).cls = s.cls :=
  (split p β P).quote_expand_class s

variable [AtomValues κ] (Events : Type u → Type u)

def roomFunctor (p : Profile) (β : BoundCtx (Ty κ) n) :
    FlatInstitution.Signature.{u,v} κ ⥤ Room :=
  Institution.present (EntryInstitution.roomFunctor Events β) (fun P => (split p β P).equiv)

def institution (p : Profile) (β : BoundCtx (Ty κ) n) : Inst :=
  ⟨FlatInstitution.Signature.{u,v} κ, roomFunctor Events p β⟩

/-- Expansion and quotation are inverse on sentence classes. Models are unchanged. -/
def toNative (p : Profile) (β : BoundCtx (Ty κ) n) :
    roomFunctor.{u,v} Events p β ≅ EntryInstitution.roomFunctor Events β :=
  Institution.toBinary (EntryInstitution.roomFunctor Events β) (fun P => (split p β P).equiv)

/-- The fixed-signature equivalence as mutually inverse institution comorphisms. -/
def coInsIso (p : Profile) (β : BoundCtx (Ty κ) n) :
    (show CoIns from institution.{u,v} Events p β) ≅
      (show CoIns from EntryInstitution.institution Events κ β) :=
  IndexedProducts.coInsIso (toNative Events p β)

def compare (p q : Profile) (β : BoundCtx (Ty κ) n) :
    roomFunctor.{u,v} Events p β ≅ roomFunctor Events q β :=
  toNative Events p β ≪≫ (toNative Events q β).symm

theorem compare_trans (p q r : Profile) (β : BoundCtx (Ty κ) n) :
    compare.{u,v} Events p q β ≪≫ compare Events q r β = compare Events p r β := by
  ext1
  simp [compare]

/-- The abstract sentence action agrees with relabelling the actual written operands. -/
theorem map_cls (g : P ⟶ Q) (s : Sentence p P β) :
    ((roomFunctor Events p β).map g).sen s.cls = (s.map g).cls :=
  (split p β Q).equiv.injective
    ((Institution.map_expand (EntryInstitution.roomFunctor Events β)
      (fun P => (split p β P).equiv) g s.cls).trans (s.expand_map g).symm)

/-- Equality of functors includes their action on model morphisms. -/
theorem reduct (g : P ⟶ Q) :
    ((roomFunctor Events p β).map g).mod = FlatInstitution.reductFunctor Events g := rfl

theorem models (p : Profile) (β : BoundCtx (Ty κ) n) (P : FlatInstitution.Signature.{u,v} κ) :
    ((toNative Events p β).hom.app P).mod = 𝟭 (FlatInstitution.room Events P).Mod := rfl

theorem sat_cls (M : Model (κ := κ) Events P.Instr) (s : Sentence p P β) :
    ((roomFunctor Events p β).obj P).Sat (Discrete.mk M) s.cls ↔
      EntryInstitution.Satisfies Events M s.expand := Iff.rfl

local notation "V" => AtomValues.carrier (κ := κ)
local notation "A" => LambdaSSA.Region.packedInputType β.toList

/-- A comparison holds exactly when the erased packed programs are in
trace order at every typed entry record. -/
theorem sat_trace_iff (M : Model (κ := κ) Events P.Instr) (s : Sentence p P β)
    (env : LambdaSSA.Semantics.Env (Sigma V)) :
    ((roomFunctor Events p β).obj P).Sat (Discrete.mk M) s.cls ↔
      ∀ x : Ty.denote V A,
        let input := LambdaSSA.Semantics.extend env (Isotope.Semantics.encodeValue V A x)
        Silmaril.Elgot.ITree.TraceLE
          (LambdaSSA.Semantics.Interaction.region M.raw input (Program.ofCFGEntry s.left.expand.typed).code)
          (LambdaSSA.Semantics.Interaction.region M.raw input (Program.ofCFGEntry s.right.expand.typed).code) :=
  satisfies_ofCFGEntry_iff M s.left.expand.typed s.right.expand.typed env

/-- The native ordered weak-tree comparison commutes with the actual raw opcode map. -/
theorem satisfaction (g : P ⟶ Q) (M : Model (κ := κ) Events Q.Instr) (s : Sentence p P β) :
    EntryInstitution.Satisfies Events M (s.map g).expand ↔
      EntryInstitution.Satisfies Events (FlatInstitution.reduct Events g M) s.expand := by
  rw [Sentence.expand_map, EntryInstitution.satisfaction]

/-- Packing is still a comorphism. No inverse for packing is assumed. -/
def packing (p : Profile) (β : BoundCtx (Ty κ) n) :
    roomFunctor.{u,v} Events p β ⟶
      PackedInstitution.roomFunctor Events (LambdaSSA.Region.packedInputType β.toList) :=
  (toNative Events p β).hom ≫ (EntryInstitution.packingComorphism Events κ β).ρ

end Silmaril.SSA.IndexedLambdaSSA.Flat.Entry

module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Expansion
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Ordered.Flat.Entry.Institution.Thms

/-! # Written indexed tables and directed comparisons at a shared native entry context -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Entry

open CategoryTheory Silmaril.Isotope
open LambdaSSA.Semantics.Interaction.Typed.Ordered

universe u v
variable {κ : Type (u + 1)} {n e : Nat} {β : BoundCtx (Ty κ) n} {D : Fin e → Ty κ}
  {P Q : FlatInstitution.Signature.{u,v} κ} {p : Profile}

/-- Check the written entry and blocks before introducing any private target. -/
structure Table (p : Profile) (P : FlatInstitution.Signature.{u,v} κ)
    (β : BoundCtx (Ty κ) n) (D : Fin e → Ty κ) where
  blocks : Nat
  internal : Fin blocks → Ty κ
  code : FiniteCFG p P.Instr blocks e n
  typed : code.Typed β internal D

/-- Select label zero when available. With no blocks and no exits, allocate
one private block with unit payload and keep the external profile empty. -/
def Table.expand : {e : Nat} → {D : Fin e → Ty κ} → Table p P β D → EntryInstitution.Table P β D
  | 0, _, ⟨0, _, _, h⟩ => .ofTyped (h.pad .unit)
  | 0, _, ⟨_ + 1, _, _, h⟩ => .ofTyped (h.expand 0)
  | _ + 1, _, a => .ofTyped (a.typed.expand 0)

def Table.quote (p : Profile) (a : EntryInstitution.Table P β D) : Table p P β D :=
  ⟨a.blocks, a.internal, FiniteCFG.quote p a.code, FiniteCFG.typed_quote p a.typed⟩

def Table.map (a : Table p P β D) (g : P ⟶ Q) : Table p Q β D :=
  ⟨a.blocks, a.internal, a.code.mapInstr g.toSignatureMap.instr,
    a.typed.mapInstr (flatProfiles g.toSignatureMap g.types)⟩

/-- The two sides can have different blocks and block types, but share inputs and exits. -/
structure Sentence (p : Profile) (P : FlatInstitution.Signature.{u,v} κ)
    (β : BoundCtx (Ty κ) n) where
  exits : Nat
  external : Fin exits → Ty κ
  left : Table p P β external
  right : Table p P β external

def Sentence.expand (s : Sentence p P β) : EntryInstitution.Sentence P β :=
  ⟨s.exits, s.external, s.left.expand, s.right.expand⟩

def Sentence.quote (p : Profile) (s : EntryInstitution.Sentence P β) : Sentence p P β :=
  ⟨s.exits, s.external, Table.quote p s.left, Table.quote p s.right⟩

def Sentence.map (s : Sentence p P β) (g : P ⟶ Q) : Sentence p Q β :=
  ⟨s.exits, s.external, s.left.map g, s.right.map g⟩

end Silmaril.SSA.IndexedLambdaSSA.Flat.Entry

module

public import Silmaril.Prelude.TypeFamily.Bundles

/-! # Selected representations and carriers indexed by profile and code -/

@[expose] public section
namespace Silmaril.TypeFamily

universe i u

/-- A carrier, a model at the specified layout and an executable selection.
Keeping the layout as an index prevents drift from the ABI table. -/
structure Entry (layout : Layout) where
  El : Type u
  model : LayoutRep.Fixed El layout
  select : LayoutRep.Selector model

namespace Entry

variable {l : Layout} {ι : Type i} {fields : ι → Layout}

instance : CoeSort (Entry.{u} l) (Type u) := ⟨El⟩

def fixed (e : Entry l) : Fixed e.El := ⟨l, e.model⟩

def bundle (e : Entry l) : Default := ⟨e.El, fun _ => e.fixed⟩

def payloads (es : ∀ k, Entry.{u} (fields k)) : TypeFamily ι := ⟨fun k => (es k).El⟩

/-- A family selected by an external code, including a list indexed by Fin. -/
def lift (es : ∀ k, Entry.{u} (fields k)) : Dynamic (payloads es).Value :=
  (payloads es).lift fun k => (es k).fixed.dynamic

@[instance_reducible] def liftSelector (es : ∀ k, Entry.{u} (fields k)) :
    LayoutRep.Selector (lift es).model :=
  (payloads es).liftSelector (fun k => (es k).fixed.dynamic) (fun k => (es k).select)

def ofType (T : Type u) [HasLayout T] [HasLayoutRep T] [s : LayoutRep.Selector (layoutRep T)] :
    Entry (layoutOf T) := ⟨T, layoutRep T, s⟩

def inABI {A : Type i} (abi : A) (T : Type u) [HasLayoutIn abi T] [HasLayoutRepIn abi T]
    [s : LayoutRep.Selector (layoutRepIn abi T)] : Entry (layoutIn abi T) :=
  ⟨T, layoutRepIn abi T, s⟩

universe a
variable {A : Type a}

/-- Retain the chosen ABI, full table and code even when carriers or layouts coincide. -/
structure Carrier (abi : A) [ABI.Aligned abi ι]
    (es : ∀ k : ι, Entry.{u} (ABI.field abi k)) (k : ι) where
  value : (es k).El

variable {abi : A} [ABI.Aligned abi ι] (es : ∀ k : ι, Entry.{u} (ABI.field abi k))

/-- The typeclass-ready family. Use payloads for the underlying concrete sorts. -/
abbrev family : TypeFamily ι := ⟨Carrier abi es⟩

variable (k : ι)

instance : LayoutIso (Carrier abi es k) (es k).El :=
  ⟨Carrier.value, Carrier.mk, fun _ => rfl, fun _ => rfl⟩

instance : HasLayout (Carrier abi es k) := ⟨ABI.field abi k⟩
instance : HasLayoutRep (Carrier abi es k) := ⟨(es k).model.comap Carrier.value⟩
instance : LayoutRep.Selector (layoutRep (Carrier abi es k)) := (es k).select.comap Carrier.value

instance : LayoutLike (Carrier abi es k) := ⟨fun _ => ABI.field abi k⟩
instance : HasDynamicLayoutRep (Carrier abi es k) := ⟨layoutRep (Carrier abi es k)⟩
instance : LayoutRep.Selector (HasDynamicLayoutRep.model (T := Carrier abi es k)) :=
  (es k).select.comap Carrier.value

/-- An explicit profile needs its own entry and a proof that the payload
type remains unchanged. Equality of size alone is insufficient. -/
class Paired (other : A) [ABI.Aligned other ι] where
  target : Entry.{u} (ABI.field other k)
  same : (es k).El = target.El

instance : Paired es k abi := ⟨es k, rfl⟩

variable (other : A) [ABI.Aligned other ι]

instance [Paired es k other] : HasLayoutIn other (Carrier abi es k) := ⟨ABI.field other k⟩

variable [pair : Paired es k other]

def Carrier.payloadIn (x : Carrier abi es k) : pair.target.El := cast pair.same x.value

instance : HasLayoutRepIn other (Carrier abi es k) :=
  ⟨pair.target.model.comap (Carrier.payloadIn es k other)⟩
instance : LayoutRep.Selector (layoutRepIn other (Carrier abi es k)) :=
  pair.target.select.comap (Carrier.payloadIn es k other)

theorem flattenIn_eq (x : Carrier abi es k) :
    flattenIn other x = flatten pair.target.select (Carrier.payloadIn es k other x) := rfl

end Entry
end Silmaril.TypeFamily

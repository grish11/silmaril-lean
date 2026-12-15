module

public import Silmaril.Prelude.CUnion.Bridge.Thms
public import Silmaril.Prelude.LayoutTree.Named.Defs
public import Silmaril.Prelude.LayoutRep.Scalar
import Silmaril.Prelude.CUnion.Bridge.Derive

/-! A nested reading with a signed tag and a padded two-field alternative. -/

@[expose] public section
namespace Silmaril.CUnion.BridgeExamples
open LayoutRep
open ScalarABI (Target CScalar)

@[c_union, c_union_bridge]
inductive Word where
  | octet (x : UInt8)
  | half (x : UInt16)

@[c_union tagged Int8 (timed = 73, raw = -128) layout = Target.i386SysV, c_union_bridge]
inductive Sample where
  | raw (value : Word)
  | timed (channel : UInt8) (ticks : UInt64)

example : Sample.arms.get (.timed 4 99) = ((4 : UInt8), (99 : UInt64)) := rfl
example (x : Sample) : Sample.arms.put (Sample.variant x) (Sample.arms.get x) = x :=
  Sample.arms.put_get x

section Profile
variable {A : Type} (abi : A) [ABI.Aligned abi CScalar]

-- The geometry and field types alone do not choose policies.
def wordPolicies (small : Fixed UInt8 (layoutIn abi UInt8))
    (wide : Fixed UInt16 (layoutIn abi UInt16)) : Word.arms.Policies (Word.payload.layout abi) :=
  Word.byArm small wide

def samplePolicies (raw : Fixed Word (layoutIn abi Word))
    (channel : Fixed UInt8 (layoutIn abi UInt8)) (ticks : Fixed UInt64 (layoutIn abi UInt64)) :
    Sample.arms.Policies (Sample.payload.layout abi) :=
  Sample.byArm (on_timed := (Frame.pair channel ticks).model) (on_raw := raw)
end Profile

variable (t : Target)

def words := wordPolicies t (layoutRepIn t UInt8) (layoutRepIn t UInt16)

def wordFrame : Frame Word (layoutIn t Word) :=
  Frame.ofUnion (Word.payload.layout t) rfl Word.variant (Word.arms.active (words t))

def samples := samplePolicies t (wordFrame t).model (layoutRepIn t UInt8) (layoutRepIn t UInt64)
def code := Sample.tags.value ∘ Sample.variant

def frame : Frame Sample (layoutIn t Sample) :=
  Frame.ofTagged (Sample.payload.layout t) rfl Sample.variant (Sample.arms.active (samples t))
    (Sample.record.layout t) rfl rfl ((layoutRepIn t Int8).comap code)

instance : HasLayoutRepIn t Sample := ⟨(frame t).model⟩
instance : HasLayoutRep Sample := ⟨layoutRepIn Target.i386SysV Sample⟩

-- Encoding is optional. The selectors use exactly the policies above.
@[instance_reducible] def wordSelector : Selector (wordFrame t).model :=
  (wordFrame t).selector ⟨fun _ => .empty, fun _ => rfl⟩
    (Word.arms.selector (words t) (Word.byArm
      (inferInstance : Selector (layoutRepIn t UInt8)) (inferInstance : Selector (layoutRepIn t UInt16))))

instance : Selector (layoutRepIn t Sample) :=
  let pair := Frame.pair (layoutRepIn t UInt8) (layoutRepIn t UInt64)
  let timed := pair.selector ((inferInstance : Selector (layoutRepIn t UInt8)).comap Prod.fst)
    ((inferInstance : Selector (layoutRepIn t UInt64)).comap Prod.snd)
  (frame t).selector ((inferInstance : Selector (layoutRepIn t Int8)).comap code)
    (Sample.arms.selector (samples t) (Sample.byArm (wordSelector t) timed))

def readCode (b : ByteArray) : Option Int8 := b.data[0]?.map UInt8.toInt8

theorem readValue (i : Fin 2) : readCode (Blob.bytes (Sample.tagValue i)) = some (Sample.tagValue i) :=
  Sample.byArm (P := fun j => readCode (Blob.bytes (Sample.tagValue j)) = some (Sample.tagValue j))
    (by decide +kernel) (by decide +kernel) i

def codes : Discriminator ((layoutRepIn t Int8).comap Sample.tags.value) Sample.tags.value where
  read := readCode
  recovers {i b} h := by
    change b = Blob.bytes (Sample.tagValue i) at h
    exact h ▸ readValue i

def reader : FixedTag (layoutRepIn t Sample) Sample.variant :=
  (frame t).fixedTag (Sample.tags.reader Sample.variant (codes t))

theorem separates : Disjoint (layoutRepIn t Sample) Sample.variant := (reader t).discriminator.disjoint

abbrev SampleView := View (layoutRepIn t Sample)
def kind : SampleView t → Fin 2 := View.project _ Sample.variant (separates t)

example (x : Sample) : kind t (view (layoutRepIn t Sample) x) = Sample.variant x := rfl

end Silmaril.CUnion.BridgeExamples

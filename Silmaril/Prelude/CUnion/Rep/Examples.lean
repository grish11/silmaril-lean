module

public import Silmaril.Prelude.CUnion.Rep.Build
public import Silmaril.Prelude.LayoutRep.Scalar

/-! The same active payloads, with and without a leading discriminator. -/

@[expose] public section
namespace Silmaril.CUnion.RepExamples

open LayoutRep

inductive Reading where
  | small (x : UInt8)
  | wide (x : UInt16)

def variant : Reading → Fin 2
  | .small _ => 0
  | .wide _ => 1

def code : Reading → UInt8
  | .small _ => 2
  | .wide _ => 7

def arms := CLayout.aggregate .union false [layoutOf UInt8, layoutOf UInt16].get
def outer := CLayout.aggregate .struct false [layoutOf UInt8, arms.field].get

def bytes : Reading → ByteArray
  | .small v => Blob.bytes v
  | .wide v => Blob.bytes v

def data : Model Reading (fun x => arms.member (variant x)) :=
  .ofBytes _ bytes (fun x => by cases x <;> rfl)

def bare := Frame.ofUnion arms rfl variant data

def tagged := Frame.ofTagged arms rfl variant data outer rfl rfl rfl
  ((layoutRep UInt8).comap code)

def readTag (b : ByteArray) : Option (Fin 2) :=
  if b.data[0]? == some 2 then some 0 else if b.data[0]? == some 7 then some 1 else none

def reader : FixedTag tagged.model variant :=
  tagged.fixedTag ⟨readTag, fun {x b} h => by
    change b = Blob.bytes (code x) at h
    subst b
    cases x <;> rfl⟩

theorem tagged_separates : Disjoint tagged.model variant := reader.discriminator.disjoint

example : reader.discriminator.read ⟨#[3,0,0,0]⟩ = none := by decide +kernel

instance : HasLayout Reading := ⟨outer.field⟩
instance : HasLayoutRep Reading := ⟨tagged.model⟩
instance : Selector (layoutRep Reading) :=
  tagged.selector ⟨fun x => Blob.bytes (code x), fun _ => rfl⟩ ⟨bytes, fun _ => rfl⟩

example : Selector.encode (M := layoutRep Reading) (.small 42) = ⟨#[2,0,42,0]⟩ := rfl
example : (layoutRep Reading).valid (.small 42) ⟨#[2,255,42,9]⟩ := ⟨rfl, rfl, rfl⟩
example : (layoutRep Reading).meaningful (.small 42) 3 = false := by decide +kernel
example : (layoutRep Reading).meaningful (.wide 42) 3 = true := by decide +kernel

theorem overlap_left : Pun bare.model bare.model (.wide 0) (.small 0) :=
  ⟨⟨#[0,0]⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

theorem overlap_right : Pun bare.model bare.model (.small 0) (.wide 256) :=
  ⟨⟨#[0,1]⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

theorem no_overlap : ¬ Pun bare.model bare.model (.wide 0) (.wide 256) := by
  intro h
  obtain ⟨_, hx, hy⟩ := bare.pun_payload (x := .wide 0) (y := .wide 256) rfl h
  exact (by decide +kernel : bytes (.wide 0) ≠ bytes (.wide 256)) (hx.symm.trans hy)

theorem overlap_not_equality : view bare.model (.wide 0) ≠ view bare.model (.small 0) := by
  intro h
  have eq := congrFun ((view_eq_iff _ _ _).mp h).2 1
  exact Bool.noConfusion (show true = false from eq)

/-- Two carriers differing only by an erased annotation share a view. -/
def annotated : Fixed (Reading × Bool) arms.field := bare.model.comap Prod.fst

theorem same_reading (x : Reading) : view annotated (x, true) = view annotated (x, false) :=
  (view_eq_iff _ _ _).mpr ⟨rfl, rfl⟩

/-- Without precision even equal validity sets can have different masks. -/
def conservative : Fixed Bool (.packed 1) where
  valid _ b := b.size = 1
  mask x _ := x
  nonempty _ := ⟨⟨#[0]⟩, rfl⟩
  size_eq h := h
  padding_irrel h sz _ := sz.trans h

example : conservative.valid true = conservative.valid false := rfl

example : view conservative true ≠ view conservative false := by
  intro h
  have eq := congrFun ((view_eq_iff _ _ _).mp h).2 0
  exact Bool.noConfusion (show true = false from eq)

end Silmaril.CUnion.RepExamples

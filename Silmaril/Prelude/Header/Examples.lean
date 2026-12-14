module

import Silmaril.Prelude.Header.Category.Thms
import Silmaril.Prelude.Blob.Thms

/-! Consumers with a one-byte validation rule and an independent file prefix. -/

namespace Silmaril.Header.Examples

open CategoryTheory CategoryTheory.Limits

local instance : Faithful ByteArray where
  injective e := (Blob.valEq_iff_bytes_eq _ _).1 (valEq_iff_canon_eq.2 e)

structure Checked where
  data : ByteArray
  valid : data.size = 1

local instance : Image ByteArray Checked := Image.ofFn Checked.data
local instance : Canon ByteArray Checked := Canon.ofFn Checked.data
local instance : Blob.Image Checked := Blob.imageOfBytes Checked.data
local instance : Blob.Bytes Checked := Blob.Bytes.ofFn Checked.data
local instance : Specific ByteArray Checked := Specific.ofBlobEq fun _ => rfl

example (h : Checked) : field ByteArray ByteArray.size h = 1 := h.valid
example (h : Checked) : ∃ r : ByteArray, IsImage h r := (Specific.image h).isCanon.exists_image
example (h : Checked) (r : ByteArray) (hr : IsImage h r) : r = h.data :=
  (Specific.image h).only hr
example (h : Checked) : Blob.bytes h = project ByteArray h := rfl

def checkedObj := SpecificObj.of ByteArray Checked (fun r => r.size = 1) Checked.valid

def checkedEquiv : Checked ≃ {r : ByteArray // r.size = 1} where
  toFun h := ⟨h.data, h.valid⟩
  invFun r := ⟨r.val, r.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

example : IsTerminal checkedObj :=
  SpecificObj.terminalOfEquiv ByteArray _ checkedObj checkedEquiv fun _ => rfl

def sample : Checked := ⟨⟨#[7]⟩, by decide⟩
def file : ByteArray := ⟨#[7, 8]⟩

theorem prefix_only :
    Blob.ReadBoth (Blob.segment ⟨0, 1⟩) file sample ∧ ¬ Blob.ValEq file sample :=
  ⟨(Blob.readBoth_segment_iff _ _ _).2 (by decide),
   fun h => (by decide : file ≠ sample.data) ((Blob.valEq_iff_bytes_eq _ _).1 h)⟩

-- One relation on a single carrier can have points of all three cardinalities.
structure Candidates where
  allowed : ByteArray → Prop

local instance : Image ByteArray Candidates := ⟨Candidates.allowed⟩
local instance : Blob.Image Candidates := ⟨fun c b => ∃ r, c.allowed r ∧ Blob.IsImage r b⟩
local instance : Images ByteArray Candidates := ⟨fun _ _ => Iff.rfl⟩

def missing : Candidates := ⟨fun _ => False⟩
def one : Candidates := ⟨fun r => r = sample.data⟩
def many : Candidates := ⟨fun _ => True⟩

example : Blob.NoImage missing := (Images.noImage_iff (R := ByteArray) missing).1 ⟨fun _ h => h⟩
example : Blob.IsAtom missing :=
  (Images.isAtom_iff (R := ByteArray) missing).1 ⟨fun h _ => False.elim h⟩

example : Blob.CanonImage one (Blob.toBlob sample.data) :=
  (Images.canonImage_iff one sample.data).1 ⟨rfl, id⟩

theorem many_not_atomic : ¬ Blob.IsAtom many := fun h =>
  (by decide : file ≠ sample.data) (((Images.isAtom_iff (R := ByteArray) many).2 h).unique
    (v := file) (w := sample.data) trivial trivial)

example : ¬ Nonempty (IsInitial (SpecificObj.asImages .reflect (SpecificObj.raw ByteArray))) :=
  ImagesObj.not_initial_of_point ByteArray _ _ file

-- Width, validity and a narrower ABI predicate can be imposed in stages.
section

universe u
variable (R : Type u) [Blob.Image R] [Blob.Canon R] [Faithful R]
variable (width valid abi : R → Prop) (narrow : ∀ r, abi r → width r)

example : Cat.of (SpecificObj R (fun r => abi r ∧ valid r)) ≅
    Cat.of (SpecificObj.satisfies R (fun r => width r ∧ valid r) abi).FullSubcategory :=
  SpecificObj.restrictionIso R _ _ _ fun r =>
    ⟨fun h => ⟨⟨narrow r h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

example (m : Mode) :
    let e := ImagesObj.intersectionEquivalence R m width valid
    e.functor ⋙ e.inverse = 𝟭 _ ∧ e.inverse ⋙ e.functor = 𝟭 _ := ⟨rfl, rfl⟩

example (m : Mode) :
    SpecificObj.inclusion narrow ⋙ SpecificObj.toImages m ⋙ ImagesObj.forget =
      SpecificObj.forget (P := abi) := rfl

end
end Silmaril.Header.Examples

module

public import Silmaril.Crypto.SHA256
public import Silmaril.Formats.Dasl.FunctionBag.Thms

/-! # SHA-256 CID instantiation for DASL function bags

Kept separate from `Silmaril.Formats.Dasl.FunctionBag` so the core schema,
codecs, and resolver soundness theorems remain free of cryptographic
dependencies. Checking `sha256Integrity` verifies exact FIPS 180-4 SHA-256
equality between a CID and stored bytes; it does not claim collision resistance
or execution equivalence.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl.FunctionBag.Sha256

open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.FunctionBag

/-- Canonical SHA-256 DASL object CID (`0x01 0x71 0x12 0x20 || sha256(bytes)`). -/
def objectCid (payload : ByteArray) : Wire.Cid :=
  mkObjectCid (Silmaril.Crypto.SHA256.digest payload.data.toList)
    (Silmaril.Crypto.SHA256.digest_length _)

/-- Canonical SHA-256 DASL raw-blob CID (`0x01 0x55 0x12 0x20 || sha256(bytes)`). -/
def rawCid (payload : ByteArray) : Wire.Cid :=
  mkRawCid (Silmaril.Crypto.SHA256.digest payload.data.toList)
    (Silmaril.Crypto.SHA256.digest_length _)

/-- Exact SHA-256 CID-to-bytes integrity policy for `resolveMember` / `resolveBag`. -/
def integrityPolicy : IntegrityPolicy :=
  .verifyWith fun cid bytes => cid == objectCid bytes

theorem integrityPolicy_satisfied_iff (cid : Wire.Cid) (bytes : ByteArray) :
    integrityPolicy.Satisfied cid bytes ↔ cid = objectCid bytes := by
  simp [integrityPolicy, IntegrityPolicy.Satisfied, Subtype.ext_iff]

/-- Publish a `FunctionObj` to canonical DRISL bytes together with its SHA-256 object CID. -/
def publishFunction? (fn : FunctionObj) : Option (Wire.Cid × ByteArray) :=
  fn.wireEncode?.map fun bytes => (objectCid bytes, bytes)

/-- Specialization of `resolveBag_sound` to `integrityPolicy`: every resolved
member's stored bytes hash to `entry.target` under FIPS 180-4 SHA-256. -/
theorem resolveBag_sound {irPolicy : Option BasicIr.DecodePolicy}
    {store : ByteStore} {manifest : BagManifest} {resolved : ResolvedBag manifest}
    (h : resolveBag integrityPolicy irPolicy store manifest = .ok resolved) :
    manifest.WF ∧ manifest.toShape.Valid ∧
    (∀ entry ∈ manifest.members,
      ∃ fn, resolved.lookup entry.id = some fn ∧
        Wire.IsObjectCid entry.target ∧
        ∃ bytes, store entry.target = some bytes ∧
          entry.target = objectCid bytes ∧
          FunctionObj.wireDecode? bytes = some fn ∧
          fn.WF ∧ fn.id = entry.id ∧ fn.funcType = entry.declaredType) := by
  obtain ⟨hwf, hshape, hmembers, _, _⟩ := FunctionBag.resolveBag_sound h
  refine ⟨hwf, hshape, ?_⟩
  intro entry hentry
  obtain ⟨fn, hlook, _, hobj, bytes, hst, hint, hwire, hfnwf, hid, hty, _⟩ := hmembers entry hentry
  exact ⟨fn, hlook, hobj, bytes, hst, (integrityPolicy_satisfied_iff _ _).mp hint, hwire, hfnwf, hid, hty⟩

end Silmaril.Formats.Dasl.FunctionBag.Sha256

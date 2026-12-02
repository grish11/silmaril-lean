module

public import Silmaril.Formats.Dasl.FunctionBag.Defs
import Silmaril.Proofs.Formats.Dasl.FunctionBag.Basic

public section

namespace Silmaril.Formats.Dasl.FunctionBag

open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.BasicIr

theorem mkObjectCid_isObject {digest : List UInt8} (hlen : digest.length = 32) :
    Wire.IsObjectCid (mkObjectCid digest hlen) :=
  Proofs.Formats.Dasl.FunctionBag.mkObjectCid_isObject hlen

theorem mkRawCid_isRaw {digest : List UInt8} (hlen : digest.length = 32) :
    Wire.IsRawCid (mkRawCid digest hlen) :=
  Proofs.Formats.Dasl.FunctionBag.mkRawCid_isRaw hlen

theorem mkObjectCid_validLink {digest : List UInt8} (hlen : digest.length = 32) :
    Wire.ValidLink (.obj (mkObjectCid digest hlen)) :=
  Proofs.Formats.Dasl.FunctionBag.mkObjectCid_validLink hlen

theorem mkRawCid_validLink {digest : List UInt8} (hlen : digest.length = 32) :
    Wire.ValidLink (.blob (mkRawCid digest hlen)) :=
  Proofs.Formats.Dasl.FunctionBag.mkRawCid_validLink hlen

theorem wire_canonical_pair (tree : Shallow Wire.Cid)
    (valid : ∀ link ∈ Silmaril.Formats.Cbor.Drisl.links (Wire.toOrdered tree), Wire.ValidLink link)
    (bounded : (Wire.canonicalModel tree).Encodable)
    (ordered : Silmaril.Formats.Cbor.Drisl.canonicalMaps (Wire.canonicalModel tree) = true) :
    Wire.renderBounded? tree = some (Wire.canonicalModel tree).encode.toByteArray ∧
      Wire.parse? (Wire.canonicalModel tree).encode.toByteArray = some tree :=
  Proofs.Formats.Dasl.FunctionBag.wire_canonical_pair tree valid bounded ordered

theorem functionObj_check_iff (fn : FunctionObj) : fn.check = true ↔ fn.WF :=
  Proofs.Formats.Dasl.FunctionBag.functionObj_check_iff fn

theorem functionObj_dasl_roundtrip (fn : FunctionObj) :
    FunctionObj.fromDasl? fn.toDasl = some fn :=
  Proofs.Formats.Dasl.FunctionBag.functionObj_dasl_roundtrip fn

theorem functionObj_wire_roundtrip {fn : FunctionObj} {bytes : ByteArray}
    (encoded : fn.wireEncode? = some bytes) :
    FunctionObj.wireDecode? bytes = some fn :=
  Proofs.Formats.Dasl.FunctionBag.functionObj_wire_roundtrip encoded

theorem functionObj_checkedWire_roundtrip {fn : CheckedFunctionObj} {bytes : ByteArray}
    (encoded : fn.val.wireEncode? = some bytes) :
    FunctionObj.checkedWireDecode? bytes = some fn :=
  Proofs.Formats.Dasl.FunctionBag.functionObj_checkedWire_roundtrip encoded

theorem bagManifest_check_iff (m : BagManifest) : m.check = true ↔ m.WF :=
  Proofs.Formats.Dasl.FunctionBag.bagManifest_check_iff m

theorem bagManifest_dasl_roundtrip (m : BagManifest) :
    BagManifest.fromDasl? m.toDasl = some m :=
  Proofs.Formats.Dasl.FunctionBag.bagManifest_dasl_roundtrip m

theorem bagManifest_wire_roundtrip {m : BagManifest} {bytes : ByteArray}
    (encoded : m.wireEncode? = some bytes) :
    BagManifest.wireDecode? bytes = some m :=
  Proofs.Formats.Dasl.FunctionBag.bagManifest_wire_roundtrip encoded

theorem bagManifest_checkedWire_roundtrip {m : CheckedBagManifest} {bytes : ByteArray}
    (encoded : m.val.wireEncode? = some bytes) :
    BagManifest.checkedWireDecode? bytes = some m :=
  Proofs.Formats.Dasl.FunctionBag.bagManifest_checkedWire_roundtrip encoded

theorem bagManifest_wf_toShape_valid {m : BagManifest} (h : m.WF) :
    m.toShape.Valid :=
  Proofs.Formats.Dasl.FunctionBag.bagManifest_wf_toShape_valid h

theorem resolveMember_sound {integrity : IntegrityPolicy} {irPolicy : Option DecodePolicy}
    {store : ByteStore} {entry : MemberEntry} {fn : FunctionObj}
    (h : resolveMember integrity irPolicy store entry = .ok fn) :
    Wire.IsObjectCid entry.target ∧
    ∃ bytes, store entry.target = some bytes ∧
      integrity.Satisfied entry.target bytes ∧
      FunctionObj.wireDecode? bytes = some fn ∧
      fn.WF ∧ fn.id = entry.id ∧ fn.funcType = entry.declaredType ∧
      (∀ policy env, irPolicy = some policy → fn.impl.envelope? = some env →
        ∃ dec, decodeIr policy env = .ok dec) :=
  Proofs.Formats.Dasl.FunctionBag.resolveMember_sound h

theorem resolveBag_sound {integrity : IntegrityPolicy} {irPolicy : Option DecodePolicy}
    {store : ByteStore} {manifest : BagManifest} {resolved : ResolvedBag manifest}
    (h : resolveBag integrity irPolicy store manifest = .ok resolved) :
    manifest.WF ∧ manifest.toShape.Valid ∧
    (∀ entry ∈ manifest.members,
      ∃ fn, resolved.lookup entry.id = some fn ∧
        (∀ hmem : entry.id.toFunctionId ∈ manifest.toShape.members,
          resolved.toFunctionBag.body ⟨entry.id.toFunctionId, hmem⟩ = fn) ∧
        Wire.IsObjectCid entry.target ∧
        ∃ bytes, store entry.target = some bytes ∧
          integrity.Satisfied entry.target bytes ∧
          FunctionObj.wireDecode? bytes = some fn ∧
          fn.WF ∧ fn.id = entry.id ∧ fn.funcType = entry.declaredType ∧
          (∀ policy env, irPolicy = some policy → fn.impl.envelope? = some env →
            ∃ dec, decodeIr policy env = .ok dec)) ∧
    (∀ exp ∈ manifest.exports,
      ∃ fn, resolved.lookup exp.target = some fn ∧ fn.funcType = exp.exportedType) ∧
    (∀ w ∈ manifest.wires,
      (∃ fnCaller, resolved.lookup w.caller = some fnCaller) ∧
      (∃ fnTarget, resolved.lookup w.target = some fnTarget)) :=
  Proofs.Formats.Dasl.FunctionBag.resolveBag_sound h

theorem resolveBag_eq_ok_of_members {integrity : IntegrityPolicy} {irPolicy : Option DecodePolicy}
    {store : ByteStore} {manifest : BagManifest} {pairs : List (MemberEntry × FunctionObj)}
    (hwf : manifest.WF) (hres : resolveMembers integrity irPolicy store manifest.members = .ok pairs) :
    resolveBag integrity irPolicy store manifest = .ok ⟨hwf, pairs, resolveMembers_map_fst hres⟩ :=
  Proofs.Formats.Dasl.FunctionBag.resolveBag_eq_ok_of_members hwf hres

theorem resolveBag_eq_error_of_members {integrity : IntegrityPolicy} {irPolicy : Option DecodePolicy}
    {store : ByteStore} {manifest : BagManifest} {err : ResolveError}
    (hwf : manifest.WF) (hres : resolveMembers integrity irPolicy store manifest.members = .error err) :
    resolveBag integrity irPolicy store manifest = .error err :=
  Proofs.Formats.Dasl.FunctionBag.resolveBag_eq_error_of_members hwf hres

theorem mem_directLinks_iff_mem_drisl_links {Name : Type} {link : Link Name} (tree : Shallow Name) :
    link ∈ tree.directLinks ↔ link ∈ Silmaril.Formats.Cbor.Drisl.links (Wire.toOrdered tree) :=
  Proofs.Formats.Dasl.FunctionBag.mem_directLinks_iff_mem_drisl_links tree

theorem depthOne_store_depends_acyclic {store : Store Wire.Cid} {manifestCid : Wire.Cid}
    (hleaves : ∀ ⦃c tree⦄, c ≠ manifestCid → store.objects c tree →
      ∀ child, Link.obj child ∉ tree.directLinks)
    (hnoSelf : ∀ ⦃tree⦄, store.objects manifestCid tree →
      Link.obj manifestCid ∉ tree.directLinks) :
    ∀ c, ¬ _root_.Relation.TransGen (fun parent child => Depends store child parent) c c :=
  Proofs.Formats.Dasl.FunctionBag.depthOne_store_depends_acyclic hleaves hnoSelf

end Silmaril.Formats.Dasl.FunctionBag

module

public import Silmaril.Elf.Corpus.SqliteDaslBag.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteDaslBag.Basic

public section

namespace Silmaril.Elf.Corpus.SqliteDaslBag

open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.BasicIr
open Silmaril.Formats.Dasl.FunctionBag
open Silmaril.Formats.Dasl.FunctionBag.Sha256
open Silmaril.Elf.Corpus
open Silmaril.X86

theorem threadsafeObj_wf : threadsafeObj.WF :=
  Proofs.Elf.Corpus.SqliteDaslBag.threadsafeObj_wf

theorem get4Obj_wf : get4Obj.WF :=
  Proofs.Elf.Corpus.SqliteDaslBag.get4Obj_wf

theorem ogLeafPairBag_wf : ogLeafPairBag.WF :=
  Proofs.Elf.Corpus.SqliteDaslBag.ogLeafPairBag_wf

theorem ogLeafPairBag_wire_roundtrip :
    BagManifest.wireDecode? ogLeafPairBagWire = some ogLeafPairBag :=
  Proofs.Elf.Corpus.SqliteDaslBag.ogLeafPairBag_wire_roundtrip

theorem ogLeafPairBag_resolves_strict :
    ∃ rb, resolveBag integrityPolicy (some .strict) ogLeafPairStore ogLeafPairBag = .ok rb ∧
      rb.lookup get4Id = some get4Obj ∧ rb.lookup threadsafeId = some threadsafeObj :=
  Proofs.Elf.Corpus.SqliteDaslBag.ogLeafPairBag_resolves_strict

theorem julianDayCallBag_wf : julianDayCallBag.WF :=
  Proofs.Elf.Corpus.SqliteDaslBag.julianDayCallBag_wf

theorem julianDayCallBag_wire_roundtrip :
    BagManifest.wireDecode? julianDayCallBagWire = some julianDayCallBag :=
  Proofs.Elf.Corpus.SqliteDaslBag.julianDayCallBag_wire_roundtrip

theorem julianDayCallBag_resolves_allowOpaque :
    ∃ rb, resolveBag integrityPolicy (some .allowOpaque) julianDayStore julianDayCallBag = .ok rb ∧
      rb.lookup validJulianDayId = some validJulianDayObj ∧
      rb.lookup computeYMDId = some computeYMDObj :=
  Proofs.Elf.Corpus.SqliteDaslBag.julianDayCallBag_resolves_allowOpaque

theorem julianDayCallBag_rejected_strict :
    resolveBag integrityPolicy (some .strict) julianDayStore julianDayCallBag =
      .error (.irValidationFailed computeYMDId .opaqueRejected) :=
  Proofs.Elf.Corpus.SqliteDaslBag.julianDayCallBag_rejected_strict

theorem threadsafe_bytes_match_translationRecord :
    threadsafeObj.impl.bytes? = some ⟨SqliteTranslationRecord.threadsafeDecl.sourceBytes.toArray⟩ :=
  Proofs.Elf.Corpus.SqliteDaslBag.threadsafe_bytes_match_translationRecord

theorem get4_bytes_match_translationRecord :
    get4Obj.impl.bytes? = some ⟨SqliteTranslationRecord.getDecl.sourceBytes.toArray⟩ :=
  Proofs.Elf.Corpus.SqliteDaslBag.get4_bytes_match_translationRecord

theorem threadsafe_ir_projects_to_pureLeaf :
    scalarExprToPureLeaf? threadsafeExpr = some (.literal 1#32) ∧
      ∀ xs, (PureLeaf.Canonical.Expr.literal 1#32).eval xs = 1#32 :=
  Proofs.Elf.Corpus.SqliteDaslBag.threadsafe_ir_projects_to_pureLeaf

theorem get4_ir_projects_to_bufferLeaf :
    scalarExprToBufferIR? get4Expr = some (BufferLeaf.IR.recipe .get4) ∧
      BufferLeaf.IR.Implements (BufferLeaf.IR.recipe .get4) .get4 :=
  Proofs.Elf.Corpus.SqliteDaslBag.get4_ir_projects_to_bufferLeaf

theorem validJulianDayCfg_eval_eq_result (x : BitVec 64) :
    validJulianDayCfg.evalPure 4 [.v64 x] =
      some (some (.v32 ((SqliteJulianDay.result x).setWidth 32))) :=
  Proofs.Elf.Corpus.SqliteDaslBag.validJulianDayCfg_eval_eq_result x

theorem julianDayBag_shape_matches_flattened (slot : Nat)
    (tailEffects : List Silmaril.X86.MemEvent.Event) :
    let flat := (SqliteJulianDay.Bag.Call.link slot tailEffects).flatten
    julianDayCallBag.toShape.members.Perm flat.members ∧
    julianDayCallBag.toShape.wires = flat.wires ∧
    julianDayCallBag.toShape.imports.map (·.cut.name) = flat.imports.map (·.cut.name) ∧
    julianDayCallBag.toShape.exports.map (·.cut.name) = flat.exports.map (·.cut.name) :=
  Proofs.Elf.Corpus.SqliteDaslBag.julianDayBag_shape_matches_flattened slot tailEffects

end Silmaril.Elf.Corpus.SqliteDaslBag

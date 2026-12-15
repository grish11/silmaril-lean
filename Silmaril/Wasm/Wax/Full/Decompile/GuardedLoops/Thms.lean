module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.CoreThms
public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Binary
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Certify
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.BinaryComplete
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Frame
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Labels
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Thms

/-! Standalone entry point for canonical guarded loops, with stripped and default binary readback. -/

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Wire

/-- The code-section bound also bounds all local and branch indices. -/
theorem code_fits {p} (h : CodeFits p) : GuardedLoops.Fits p :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire.indices h

/-- The production label scan stays opaque. The output has no loop shadowing the exit. -/
theorem production_labels {p m} (h : Admitted p m) :
    ∃ o xs, Pipeline.toOutput {} m = .ok o ∧ xs.length = children p + 1 ∧
      "e" ∉ xs ∧ o.metadata.names.labels = [(0, (0, "e") :: numbered 1 xs)] :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire.productionLabels h

/-- Payload-only emission never runs the label collector. -/
theorem bare_written {p} (hc : CodeFits p) : Written p (plainOutput p) (bare p) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire.stripped hc

theorem bare_recovered {c p} (h : inverse? c = some p) (hc : CodeFits p) :
    Bridge.toTarget c = .ok (target p) ∧ Binary.moduleBytes (target p) = .ok (bare p) := by
  obtain ⟨_, rfl⟩ := (inverse_iff ..).mp h
  have w := bare_written hc
  exact ⟨(Bridge.toCoreModule_eq_ok ..).mp w.project, w.write⟩

theorem named_written {p o} (h : Produced p o) (hc : CodeFits p) (hn : NamesFit o) :
    Written p o (named p o) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire.defaultWrite h hc hn

theorem compile_parsed {text p m} (h : Parsed text p m) (hc : CodeFits p) : ∃ o, Result text p m o :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire.complete h hc

theorem canonical (p : Plan) (hc : CodeFits p) : ∃ m o, Result (spelling p) p m o := by
  obtain ⟨m, h⟩ := parsed p
  exact ⟨m, compile_parsed h hc⟩

theorem compile_recovered {c p} (h : inverse? c = some p) (hc : CodeFits p) (lim : count p ≤ 50000) :
    ∃ m o, Result (spelling p) p m o ∧ Wasm.Binary.Core.decode? (bare p) = some c ∧
      (NamesFit o → (Pipeline.compile {} (spelling p).toUTF8).toOption.bind Wasm.Binary.Core.decode? = some c) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire.recovered h hc lim

theorem readback_iff {p o b} (h : Written p o b) :
    (Readback p o b ↔ count p ≤ 50000) ∧ (Wasm.Binary.Core.decode? b = none ↔ 50000 < count p) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire.exactLimit h

theorem inverse_bytes_iff (b : ByteArray) (p : Plan) :
    (Wasm.Binary.Core.decode? b).bind inverse? = some p ↔
      GuardedLoops.Fits p ∧ count p ≤ 50000 ∧ Wasm.Binary.Core.Encodes b.data.toList (moduleCore p) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire.bytesInverse b p

/-- Successful recovery from input bytes already supplies the readers' local bound. -/
theorem recompile_bytes {b p} (h : (Wasm.Binary.Core.decode? b).bind inverse? = some p) (hc : CodeFits p) :
    ∃ m o, Result (spelling p) p m o ∧ Wasm.Binary.Core.decode? b = some (moduleCore p) ∧
      Readback p (plainOutput p) (bare p) ∧ (NamesFit o → Readback p o (named p o)) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire.rebuild h hc

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Wire

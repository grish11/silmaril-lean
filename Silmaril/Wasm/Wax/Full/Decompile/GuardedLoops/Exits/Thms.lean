module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.CoreThms
public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Bytes
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Bounds
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Binary

/-!
`canonical` produces the stripped binary under the code-section length bound.
`Rebuilt.named` adds the default compiler and name section under `Wire.NamesFit`.
Both readers are certified up to 50,000 declared locals. `recompile_bytes`
preserves the decoded Core. Input metadata and source spelling can differ.

Build this root and the regression guards with
`lake --wfail build +Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Tests`.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Wasm.Binary.Core (decode? Encodes)

theorem code_limits {p} (g : Scoped 1 p) (h : CanWrite p) : Limits p :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.limits g h

theorem compile_parsed {text p m} (src : Accepted text p m) (h : CanWrite p) :
    ∃ o, Rebuilt text p m o :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.rebuild src h

theorem canonical {p} (g : Scoped 1 p) (h : CanWrite p) : ∃ m o, Rebuilt (render p) p m o := by
  obtain ⟨m, src⟩ := parsed g
  exact ⟨m, compile_parsed src h⟩

theorem recover_bytes_iff (b : ByteArray) (p : Tree) :
    (decode? b).bind recover = some p ↔ Scoped 1 p ∧ Limits p ∧
      count p.layout ≤ 50000 ∧ Encodes b.data.toList (core p) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.decodeIff b p

/-- Successful recognition supplies the reader limit. The two emissions preserve input Core. -/
theorem recompile_bytes {b p} (h : (decode? b).bind recover = some p) (hc : CanWrite p) :
    ∃ m o, Rebuilt (render p) p m o ∧ decode? b = some (core p) ∧ decode? (stripped p) = decode? b ∧
      (Wire.NamesFit o → (Pipeline.compile {} (render p).toUTF8).toOption.bind decode? = decode? b) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.fromBytes h hc

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

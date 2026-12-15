module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.CoreThms
public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Bytes
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Bounds
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Binary

/-!
`canonical_root` produces the stripped binary under the code-section length bound.
`Rebuilt.named` adds the default compiler and name section under `Wire.NamesFit`.
Both readers are certified up to 50,000 declared locals. `recompile_root_bytes`
preserves the decoded Core. Input metadata and source spelling can differ.

Build this root and the regression guards with
`lake --wfail build +Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Tests`.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Wasm.Binary.Core (decode? Encodes)

theorem root_code_limits (w : Root) {p} (g : Scoped w.arity p) (h : CanWrite p w) : Limits p :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.limits g h

theorem code_limits {p} (g : Scoped 1 p) (h : CanWrite p) : Limits p :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.limits (w := .wrapped) g h

theorem compile_parsed {text p m w} (src : Accepted text p m w) (h : CanWrite p w) :
    ∃ o, Rebuilt text p m o w :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.rebuild src h

theorem canonical_root (w : Root) {p} (g : Scoped w.arity p) (h : CanWrite p w) :
    ∃ m o, Rebuilt (render p w) p m o w := by
  obtain ⟨m, src⟩ := parsed_root w g
  exact ⟨m, compile_parsed src h⟩

/-- Binary guarantees for the production-printed source. Metadata belongs to the
reparsed canonical module and may differ from that of the original AST. -/
theorem render_rebuilt {p m w} (a : Member p m w) (hc : CanWrite p w) :
    ∃ text m' o, Render.render m = .ok text ∧ Certified p m w ∧ Rebuilt text p m' o w := by
  obtain ⟨print, cert, m', accepted, _⟩ := render_roundtrip a (root_code_limits w (member_scoped a) hc)
  obtain ⟨o, rebuilt⟩ := compile_parsed accepted hc
  exact ⟨_, m', o, print, cert, rebuilt⟩

theorem canonical {p} (g : Scoped 1 p) (h : CanWrite p) : ∃ m o, Rebuilt (render p) p m o :=
  canonical_root .wrapped g h

theorem recover_root_bytes_iff (b : ByteArray) (w : Root) (p : Tree) :
    (decode? b).bind recoverRoot = some (w, p) ↔ Scoped w.arity p ∧ Limits p ∧
      count p.layout ≤ 50000 ∧ Encodes b.data.toList (core p w) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.decodeIff w b p

theorem recompile_root_bytes {b w p} (h : (decode? b).bind recoverRoot = some (w, p)) (hc : CanWrite p w) :
    ∃ m o, Rebuilt (render p w) p m o w ∧ decode? b = some (core p w) ∧ decode? (stripped p w) = decode? b ∧
      (Wire.NamesFit o → (Pipeline.compile {} (render p w).toUTF8).toOption.bind decode? = decode? b) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.fromBytes h hc

theorem recover_bytes_iff (b : ByteArray) (p : Tree) :
    (decode? b).bind recover = some p ↔ Scoped 1 p ∧ Limits p ∧
      count p.layout ≤ 50000 ∧ Encodes b.data.toList (core p) :=
  (Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.wrappedBytes b p).trans (recover_root_bytes_iff b .wrapped p)

/-- Successful recognition supplies the reader limit. The two emissions preserve input Core. -/
theorem recompile_bytes {b p} (h : (decode? b).bind recover = some p) (hc : CanWrite p) :
    ∃ m o, Rebuilt (render p) p m o ∧ decode? b = some (core p) ∧ decode? (stripped p) = decode? b ∧
      (Wire.NamesFit o → (Pipeline.compile {} (render p).toUTF8).toOption.bind decode? = decode? b) :=
  recompile_root_bytes ((Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.wrappedBytes ..).mp h) hc

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

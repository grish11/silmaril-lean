module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Binary
import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.CoreThms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Frame
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Certify

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Wire

section

private theorem closed {p bs} (h : Body p bs) (g : Cond → StateM (List Cond) Cond) :
    (Conditions.mapInstrsM g bs []).2 = [] := by
  induction h with
  | exit => cbv
  | op a _ _ ih =>
    simp only [Conditions.mapInstrsM]
    cases a <;> exact ih
  | @child l q p is bs hq hp iq ip =>
    simp only [Conditions.mapInstrsM]
    change (Conditions.mapInstrsM g bs (Conditions.mapInstrsM g is []).2).2 = []
    rw [iq, ip]

theorem noConditions {p m} (h : Admitted p m) : Pipeline.openConds m = [] := by
  obtain ⟨_, _, _, h, rfl⟩ := h
  have he := congrArg List.reverse (closed h (fun c => do modify (c :: ·); pure c))
  conv at he => lhs; cbv
  cbv
  exact he

end

theorem complete {text p m} (src : Parsed text p m) (hc : CodeFits p) :
    ∃ o, Result text p m o := by
  have c := compile_admitted src.admitted (indices hc)
  obtain ⟨x, ts, hx, ht, _, _, out⟩ := c.lowered
  let o := GuardedLoops.output p x ts
  have shape : Produced p o := ⟨x, ts, hx, ht, rfl⟩
  have plain := stripped hc
  refine ⟨o, src, c, shape, out, plain.write, plain, ?_⟩
  intro hn
  have w := defaultWrite shape hc hn
  refine ⟨?_, w⟩
  have parse : frontEnd {} text.toUTF8 = .ok m := by rw [frontEnd, src.bytes]; rfl
  have closed := noConditions src.admitted
  change Pipeline.toOutput {} m = .ok o at out
  unfold Pipeline.compile
  rw [parse]
  simp [closed, out, w.write, Except.mapError, bind, Except.bind]

theorem recovered {c p} (h : GuardedLoops.inverse? c = some p) (hc : CodeFits p) (lim : count p ≤ 50000) :
    ∃ m o, Result (spelling p) p m o ∧ Silmaril.Wasm.Binary.Core.decode? (bare p) = some c ∧
      (NamesFit o → (Pipeline.compile {} (spelling p).toUTF8).toOption.bind
        Silmaril.Wasm.Binary.Core.decode? = some c) := by
  obtain ⟨_, rfl⟩ := (GuardedLoops.inverse_iff ..).mp h
  obtain ⟨m, src⟩ := GuardedLoops.parsed p
  obtain ⟨o, g⟩ := complete src hc
  refine ⟨m, o, g, (g.stripped.readback lim).core, fun hn => ?_⟩
  obtain ⟨hw, w⟩ := g.defaultWrite hn
  rw [hw]
  exact (w.readback lim).core

open Silmaril.Wasm.Binary.Core (decode?)

theorem rebuild {b p} (h : (decode? b).bind GuardedLoops.inverse? = some p) (hc : CodeFits p) :
    ∃ m o, Result (spelling p) p m o ∧ decode? b = some (moduleCore p) ∧
      Readback p (plainOutput p) (bare p) ∧ (NamesFit o → Readback p o (named p o)) := by
  obtain ⟨_, lim, _⟩ := (bytesInverse b p).mp h
  obtain ⟨c, hd, inv⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, rfl⟩ := (GuardedLoops.inverse_iff ..).mp inv
  obtain ⟨m, src⟩ := GuardedLoops.parsed p
  obtain ⟨o, g⟩ := complete src hc
  exact ⟨m, o, g, hd, g.stripped.readback lim, fun hn => (g.defaultWrite hn).2.readback lim⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire

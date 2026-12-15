module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Syntax
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Lex
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Module

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

private theorem budget {ts : Array LToken} {i : Nat} {ns p body pre rest}
    (s : Lines ns p body) (h : (ts.toList.map (·.tok)).drop i = pre ++ (body ++ rest)) :
    6 * depth p.layout ≤ 64 * ts.size + 48 := by
  have b := tokenBound s
  have a := congrArg List.length h
  simp only [List.length_drop, List.length_map, Array.length_toList, List.length_append] at a
  omega

theorem cursorBare {ts : Array LToken} {i : Nat} {ns p body r} (s : Lines ns p body)
    (h : (ts.toList.map (·.tok)).drop i = header ++ (body ++ .rbrace :: r)) :
    let j := i + 9 + body.length + 1
    ∃ bs l, Arm ns p bs ∧ (ts.toList.map (·.tok)).drop j = r ∧
      (Parse.blockInstr ts (64 * ts.size + 57)).run i = .ok (loop bs l, j) :=
  bareCursor (sequence s _ (budget s h)) h

theorem cursor {ts : Array LToken} {i : Nat} {ns p body v x r}
    (ok : Parse.identOrKeyword? v = some x) (s : Lines (x :: ns) p body)
    (h : (ts.toList.map (·.tok)).drop i = opening v ++ (body ++ .rbrace :: .rbrace :: r)) :
    let j := i + 14 + body.length + 2
    ∃ bs z l, Arm (x :: ns) p bs ∧ (ts.toList.map (·.tok)).drop j = r ∧
      (Parse.blockInstr ts (64 * ts.size + 60)).run i = .ok (namedBlock x z l bs, j) := by
  exact scopeCursor ok (sequence s _ (budget s h)) h

theorem ofScript {text p ts} (lexed : lexString text = .ok ts) (s : Script p (ts.toList.map (·.tok))) :
    ∃ m, Accepted text p m := by
  obtain ⟨v, x, body, ok, g, eq⟩ := s
  simp only [List.append_assoc] at eq
  obtain ⟨bs, post, l, h, out⟩ := parse_tokens ok g eq
  have hb : parseBytes text.toUTF8 = .ok (located x bs post l) := by
    unfold lexString at lexed
    simp only [parseBytes, lexed, out]
  exact ⟨_, ⟨x, bs, post, l, h, rfl⟩, hb, hb⟩

theorem parsed {p} (s : Scoped 1 p) : ∃ m, Accepted (render p) p m := by
  obtain ⟨ts, h, g⟩ := lexTree p s
  exact ofScript h g

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

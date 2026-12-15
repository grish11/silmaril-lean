module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Module
import Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops
open Fragment.ParseProfile
open GuardedLoops.Source (head beginKinds)

-- A chunk ending in a non-quote can be prepended without changing quote safety.
private theorem join (u v : List PTok) (h : InProfile u = true) (g : InProfile v = true)
    (last : u.getLast? ≠ some (.word "'")) : InProfile (u ++ v) = true := by
  simp only [InProfile, Bool.and_eq_true, List.all_append] at *
  refine ⟨⟨h.1, g.1⟩, ?_⟩
  induction u with
  | nil => exact g.2
  | cons a u ih =>
    cases u with
    | nil => cases v <;> simp_all [quoteSafe]
    | cons b u => simp_all [quoteSafe]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem run (p : Plan) (r : List PTok) (h : InProfile r = true) :
    InProfile (words p ++ r) = true ∧ (words p).map PTok.full = items p := by
  induction p generalizing r with
  | exit => exact ⟨join Source.branchWords _ (by decide) h (by decide), by decide⟩
  | op a p ih =>
    have ok : InProfile (Slots.words a) = true := by cases a <;> decide
    have hm : (Slots.words a).map PTok.full = Slots.kinds a := by cases a <;> decide
    simp only [words, items, List.append_assoc, List.map_append, hm, (ih r h).2, and_true]
    exact join _ _ ok (ih r h).1 (by cases a <;> decide)
  | child q p iq ip =>
    have next := join [.word "}"] _ (by decide) (ip r h).1 (by decide)
    have inner := iq _ next
    have hm : intro.map PTok.full = header := by decide
    simp only [words, items, List.append_assoc, List.cons_append, List.map_append, List.map_cons,
      hm, inner.2, (ip r h).2]
    exact ⟨join intro _ (by decide) inner.1 (by decide), rfl⟩

theorem lexes (xs : Plan) :
    ∃ ts, lexString (spelling xs) = .ok ts ∧ ts.toList.map (·.tok) = tokens xs := by
  let pre := head
  have hp : InProfile pre = true := by decide
  have hk : pre.map PTok.full = beginKinds := by decide
  obtain ⟨hs, he⟩ := run xs Source.closeWords (by decide)
  have ht : Source.closeWords.map PTok.full ++ [.eof] = Source.closeKinds := by decide
  obtain ⟨ts, h, g⟩ := full_lex (join pre _ hp hs (by decide))
  rw [List.map_append, List.append_assoc, hk, List.map_append, List.append_assoc, he, ht] at g
  exact ⟨ts, by simpa [spelling, pre, List.append_assoc] using h, by simpa [tokens, List.append_assoc] using g⟩

open Parse Fragment.ParseGrammar.Proofs.GL

theorem cursor (p : Plan) {ts : Array LToken} {i : Nat} {r : List Token}
    (h : (ts.toList.map (·.tok)).drop i = header ++ (items p ++ .rbrace :: r)) :
    let j := i + 9 + (items p).length + 1
    ∃ bs l, Body p bs ∧ (ts.toList.map (·.tok)).drop j = r ∧
      (blockInstr ts (64 * ts.size + 57)).run i = .ok (loop bs l, j) := by
  have lim : 3 * depth p ≤ 64 * ts.size + 48 := by
    have a := room p
    have b := congrArg List.length h
    simp only [List.length_drop, List.length_map, Array.length_toList, List.length_append] at b
    omega
  exact whileCursor p (sequence p _ lim) h

theorem ofLex {text p ts} (lexed : lexString text = .ok ts) (kinds : ts.toList.map (·.tok) = tokens p) :
    ∃ m, Parsed text p m := by
  obtain ⟨bs, post, l, h, parsed⟩ := parse_tokens kinds
  have hb : parseBytes text.toUTF8 = .ok (moduleAST bs post l) := by
    unfold lexString at lexed
    simp only [parseBytes, lexed, parsed]
  exact ⟨_, ⟨bs, post, l, h, rfl⟩, hb, hb⟩

theorem parsed (p : Plan) : ∃ m, Parsed (spelling p) p m := by
  obtain ⟨_, h, g⟩ := lexes p
  exact ofLex h g

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

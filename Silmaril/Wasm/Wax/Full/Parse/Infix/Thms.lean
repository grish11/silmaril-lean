module

public import Silmaril.Wasm.Wax.Full.Parse.Infix.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Parse.Infix.Loop
import Silmaril.Proofs.Wasm.Wax.Full.Parse.Infix.Flat

/-! # Located Full Wax infix parsing

`expr` is the production parser, at precedence zero outside dispatch, with
`parseModule`'s token-size budget. The boundary token is not consumed. Token
payloads and spans are arbitrary; lexical validity is not assumed or inferred.
The converse is for flat alternating atoms and binary operators only, not
parentheses, prefix/postfix operators, casts, ternaries or malformed streams.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Parse.Infix

variable {ts : Array LToken} {i j k q : Nat} {l m : Loc} {t : Token} {o : BinOp} {x y : Instr Loc}

theorem complete (g : Tree ts i j q l x) (ht : ts[j]? = some ⟨t,m⟩) (he : End t) :
    (expr ts (64*(ts.size+1)) 0 false).run i = .ok ((x,.plain),j) :=
  Proofs.Wasm.Wax.Full.Parse.Infix.complete g ht he

/-- Soundness and completeness, including the exact result kind and cursor. -/
theorem parse_iff (flat : Flat ts i j) (ht : ts[j]? = some ⟨t,m⟩) (he : End t)
    (result : (Instr Loc × Kind) × Nat) :
    (expr ts (64*(ts.size+1)) 0 false).run i = .ok result ↔
      ∃ q l x, Tree ts i j q l x ∧ result = ((x,.plain),j) :=
  Proofs.Wasm.Wax.Full.Parse.Infix.parse_iff flat ht he result

/-- Two comparisons, possibly mixed, separated by arbitrary tighter expressions.
Failure points at the second operator before its right operand is inspected. -/
theorem chained {a b : Nat} {r e : Loc} {u : Token} {v : BinOp}
    (left : Tree ts i k a l x) (ha : 4 < a) (ht : ts[k]? = some ⟨t,m⟩) (ho : Op t 4 o)
    (right : Tree ts (k+1) j b r y) (hb : 4 < b) (hu : ts[j]? = some ⟨u,e⟩) (hv : Op u 4 v) :
    (expr ts (64*(ts.size+1)) 0 false).run i =
      .error ⟨e,"Comparison operators are not associative; add parentheses."⟩ :=
  Proofs.Wasm.Wax.Full.Parse.Infix.chained left ha ht ho right hb hu hv

end Silmaril.Wasm.Wax.Full.Parse.Infix

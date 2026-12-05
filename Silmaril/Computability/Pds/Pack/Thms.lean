module

public import Silmaril.Computability.Pds.Pack.Defs
public import Silmaril.Computability.Pds.Wire.Thms
public import Silmaril.Computability.Pds.Grammar.Thms
public import Silmaril.Computability.Pds.Raw.Thms
import Silmaril.Proofs.Computability.Pds.Pack

/-!
# Raw query packing on a machine: the theorems

* `pack_run` — on **arbitrary** bits whose declaration and letter fields parse, one exact run to
  the rule list's entry: the unread bits on the input stack, the echo consumed, every counter
  empty, `stateStore` of the declarations and `letterStore` of the letters on the record stacks.
* `pack_encQuery`, `pack_rawQuery` — the same from `Encode.encQuery`'s own bits, and from any bit
  string `Raw.rawQuery` decodes; the bits left are exactly the encoding of the remaining fields.
* `pack_rawFrame` — against #7936's specification: when `Raw.rawFrame` packs a frame, the records
  the machine wrote are that frame's first and fourth regions.
* `pack_reject` — bits whose declaration or letter field does not parse (odd, truncated,
  malformed) halt in `reject` within `3 * |bits| + 3` transitions.
* `write_run` — the reusable length-prefixed record writer: any list whose element tokens split
  into `store`.

The grammar's runs come from #7500's field theorems for `gHalt` and `gStay`, carried to the
packer by the wiring's `runs_running` and `runs_halted`.
-/

public section

namespace Silmaril.Computability.Pds.Pack

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Checker
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Raw
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Store
open Silmaril.Computability.Pds.Wire
open Turing

/-! ## The wiring -/

/-- The packer runs the grammar's statement at every grammar label. -/
theorem embeds_gHalt : Embeds (fun l => ∃ q, l = PLbl.q q) gHalt packProgram :=
  Proofs.Computability.Pds.Pack.embeds_gHalt

theorem embeds_gStay : Embeds (fun l => ∃ q, l = PLbl.q q) gStay packProgram :=
  Proofs.Computability.Pds.Pack.embeds_gStay

/-- #7500's declaration list is valid at the packer's labels, for either grammar side. -/
theorem fPStates_valid (M : PLbl → TM2.Stmt alph PLbl St) (hM : ∀ l, M (.q l) = qStmt l) :
    Valid M fPStates :=
  Proofs.Computability.Pds.Pack.fPStates_valid M hM

theorem fPLetters_valid (M : PLbl → TM2.Stmt alph PLbl St) (hM : ∀ l, M (.q l) = qStmt l) :
    Valid M fPLetters :=
  Proofs.Computability.Pds.Pack.fPLetters_valid M hM

theorem packer_initList (bs : List Bool) :
    Turing.initList packer bs = pcfg .start packEntry bs [] noCtr noRec :=
  Proofs.Computability.Pds.Pack.packer_initList bs

/-! ## The record writer -/

/-- **The length-prefixed record writer.** From the echo of `encNat n ++ body` to `store` on
the record stack `d`, in order, above whatever `d` held, at the next field's entry, with the
echo consumed — for any element tokens `body` that split into `store`. -/
theorem write_run (d : Dst) (bs : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym)
    (n : Nat) (body : List Tok) (store : List WSym) (hbody : splitToks body = store) :
    RunsTo packProgram (writeCost (encNat n ++ body).length n)
      (pcfg .start (.cv d) bs (tokensBits (encNat n ++ body)).reverse cs E)
      (pcfg .start (spCont d) bs [] cs (Function.update E d (store ++ E d))) :=
  Proofs.Computability.Pds.Pack.write_run d bs cs E n body store hbody

/-- The declarations: #7500's field, then the writer. -/
theorem states_phase {bs bs₁ : List Bool} {xs : List (Nat ⊕ Nat)}
    (h : decListB specState bs = some (xs, bs₁)) (E : Dst → List WSym) :
    RunsTo packProgram
      (costListB costStateB xs + writeCost (encListWith encState xs).length xs.length)
      (pcfg .start packEntry bs [] noCtr E)
      (pcfg .start (.q (.lst .letters .l1)) bs₁ [] noCtr
        (Function.update E .decl (stateStore xs ++ E .decl))) :=
  Proofs.Computability.Pds.Pack.states_phase h E

/-- The letters: #7500's field, then the writer. -/
theorem letters_phase {bs bs₁ : List Bool} {cs : List Nat}
    (h : decListB specNum bs = some (cs, bs₁)) (E : Dst → List WSym) :
    RunsTo packProgram
      (costListB costNum cs + writeCost (encListWith encNat cs).length cs.length)
      (pcfg .start (.q (.lst .letters .l1)) bs [] noCtr E)
      (pcfg .start (.q (.lst .rules .l1)) bs₁ [] noCtr
        (Function.update E .letr (letterStore cs ++ E .letr))) :=
  Proofs.Computability.Pds.Pack.letters_phase h E

/-! ## The tranche, end to end -/

/-- **From raw bits to declaration and letter records.** Exactly `packCost` transitions, ending
at the grammar's rule-list entry with the unread bits retained. -/
theorem pack_run {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    (h : specHead bs = some ((xs, cs), rest)) :
    RunsTo packProgram (packCost xs cs) (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start (.q (.lst .rules .l1)) rest [] noCtr (recs xs cs)) :=
  Proofs.Computability.Pds.Pack.pack_run h

/-- The two fields, read off canonical tokens. -/
theorem specHead_tokens (xs : List (Nat ⊕ Nat)) (cs : List Nat) (ts : List Tok) :
    specHead (tokensBits (encListWith encState xs ++ (encListWith encNat cs ++ ts)))
      = some ((xs, cs), tokensBits ts) :=
  Proofs.Computability.Pds.Pack.specHead_tokens xs cs ts

/-- **On `Encode.encQuery`'s own bits**: the records of the query's declarations and letters,
and the bits of every later field left unread. -/
theorem pack_encQuery (q : Query) :
    RunsTo packProgram (packCost q.states q.letters)
      (pcfg .start packEntry (tokensBits (encQuery q)) [] noCtr noRec)
      (pcfg .start (.q (.lst .rules .l1)) (tokensBits (tailToks q)) [] noCtr
        (recs q.states q.letters)) :=
  Proofs.Computability.Pds.Pack.pack_encQuery q

/-- A bit string `rawQuery` accepts is the canonical encoding of the query it returns. -/
theorem rawQuery_bits {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    bs = tokensBits (encQuery q) :=
  Proofs.Computability.Pds.Pack.rawQuery_bits h

/-- **On any raw string `rawQuery` decodes.** -/
theorem pack_rawQuery {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    RunsTo packProgram (packCost q.states q.letters) (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start (.q (.lst .rules .l1)) (tokensBits (tailToks q)) [] noCtr
        (recs q.states q.letters)) :=
  Proofs.Computability.Pds.Pack.pack_rawQuery h

/-- **Against #7936's specification.** Whenever `rawFrame` packs a frame, the machine run from
the same bits writes exactly that frame's declaration region and its letter region. -/
theorem pack_rawFrame {bs : List Bool} {trailer frame : List WSym}
    (h : rawFrame bs trailer = some frame) :
    ∃ q : Query, rawQuery bs = some q ∧ valid q = true ∧
      RunsTo packProgram (packCost q.states q.letters) (pcfg .start packEntry bs [] noCtr noRec)
        (pcfg .start (.q (.lst .rules .l1)) (tokensBits (tailToks q)) [] noCtr
          (recs q.states q.letters)) ∧
      frame = recs q.states q.letters .decl ++ WSym.ssep :: (edgeStore q.automaton.edges
        ++ WSym.ssep :: ((encListWith encRule q.system.rules).map WSym.tok ++ WSym.ssep
          :: (recs q.states q.letters .letr ++ WSym.ssep :: (WSym.vmark
            :: (wordSyms q.stack ++ WSym.ssep :: WSym.zmark
              :: (stateStore [q.queryState] ++ WSym.ssep
                :: (stateStore q.automaton.final ++ WSym.ssep :: trailer))))))) :=
  Proofs.Computability.Pds.Pack.pack_rawFrame h

/-- **Linear**: at most three transitions per bit the two fields occupy, plus two. -/
theorem packCost_le (xs : List (Nat ⊕ Nat)) (cs : List Nat) :
    packCost xs cs
      ≤ 3 * (tokensBits (encListWith encState xs ++ encListWith encNat cs)).length + 2 :=
  Proofs.Computability.Pds.Pack.packCost_le xs cs

/-- **Malformed, odd and truncated fields reject.** If the declaration or the letter field does
not parse, the packer halts in `reject` within `3 * |bits| + 3` transitions — inside the field,
by #7500's own rejection run. -/
theorem pack_reject {bs : List Bool} (h : specHead bs = none) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 3 * bs.length + 3 ∧
        RunsTo packProgram j (pcfg .start packEntry bs [] noCtr noRec)
          (phlt .reject bs' o' cs' E') :=
  Proofs.Computability.Pds.Pack.pack_reject h

end Silmaril.Computability.Pds.Pack

end

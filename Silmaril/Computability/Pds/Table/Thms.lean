module

public import Silmaril.Computability.Pds.Table.Defs
import Silmaril.Proofs.Computability.Pds.Table

public section

namespace Silmaril.Computability.Pds.Table

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Turing

/-! ## The operation

A bounded table scan that a field loop can call: the key is preserved, the encoding comes back
intact, the matches are counted, and **every other counter is untouched** — the base of the
counter state is arbitrary, which is what lets the caller keep its own traversal index. -/

/-- **The table scan, as an operation.** For any machine carrying the site's statements: from
anywhere in a traversal (`o.reverse ++ inp = bs` is the cursor), with the key tallied, the rest
of the encoding is parked, the encoding restored, the declared-states table scanned, and the
operation returns **to its continuation** with the key intact, the whole encoding reversed on
the output stack and the flag increased by exactly the number of matches. -/
theorem table_scan_run {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {base : Ctr → List Unit}
    (site : TblSite Λ) (hs : TblOk M site) (k : Nat ⊕ Nat) (ss : List (Nat ⊕ Nat))
    (bs r1 inp o : List Bool) (hdec : bs = encNum ss.length ++ (elemsBitsOf ss ++ r1))
    (hsplit : o.reverse ++ inp = bs) (fl : Nat) :
    ∃ (j : Nat), j ≤ 5 * bs.length + 5 + scanBound (idxOf k) ss ∧
      RunsTo M j (cfg .start site.park inp o (wkey base k fl 0))
        (cfg .start site.cont [] bs.reverse (wkey base k (fl + countMatches k ss) 0)) :=
  Proofs.Computability.Pds.Table.table_scan_run site hs k ss bs r1 inp o hdec hsplit fl

/-- This machine's instance of the operation — every hypothesis `rfl`. -/
theorem tabSite_ok : TblOk tabProgram tabSite :=
  Proofs.Computability.Pds.Table.tabSite_ok

/-- Its comparison pipeline is [the work stacks'](../Work/Defs.lean) scan interface. -/
theorem tabScan_ok : ScanOk tabProgram tabScan :=
  Proofs.Computability.Pds.Table.tabScan_ok

/-! ## The round traversal

The machine agrees with `queryProgram` at every label of the grammar, so the decoder — and the
site-indexed copy of the first three fields a round re-runs — is the compiler's own. -/

/-- **The machine reads the query.** -/
theorem readsQuery_tab : ReadsQuery tabProgram :=
  Proofs.Computability.Pds.Table.readsQuery_tab

theorem fRStates_valid : Valid tabProgram fRStates :=
  Proofs.Computability.Pds.Table.fRStates_valid

theorem fRLetters_valid : Valid tabProgram fRLetters :=
  Proofs.Computability.Pds.Table.fRLetters_valid

/-- **A skipped rule is read by the compiled rule field**, whose exit is the subject list's
loop — so skipping one item costs the loop step, the dispatch step and the field. -/
theorem fRRule_valid : Valid tabProgram fRRule :=
  Proofs.Computability.Pds.Table.fRRule_valid

/-- **Locating the item a round checks**: the dispatcher skips `sk` items with that field and
reads item `sk`'s source as the key, leaving the scan's entry configuration. -/
theorem locate_run (ix : Nat) (as : List RuleTuple) (sk : Nat) (r : RuleTuple)
    (x y o : List Bool) (hc : decCountB fRRule.spec as.length x = some (as, y))
    (hr : as[sk]? = some r) :
    ∃ (j : Nat) (c inp : List Bool),
      j ≤ 3 * x.length + 3 * as.length + 6 ∧ x = c ++ inp ∧ 2 * r.1 + 2 ≤ x.length ∧
      RunsTo tabProgram j
        (cfg .start (QLbl.lst ListSite.rrules LPos.loop) x o (loc ix sk 0 as.length 0))
        (cfg .start (QLbl.val VPos.park) inp (c.reverse ++ o) (loc ix 0 0 0 r.1)) :=
  Proofs.Computability.Pds.Table.locate_run ix as sk r x y o hc hr

/-! ## One round -/

/-- **A round whose item is declared advances the index** and leaves the encoding exactly as
it found it — the next round's entry configuration. -/
theorem round_pass {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (ix : Nat) (r : RuleTuple) (hr : t.2.2.1[ix]? = some r)
    (hmem : (Sum.inl r.1 : Nat ⊕ Nat) ∈ t.1) :
    ∃ (j : Nat), j ≤ roundBound bs.length ∧
      RunsTo tabProgram j
        (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc ix ix 0 0 0))
        (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc (ix + 1) (ix + 1) 0 0 0)) :=
  Proofs.Computability.Pds.Table.round_pass h ix r hr hmem

/-- **A round whose item is not declared rejects**, immediately — no failure counter. -/
theorem round_fail {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (ix : Nat) (r : RuleTuple) (hr : t.2.2.1[ix]? = some r)
    (hmem : (Sum.inl r.1 : Nat ⊕ Nat) ∉ t.1) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ roundBound bs.length ∧
      RunsTo tabProgram j
        (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc ix ix 0 0 0)) c ∧
      Halted tabProgram c ∧ accepts c = false :=
  Proofs.Computability.Pds.Table.round_fail h ix r hr hmem

/-- **The last round**: the index has caught up with the rules, every one is read plainly, and
the machine accepts with the whole encoding reversed on the output stack. -/
theorem round_exh {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) (ix : Nat)
    (hix : t.2.2.1.length ≤ ix) :
    ∃ (j : Nat) (cs : Ctr → List Unit), j ≤ roundBound bs.length ∧
      RunsTo tabProgram j
        (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc ix ix 0 0 0))
        (hlt .accept [] bs.reverse cs) :=
  Proofs.Computability.Pds.Table.round_exh h ix hix

/-- **The rounds**, as one induction: the machine halts, and accepts exactly when every rule
from the current index on has a declared source. -/
theorem rounds_run {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (n ix : Nat) (hn : t.2.2.1.length ≤ ix + n) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ (n + 1) * roundBound bs.length ∧
      runSteps tabProgram j
          (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc ix ix 0 0 0)) = some c ∧
        Halted tabProgram c ∧
        (accepts c = true ↔
          (t.2.2.1.drop ix).all (fun r => decide ((Sum.inl r.1 : Nat ⊕ Nat) ∈ t.1)) = true) ∧
        (accepts c = true → ∃ cs : Ctr → List Unit, c = hlt .accept [] bs.reverse cs) :=
  Proofs.Computability.Pds.Table.rounds_run h n ix hn

/-! ## The decision -/

/-- **The machine decides the rules-source conjunct of a complete query encoding.** On every
bit string it halts within `tabBound |bits|` transitions — cubic in the input length — and
accepts **iff** the bits are a complete query encoding (the decoder's own full-input syntax
check) every one of whose rules has a declared source state. On acceptance the **encoding is
intact**, reversed on the output stack, with the input stack empty — the handover a further
conjunct starts from. -/
theorem tabReader_decides (bs : List Bool) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ tabBound bs.length ∧
      runSteps tabProgram j (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
          = some c ∧
        Halted tabProgram c ∧ (accepts c = true ↔ tabLang bs = true) ∧
        (accepts c = true → ∃ cs : Ctr → List Unit, c = hlt .accept [] bs.reverse cs) :=
  Proofs.Computability.Pds.Table.tabReader_decides bs

/-- The machine's initial configuration is `Turing.initList`'s, so `Turing.initList` starts it
directly on a bit string. -/
theorem tabReader_initList (bs : List Bool) :
    Turing.initList tabReader bs = cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr :=
  Proofs.Computability.Pds.Table.tabReader_initList bs

/-! ## The conjunct, at the source level -/

/-- The conjunct on the tuple is the conjunct on the query it denotes. -/
theorem tupleScoped_eq (t : QueryTuple) : tupleScoped t = rulesScoped (toQuery t) :=
  Proofs.Computability.Pds.Table.tupleScoped_eq t

/-- **The machine's language, in source terms.** -/
theorem tabLang_iff (bs : List Bool) :
    tabLang bs = true ↔
      ∃ t : QueryTuple, specQuery bs = some (t, []) ∧ rulesScoped (toQuery t) = true :=
  Proofs.Computability.Pds.Table.tabLang_iff bs

/-- **On coded token strings it is a condition on the decoded query**: the string decodes, and
every rule of the query it decodes to has a declared source. -/
theorem tabLang_tokensBits (ts : List Tok) :
    tabLang (tokensBits ts) = true ↔
      ∃ q : Query, Encode.decQuery ts = some q ∧ rulesScoped q = true :=
  Proofs.Computability.Pds.Table.tabLang_tokensBits ts

/-- **Every valid query satisfies the conjunct**: it is the first factor of
`Checker.ruleOk`. -/
theorem rulesScoped_of_valid {q : Query} (h : Checker.valid q = true) : rulesScoped q = true :=
  Proofs.Computability.Pds.Table.rulesScoped_of_valid h

/-- **And so does every well-formed query**: it is the first factor of
`Encode.Query.wellFormed`'s rules clause. -/
theorem rulesScoped_of_wellFormed {q : Query} (h : Query.wellFormed q = true) :
    rulesScoped q = true :=
  Proofs.Computability.Pds.Table.rulesScoped_of_wellFormed h

end Silmaril.Computability.Pds.Table

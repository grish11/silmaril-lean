module

public import Silmaril.Computability.Pds.Clause.Defs
import Silmaril.Proofs.Computability.Pds.Clause

public section

namespace Silmaril.Computability.Pds.Clause

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Computability.Pds.Table
open Turing

/-! ## The decision -/

/-- **The machine decides the whole rules clause of the checker's validity, on every bit
string.** It halts within `clBound |bits|` transitions — a uniform polynomial in the input
length — and accepts **iff** the bits are a complete query encoding (the decoder's own
full-input syntax check) all of whose rules satisfy `Checker.ruleOk`: source and every target
location among the declared states, popped symbol among the declared letters.

On acceptance the **encoding is intact** on the input stack with every counter clear — the
configuration a further clause's first pass expects, so `Pass.seq` extends this machine. -/
theorem clReader_decides (bs : List Bool) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ clBound bs.length ∧
      runSteps clProgram j (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
          = some c ∧
        Halted clProgram c ∧ (accepts c = true ↔ clLang bs = true) ∧
        (accepts c = true → c = hlt .accept bs [] noCtr) :=
  Proofs.Computability.Pds.Clause.clReader_decides bs

/-- The machine's initial configuration is `Turing.initList`'s, so it starts directly on a bit
string. -/
theorem clReader_initList (bs : List Bool) :
    Turing.initList clReader bs = cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr :=
  Proofs.Computability.Pds.Grammar.queryReader_initList bs

/-! ## The clause, at the source level -/

/-- **The clause is `Checker.ruleOk` for every rule** of the query the tuple denotes. -/
theorem tupleClause_rulesClause (t : QueryTuple) : tupleClause t = rulesClause (toQuery t) :=
  Proofs.Computability.Pds.Clause.tupleClause_rulesClause t

/-- And it is exactly what the three sweeps decide: the rules' sources, their popped symbols,
and the control locations of all their targets. -/
theorem tupleClause_eq (t : QueryTuple) :
    tupleClause t =
      (((t.2.2.1.flatMap srcKeys).all fun ki => decide ((Sum.inl ki : Nat ⊕ Nat) ∈ t.1)) &&
        ((t.2.2.1.flatMap popKeys).all fun ki => decide (ki ∈ t.2.1)) &&
          ((t.2.2.1.flatMap locKeys).all fun ki =>
            decide ((Sum.inl ki : Nat ⊕ Nat) ∈ t.1))) :=
  Proofs.Computability.Pds.Clause.tupleClause_eq t

/-- **The machine's language, in source terms.** -/
theorem clLang_iff (bs : List Bool) :
    clLang bs = true ↔
      ∃ t : QueryTuple, specQuery bs = some (t, []) ∧ rulesClause (toQuery t) = true :=
  Proofs.Computability.Pds.Clause.clLang_iff bs

/-- **On coded token strings it is a condition on the decoded query**: the string decodes, and
every rule of the query it decodes to satisfies `Checker.ruleOk`. -/
theorem clLang_tokensBits (ts : List Tok) :
    clLang (tokensBits ts) = true ↔
      ∃ q : Query, Encode.decQuery ts = some q ∧ rulesClause q = true :=
  Proofs.Computability.Pds.Clause.clLang_tokensBits ts

/-- **Every valid query satisfies the clause**: it is `Checker.valid`'s rules conjunct. -/
theorem rulesClause_of_valid {q : Query} (h : Checker.valid q = true) : rulesClause q = true :=
  Proofs.Computability.Pds.Clause.rulesClause_of_valid h

/-! ## The three passes

Each sweep is a `Table.Pass`: it hands the next the configuration it was given, or rejects.
`Table.Pass.seq` composes them and `Table.Pass.decides` turns the composite into a decision —
which is all the wiring of this machine is. -/

/-- **The first sweep**: every rule's source is a declared state. -/
theorem pass1 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s1 .states) LPos.l1)
      (QLbl.lst (.ls' .s2 .states) LPos.l1) (clSweep bs.length)
      ((t.2.2.1.flatMap srcKeys).all fun ki => decide ((Sum.inl ki : Nat ⊕ Nat) ∈ t.1)) :=
  Proofs.Computability.Pds.Clause.pass1 h

/-- **The second**: every rule's popped symbol is a declared letter — the same traversal, a
different key, and the **alphabet** as the table. -/
theorem pass2 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s2 .states) LPos.l1)
      (QLbl.lst (.ls' .s3 .states) LPos.l1) (clSweep bs.length)
      ((t.2.2.1.flatMap popKeys).all fun ki => decide (ki ∈ t.2.1)) :=
  Proofs.Computability.Pds.Clause.pass2 h

/-- **The third**: every target of every rule has a declared control location. The dispatch is
**inside** a rule, at each target, with the same global skip countdown. -/
theorem pass3 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s3 .states) LPos.l1) (QLbl.sw .s3 .acc)
      (clSweep bs.length)
      ((t.2.2.1.flatMap locKeys).all fun ki => decide ((Sum.inl ki : Nat ⊕ Nat) ∈ t.1)) :=
  Proofs.Computability.Pds.Clause.pass3 h

/-! ## What the sweeps are built from -/

/-- **The machine reads the query**: only the finish and the reserved `sw` labels differ from
`queryProgram`, so the decoder and the traversals are the compiler's own. -/
theorem readsQuery_cl : ReadsQuery clProgram :=
  Proofs.Computability.Pds.Clause.readsQuery_cl

/-- The declared-states table, for the sweeps that scan it. -/
theorem tblStates_ok (s : Sweep) (hs : s ≠ .s2) :
    TblGenOk clProgram (tblStates s) encStateB (fun x => 2 * idxOf x + 4) idxOf tagOf :=
  Proofs.Computability.Pds.Clause.tblStates_ok s hs

/-- The alphabet table, with the states field as its prelude — the operation's table
selection. -/
theorem tblLetters_ok :
    TblGenOk clProgram tblLetters encNum (fun n => 2 * n + 2) id (fun _ => 0) :=
  Proofs.Computability.Pds.Clause.tblLetters_ok

/-- A sweep's traversal prefix: the declared states and letters re-read, the rule count
loaded. -/
theorem clPassA (s : Sweep) {bs : List Bool} {t : QueryTuple} {rest : List Bool}
    (h : specQuery bs = some (t, rest)) (i sk : Nat) (o : List Bool) :
    ∃ (j : Nat) (c x y : List Bool),
      j ≤ 4 * bs.length + 2 ∧ bs = c ++ x ∧ t.2.2.1.length ≤ bs.length ∧
      decCountB (fRule s).spec t.2.2.1.length x = some (t.2.2.1, y) ∧
      RunsTo clProgram j
        (cfg .start (QLbl.lst (.ls' s .states) LPos.l1) bs o (loc i sk 0 0 0))
        (cfg .start (QLbl.lst (.ls' s .rules) LPos.loop) x (c.reverse ++ o)
          (loc i sk 0 t.2.2.1.length 0)) :=
  Proofs.Computability.Pds.Clause.clPassA s h i sk o

/-- Skipping a rule, on the first two sweeps: the compiled rule field. -/
theorem skipRule (s : Sweep) (hs : s ≠ .s3) (L : Nat) (r : RuleTuple) (x x' o : List Bool)
    (sk rem i : Nat) (hxL : x.length ≤ L) (hrem : rem ≤ L)
    (hspec : (fRule s).spec x = some (r, x')) :
    ∃ (j : Nat) (c : List Bool), j ≤ 2 * L + 1 ∧ x = c ++ x' ∧ RunsTo clProgram j
      (cfg .start (QLbl.sw s .dsp) x o (loc i (sk + 1) 0 rem 0))
      (cfg .start (QLbl.lst (.ls' s .rules) LPos.loop) x' (c.reverse ++ o)
        (loc i sk 0 rem 0)) :=
  Proofs.Computability.Pds.Clause.skipRule s hs L r x x' o sk rem i hxL hrem hspec

/-- Locating a target **inside** a rule, on the third sweep. -/
theorem s3_locateTarget (L i rem : Nat) (ts : List TargetTuple) (x y o : List Bool)
    (sk ki : Nat) (hxL : x.length ≤ L) (hrem : rem ≤ L)
    (hc : decCountB (fTarget .s3).spec ts.length x = some (ts, y))
    (hk : (ts.map fun tg => tg.1)[sk]? = some ki) :
    ∃ (j : Nat) (c inp : List Bool), j ≤ ts.length * (2 * L + 3) + (2 * L + 5) ∧
      x = c ++ inp ∧
      RunsTo clProgram j
        (cfg .start (QLbl.lst (.ls' .s3 .targets) LPos.loop) x o
          (locI i sk 0 ts.length rem 0))
        (cfg .start (QLbl.sw .s3 .park) inp (c.reverse ++ o) (loc i 0 0 0 ki)) :=
  Proofs.Computability.Pds.Clause.s3_locateTarget L i rem ts x y o sk ki hxL hrem hc hk

end Silmaril.Computability.Pds.Clause

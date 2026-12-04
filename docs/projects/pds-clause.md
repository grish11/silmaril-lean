# A complete validator clause: every rule's conditions

[The table scan](pds-table-scan.md) decided **one** of a rule's three conditions. This topic
decides [the checker's](pds-encoded-checker.md) `ruleOk` **in full**, for every rule of a
complete query encoding, as three composed passes — and the composition is a theorem, so the
next clause is wiring, not a new machine.

```lean
Checker.ruleOk states letters r =
  decide ((Sum.inl r.source : Nat ⊕ Nat) ∈ states) &&   -- the source is a declared state
  decide (r.pop ∈ letters) &&                           -- the popped symbol is a letter
  r.targets.all fun tg =>                               -- every target's control location
    decide ((Sum.inl tg.location : Nat ⊕ Nat) ∈ states) --   is a declared state

clLang bs = true  ↔  ∃ t, specQuery bs = some (t, []) ∧ rulesClause (toQuery t)
rulesClause q     =  q.rules.all (Checker.ruleOk q.states q.letters)
```

Those are exactly the conditions the definition imposes. **There is no alphabet check for a
target's pushed word**: neither `Checker.ruleOk` nor `Checker.valid` nor
`Encode.Query.wellFormed` constrains the replacement symbols, so there is nothing there to
decide. What is here is one check per rule for the first two conditions and one per **target of
each rule** for the third.

[`Clause.Defs`](../../Silmaril/Computability/Pds/Clause/Defs.lean) ·
[`Thms`](../../Silmaril/Computability/Pds/Clause/Thms.lean) ·
[`Examples`](../../Silmaril/Computability/Pds/Clause/Examples.lean)

## Passes, and why they compose

```lean
def Pass (M) (bs) (entry exit : Λ) (B : Nat) (P : Bool) : Prop :=
  ∃ j c, j ≤ B ∧ runSteps M j (cfg .start entry bs [] (loc 0 0 0 0 0)) = some c ∧
    (P = true → c = cfg .start exit bs [] (loc 0 0 0 0 0)) ∧
    (P = false → Halted M c ∧ accepts c = false)

theorem Pass.seq : Pass M bs e₁ e₂ B₁ P → Pass M bs e₂ e₃ B₂ Q → Pass M bs e₁ e₃ (B₁+B₂) (P && Q)
theorem Pass.decides (h : Pass M bs e₁ eacc B P) (hacc : M eacc = acceptStmt) : …
```

A pass reads the whole encoding and either hands the next pass **exactly the configuration it
was given** — the encoding on the input stack, every counter clear — or halts in `reject`.
That is the whole interface: `Pass.seq` chains, `Pass.decides` finishes, and the machine of
this topic is `(pass1.seq pass2).seq pass3 |> decides`. A future clause adds a pass; nothing
about the existing ones is re-proved.

## A sweep is a pass

```lean
theorem sweep_pass (site : SwSite Λ) (hs : SwOk M site) (htbl : TblGenOk M site.tbl enc cost ix tg)
    … (hlocate : ∀ i ki, ks[i]? = some ki → ⟨a run from the entry to the scan's park⟩)
      (hexhaust : ⟨a run from the entry to the sweep's end⟩) :
    Pass M bs site.entry site.next ((ks.length + 1) * (swRound …)) (ks.all ok)
```

Round `i` of a sweep locates the `i`-th item the condition applies to, reads its key, calls
[the table scan](pds-table-scan.md), and either advances the index or **rejects immediately**.
Only locating an item differs between conditions, and it enters through two hypotheses — so a
new condition is a new traversal and nothing else. The walk over the subject list is itself
proved once (`locate_gen`, `exhaust_gen`), for items that may carry **several** keys: a rule's
targets.

## Table selection

```lean
structure TblGenSite (Λ) where park rst2 pre tl1 tl2 : Λ; cmp : CmpSite Λ; cont : Λ
structure TblGenOk M site enc cost ix tg : Prop where … hitem : ItemOk M site.cmp.entry … …
```

Which table a scan reads is **where it is in the encoding** plus **how one item is read**:

* the **declared states** are the encoding's first field, so the scan starts right after the
  restore, and its items are serialized states (`Work.itemOk_stateAt`);
* the **alphabet** is the second, so a *prelude* — a run, supplied as a parameter — reads the
  states field first, and its items are bare unary numbers (`Work.itemOk_num`), whose tag is
  zero, which is why `Sum.inl n` is the key that matches them.

To make that possible the scan itself was split: `Work.CmpSite`/`CmpOk` is the comparison
pipeline — dispatch, duplicate and restore the key, compare index and tag, record, clear — and
`Work.ItemOk` is reading one item. `item_run_gen` and `scan_run_gen` are proved against those,
and the state-table statements of [the work stacks](pds-work-stacks.md) are re-derived as
instances, so nothing downstream changed.

## The machine

Three sweeps over three site-indexed copies of the grammar's first fields:

| sweep | subject | key | table |
| --- | --- | --- | --- |
| 1 | the rules | `r.source` | the declared states |
| 2 | the rules | `r.pop` | the **alphabet** (prelude: the states field) |
| 3 | the rules' **targets** | `tg.location` | the declared states |

The third sweep's dispatch is **inside** a rule: the rules loop reads a rule's source and
popped symbol plainly, and its targets loop dispatches per target against the **same global
skip countdown**. So the keys of one item are its targets' locations and no nested index is
needed — the inner counter `c1` carries the targets' count while `c0` carries the rules'
(`Table.locI`). Only the finish and the reserved `QLbl.sw` labels differ from `queryProgram`,
so `ReadsQuery clProgram` holds and the decoder — including **full-input syntax rejection** —
is inherited.

## What is proved

| | |
| --- | --- |
| `clReader_decides` | on **every** bit string: halts within `clBound \|bits\|` and accepts **iff** `clLang`, with the encoding intact at acceptance |
| `clLang_iff`, `clLang_tokensBits` | the language in source terms, and against `Encode.decQuery` |
| `tupleClause_rulesClause` | what the machine decides **is** `Checker.ruleOk` for every rule |
| `rulesClause_of_valid` | and it is `Checker.valid`'s rules conjunct |
| `pass1`, `pass2`, `pass3` | the three sweeps, each a `Pass` |
| `Pass.seq`, `Pass.decides`, `Pass.mono` | the composition |
| `sweep_pass`, `locate_gen`, `exhaust_gen` | the generic sweep and the walk over a subject list |
| `table_scan_gen`, `tblStates_ok`, `tblLetters_ok` | table selection, and this machine's two tables |
| `item_run_gen`, `scan_run_gen`, `itemOk_stateAt`, `itemOk_num` | the scan, generic in its item reader |

```lean
clStep L  = (L + 1) * (2 * L + 2) + (8 * L + 12)    -- one item, skipped or checked
clLoc L   = (L + 2) * clStep L                      -- locating the item a round checks
clRound L = swRound L (clLoc L) (2 * L + 2)         -- a round: locate, scan, bookkeeping
clSweep L = (L + 1) * (clRound L + (3 * L + 4))     -- a round per item, and the handover
clBound L = 3 * clSweep L + (10 * L + 20)           -- three sweeps, after the decode
```

The bound is a **uniform explicit polynomial** — quartic — because every per-item cost is
bounded by the whole input length and then multiplied by the number of items; the actual runs
are far smaller (3788 transitions on a 120-bit encoding whose bound is 1 395 220 034). The
rescanning design is what buys the loose bound: no cursor invariant, no bit counters, and the
same operation reused three times.

## Computed

[`Examples`](../../Silmaril/Computability/Pds/Clause/Examples.lean) runs the real
`Turing.TM2` step function in the kernel. A query with two rules, one with a target — all three
conditions holding — is **120 bits**, accepted in exactly **3788** transitions, a 3789th
unavailable, with the encoding intact on the input stack and the output stack empty. The three
failures are rejected **in three different sweeps**, which the step counts show: a bad
**source** at 792 (sweep one), a bad **popped symbol** at 2838 (sweep two), a bad **target
location** at 3807 (sweep three, after the first two passed). That last query decodes perfectly
*and* passes `Encode.Query.wellFormed` — which never looks at a rule's targets — while
`Checker.valid` and this machine reject it. A forty-bit prefix fails inside a field after 48
transitions and two trailing bits are rejected at the finish after 144.

## What is still missing

One clause of `Checker.valid`, and the operation that decides any membership condition.
Explicitly **not** done:

1. **The edge conditions.** `e.source ∈ states`, `e.letter ∈ letters` and the obligation list's
   scope are this topic's shape with the edge list as the subject — three more sweeps, needing
   one new ingredient: the edge's source is a **tagged** state, so the key carries a tag
   (`Table.locT` has the slot; the sweeps here only ever use tag zero).
2. **Canonicality and deduplication.** `e.targets = canon q.states e.targets` is not a
   membership test at all — it asks that a list be sorted and duplicate-free *relative to the
   declared order* — and `q.edges.Nodup` is a scan nested inside a scan. Neither is attempted.
3. **`q.final.all (· ∈ q.states)`, the queried root (`queryState.isLeft` and in scope) and
   `NoRootTargets`.** The first is a sweep with the final list as the subject. The root check
   is [the integrated machine's](pds-integrate.md), in a **different** machine: composing it
   with this one is now a `Pass` away, but it needs a traversal that reaches field 6, which
   does not exist yet.
4. **The solver.** Nothing here saturates anything.

**No validation claim, no machine reachability claim, no complexity-class claim.** One clause
of `Checker.valid` is decided by a verified machine with an explicit polynomial bound; that is
all.

## Kept separate

Classical and generalized APDA normalization, conjunctive grammars and the
pushdown-to-grammar reverse are untouched.

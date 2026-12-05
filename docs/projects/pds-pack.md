# Packing a raw query on a machine: declaration and letter records

[`Raw`](../../Silmaril/Computability/Pds/Raw/Defs.lean) specifies the raw query boundary:
`rawQuery` decodes the Boolean transport and `Encode.decQuery`, and `rawFrame` applies
`Checker.valid` and lays the decoded regions out as `Store.queryFrame` does. The prepared query
machine [`query_machine`](pds-store.md) starts from those regions. This topic is the machine
that **writes** them from the actual bits. Its first tranche writes the first and fourth regions,
the declaration records and the letter records, and stops at an exact continuation.

## What runs

`Pack.packProgram` is a `Turing.TM2` program. Its stacks are `Grammar.Stk ⊕ Dst`: the input,
echo and counter stacks of the [compiled query grammar](pds-grammar-compiler.md), with that
grammar's alphabets, plus two record stacks `decl` and `letr` over `Store.WSym`. It is bundled
as the `FinTM2` `Pack.packer`, whose input alphabet is `Bool`, so `Turing.initList packer bs` is
its entry configuration (`packer_initList`).

| phase | labels | what it does |
| --- | --- | --- |
| declarations | `.q l`, the grammar's own | #7500's list, tag and number kernels read the declared states, echoing the bits reversed |
| record writer | `.cv .decl` | one echoed bit pair per transition becomes one token on `decl`, with a separator after each terminator `s` |
| prefix stripper | `.sp .decl` | drops the list's length prefix (`u…u s` and its separator) and jumps to the letter list's entry |
| letters | `.q l` | #7500's letter list |
| writer, stripper | `.cv .letr`, `.sp .letr` | the same two statements on `letr`, jumping to the **rule list's entry** |

At the grammar's labels the program is `Wire.extStmt (qStmt l)`, and `qStmt l` is
`queryProgram l` relabelled into the packer's labels. Only the two list loops are re-routed, so
that they exit to the writer. The fields' runs therefore come from the existing validity proofs.
The program uses the `Grammar.unaryF_valid`, `tagF_valid` and `listF_valid` combinators at the
packer's labels, so no second decoder is written.

### Why the writer reads the echo

A field echoes the bits it consumes onto the output stack, reversed. Popping that echo one pair at
a time gives the list's tokens last first, and pushing each onto a record stack puts them back in
order. Separators are pushed before terminators, so the stack ends up as `Store.splitToks` of the
list's tokens. The declaration and letter elements each end in exactly one `s`, so `splitToks` of
the elements is the record store (`Store.splitToks_states`, `splitToks_letters`). Only the length
prefix is extra. It sits on top, where the stripper removes it.

The writer is one statement for both lists. `write_run` is the reusable form: for any list
`encNat n ++ body` whose element tokens split into `store`, it goes from the echo to `store` on
the chosen stack, on top of whatever that stack already holds, at the next field's entry, in
`writeCost (encNat n ++ body).length n = |tokens| + 1 + (n + 1)` transitions.

## The wiring

[`Wire`](../../Silmaril/Computability/Pds/Wire/Defs.lean) extends a machine with stacks of
another alphabet. `extAlph Γ Δ` keeps the old stacks' alphabets on the `inl` summand and gives the
new stacks `Δ`. `extStmt` runs a statement on the `inl` summand, and `relabel` renames jump
targets. The theorems are proved for arbitrary machines:

```lean
stepAux_extStmt : TM2.stepAux (extStmt Δ q) v (extStk S E) = extCfg E (TM2.stepAux q v S)
runs_running    : Embeds P M M' → (∀ l, ¬ P l → M l = halt)       →
                  RunsTo M k c c' → c'.l ≠ none → RunsTo M' k (extCfg E c) (extCfg E c')
runs_halted     : Embeds P M M' → (∀ l, ¬ P l → M l = goto self)  →
                  RunsTo M k c c' → c'.l = none → RunsTo M' k (extCfg E c) (extCfg E c')
```

Where the original machine halts at the extended machine's own labels, a run that ends running
cannot have passed through one of them. Where it stays put there, a run that ends halted cannot
have passed through one. So both runs carry over with the **same step count** and the new stacks
untouched. The packer uses two grammar-side machines, `gHalt` for success runs and `gStay` for
rejection runs. Both agree with `qStmt` at every grammar label, so the same validity proof serves
both.

## What is proved

| theorem | statement |
| --- | --- |
| `pack_run` | on **any** bits whose two fields parse (`specHead bs = some ((xs, cs), rest)`): exactly `packCost xs cs` transitions to the rule list's entry, `rest` on the input, the echo empty, the counters empty, `stateStore xs` on `decl` and `letterStore cs` on `letr` |
| `pack_encQuery` | from `tokensBits (encQuery q)`: the same, with `tokensBits (tailToks q)` (the encoding of the rules, edges, finals, queried state and stack word) left unread |
| `pack_rawQuery` | from any `bs` with `rawQuery bs = some q` (`rawQuery_bits`: such `bs` **is** `tokensBits (encQuery q)`) |
| `pack_rawFrame` | when `rawFrame bs trailer = some frame`, the run's `decl` and `letr` records are exactly `frame`'s declaration region and letter region, with the rest of the frame spelled out |
| `pack_reject` | when either field fails to parse (odd, truncated or malformed), the run halts in `reject` within `3 · |bs| + 3` transitions, inside the field, by #7500's own rejection run |
| `packCost_le` | `packCost xs cs ≤ 3 · |bits of the two fields| + 2` |

## Computed

[`Examples`](../../Silmaril/Computability/Pds/Pack/Examples.lean) steps the real `TM2.step` in the
kernel on actual `encQuery` bits:

| input | result |
| --- | --- |
| `Integrate.Examples.q1`, 78 bits | rule-list entry at **42** = `packCost`, records `l s ·  r s ·` and `s ·`, echo empty, later fields' bits unread |
| three declarations (`inr 2`, `inl 1`, `inr 1`), letters `3, 0` | the records spelled out token by token |
| no declarations, no letters | empty record stores, 12 transitions |
| `q1` cut at 9 bits (inside the declarations) | `reject` at 11, nothing written |
| `q1` cut at 17 bits (odd, inside the letters) | `reject` at 32, declarations already written |
| `q1` cut at 20 bits (exactly the two fields) | handover with no bits left; nothing later is claimed |
| a `00` where a tag pair belongs | `reject` at 7 |
| `Raw.Examples.qValid` | the run's `decl` equals the frame prefix `rawFrame` packs |

## Not claimed

The rules, edges, final states, queried state and stack word are **not** packed. The program
continues into the grammar's rule-list reader, but nothing is proved about that run. No
`Checker.valid` check runs on the machine. The records sit on two separate stacks and are not
assembled into `queryFrame` on one stack. The packer is not composed with the store machine
`wProgram`, whose alphabet and stacks are different. A complete-query entry and exit is the next
tranche. No reachability or complexity claim is made.

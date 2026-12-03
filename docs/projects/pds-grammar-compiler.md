# A verified compiler for the encoded grammar's schema

[The field schema](pds-field-schema.md) read one production — `Encode.decTarget` — by
hand-wiring a number field to the list-field machine, and listed the two things that stood in
the way of the rest of the grammar: a shape for the tagged branch, and a counted list whose
**element is itself a compiled field**. This topic replaces the hand-wiring with a compiler
for the whole fixed, non-recursive schema and instantiates it on the **rule** production,
which is exactly the case that was missing:

```
unary                     encNat
tag α β                   encState: `l` then α, or `r` then β
product α β               concatenation, as in encTarget / encRule / encEdge
list α                    encListWith: a unary count, then that many compiled α

rule   = unary × unary × list target        the target list on counter c0
target = unary × list unary                 the push list on counter c1
state  = tag unary unary
```

[`Grammar.Defs`](../../Silmaril/Computability/Pds/Grammar/Defs.lean) ·
[`Thms`](../../Silmaril/Computability/Pds/Grammar/Thms.lean) ·
[`Examples`](../../Silmaril/Computability/Pds/Grammar/Examples.lean)

## What a compiled field is

```lean
structure Field (Λ : Type) (α : Type) where
  spec : List Bool → Option (α × List Bool)   -- what it reads
  enc : α → List Bool                         -- the encoder the spec inverts
  cost : α → Nat                              -- its exact transition count
  entry exit : Λ                              -- its labels
  uses : Ctr → Bool                           -- the counter stacks it touches

structure Valid (M : Λ → TM2.Stmt alph Λ St) (F : Field Λ α) : Prop where
  sound   : ∀ a bs rest, F.spec bs = some (a, rest) → bs = F.enc a ++ rest
  cost_le : ∀ a, F.cost a ≤ 2 * (F.enc a).length
  run     : ∀ a bs rest o cs, F.spec bs = some (a, rest) →
              (∀ d, F.uses d = true → cs d = []) →
              RunsTo M (F.cost a) (cfg .start F.entry bs o cs)
                (cfg .start F.exit rest ((F.enc a).reverse ++ o) cs)
  rej     : ∀ bs o cs, F.spec bs = none → (∀ d, F.uses d = true → cs d = []) →
              ∃ j …, j ≤ 2 * bs.length + 2 ∧
                RunsTo M j (cfg .start F.entry bs o cs) (hlt .reject …)
```

The data is in the header, the obligations are carried across each combinator by a theorem.
`run` is the whole composition interface: a field runs to its **exit label in state `start`**,
which is the state the next field's theorems assume, leaves the suffix unread, and gives every
counter back as it found it.

## Counter stacks, one per nesting depth

A list counts its remaining elements on a unary stack, and its loop ends when that stack is
**empty** — so an inner list must not share a stack with an outer one, or it would pop the
outer count and run on. The schema is fixed and shallow, so a finite family of counters
suffices: three for the whole query grammar (the query's own lists, a rule's target list, a
target's push list). `Field.uses` records which counters a field touches, `listF_valid`
requires `E.uses d = false` for its own counter, and every `run` preserves all counters. That
is the entire frame discipline: no dynamic counter-frame invariant, and the side condition is
`decide`-checkable at each instantiation.

## The output: consumed bits, reversed

Every field echoes the bits it consumes onto the output stack, inside the transition that
consumes them, so a successful run leaves exactly `(enc a).reverse ++ o`. With
`Valid.sound` — `bs = enc a ++ rest` — that is a **proved denotation**: the output stack,
reversed, is a string the field's own decoder maps back to the value read. Nothing about the
output needs a separate framing convention, and a later validation pass can re-read it.

## The complete-input policy

`finishStmt` pops the input stack once: empty **accepts**, anything left **rejects**. So a
top-level machine accepts exactly the complete encodings, as `Encode.decQuery` demands, and
odd or truncated strings fail inside a pair read. `top_decides` packages this for any compiled
field:

```lean
theorem top_decides (F : Field Λ α) (hV : Valid M F) (hdone : M F.exit = finishStmt) (bs) :
    ∃ k c, k ≤ 2 * bs.length + 2 ∧ runSteps M k (cfg .start F.entry bs [] noCtr) = some c ∧
      Halted M c ∧ (accepts c = true ↔ langOf F bs = true) ∧
      (∀ a, F.spec bs = some (a, []) →
        c = hlt .accept [] (F.enc a).reverse noCtr ∧ k = F.cost a + 1)
```

A **linear** transition bound on every bit string, an observation equivalence, and the exact
accepting configuration and count — for free, from validity.

## What is proved

| | |
| --- | --- |
| `unaryF_valid` | the unary atom: exactly `2 m + 2` transitions, rejection within `\|bits\| + 2` |
| `prodF_valid` | the product: costs add, counters preserved, rejection in either half |
| `tagF_valid` | the tagged branch: the tag pair costs two and dispatches; both branches share an exit |
| `listF_valid` | **the counted list over an arbitrary compiled element**: the prefix ticks the counter, the loop runs the element field once per tick, a final loop step returns to the continuation |
| `fRule_valid`, `fTargets_valid` | the rule production, compiled from its shape — `fTargets` is a list whose element is a product that itself contains a list |
| `ruleReader_decides` | the rule machine halts within `2 · \|bits\| + 2` on every bit string and accepts **iff** the bits are a complete rule encoding |
| `ruleReader_success` | the accepting run: exactly `costRuleB r + 1` transitions, the whole input reversed on the output stack, every counter empty |
| `specRule_tokensBits`, `specTarget_tokensBits` | the compiled specifications **are** `Encode.decRule` and `Encode.decTarget`, through the two-bits-per-token coding |
| `ruleLang_tokensBits` | the machine's language on coded token strings is exactly `{ts \| ∃ r, Encode.decRule ts = some (r, [])}` |
| `ruleLang_encRule` | every encoded rule is accepted |
| `stateReader_decides`, `specState_tokensBits`, `stateLang_encState` | the same for the tagged `Encode.decState` production |
| `decListB_tokensBits` | the generic step: a compiled list corresponds to `Encode.decListWith` whenever its element does |

## Computed

[`Examples`](../../Silmaril/Computability/Pds/Grammar/Examples.lean) runs the real
`Turing.TM2` step function in the kernel. The rule `⟨1, 0, [⟨2, [1]⟩]⟩` is twenty-four bits of
`Encode.encRule`; the machine accepts in exactly **29** transitions with the whole input
reversed on the output stack, both counters empty, a thirtieth unavailable, against a bound of
50. For `⟨0, 1, [⟨2, [0, 3]⟩, ⟨1, []⟩]⟩` — forty bits — the configuration after **25**
transitions has the outer counter holding the one target still pending *and* the inner counter
two push elements: the two depths at once, on distinct stacks. `⟨0, 0, []⟩` is the loop's zero
case: six bits, eight transitions. A 23-bit prefix is rejected inside the fields; two extra
bits after a complete encoding are read and then **rejected at the finish**; a single bit and
the empty string are rejected. `Encode.encState (Sum.inr 2)` is accepted in nine transitions
by the tagged machine, and the token pair `u s` is not a state.

## What is still missing

1. **The query machine itself.** `decQuery` is seven fields — `list state`, `list unary`,
   `list rule`, `list edge`, `list state`, `state`, `list unary` — and then the
   complete-input check. Every one of them is an instance of the four combinators above, and
   three counters suffice (query lists on `c0`, a rule's target list or an edge's state list
   on `c1`, a target's push list on `c2`); what is **not** done is the label wiring: about
   sixty labels and one `rfl` per hypothesis. The `edge` production
   (`state × unary × list state`) is likewise an instance and is not instantiated here.
   Consequently **no iff against `Encode.decQuery` is claimed** — only against `decRule` and
   `decState`.
2. **The rule machine's counters are at depth 0 and 1.** As a sub-field of the query the same
   shapes would be instantiated at `c1` and `c2`; counters and labels are parameters, so this
   is a re-instantiation, not new theory, but it is not written.
3. **Validation and the solver.** This compiles *reading*. Nothing here checks a query's
   well-formedness, and nothing solves reachability: the charged checker
   ([encoded checker](pds-encoded-checker.md)) is still only a Lean function.
4. **Fuel arithmetic, allocation and simulation overhead**, the **number-to-word adapter**,
   and a **charged clock** — `Complexity.EXPTIME` is `HasTimeDecider .exponential`, which
   needs a `Program` plus a `PolynomialClock` bounding its steps on every input — all open, as
   in [the bit stage](pds-bit-stage.md).

**No complexity-class claim, no validation claim, no reachability claim.** Two productions of
the grammar are read by verified machines with observation equivalences and linear bounds;
that is all.

## Kept separate

Classical and generalized APDA normalization, conjunctive grammars and the
pushdown-to-grammar reverse are untouched.

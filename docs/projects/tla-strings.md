# TLA+ strings and `STRING`

*Specifying Systems* §16.1.10 defines a string to be a tuple of characters,
`"c₁…cₙ" = <<c₁, …, cₙ>>`, and `STRING == Seq(Char)`. It leaves the set
`Char` system-dependent, and only requires that characters with different
representations differ. The standard ASCII version lists the lower- and
upper-case letters, the digits, 31 symbols, tab, line feed, form feed,
carriage return and space, and the six escapes `\"`, `\\`, `\t`, `\n`, `\f`
and `\r`. A `\` may appear in an ASCII string only as the first character of
one of these escapes.
[Reference §16.1.10](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=325)

## Representation

The tagged model keeps its existing encoding. `Value.character c` puts the
Unicode scalar `c` under the `character` tag, and `Value.string s` is the
tuple of the characters of the decoded literal. Both are injective, so string
equality is equality of decoded character lists. A character value is never
an integer, Boolean, set or function. Record field names and field selection
use the same `Value.string` keys, so `[ab |-> 1].ab` and `[ab |-> 1]["ab"]`
lower to the same key term. Nothing in this profile changes those
encodings or the lowering of string literals.

A repertoire is an explicit `List Char`. `SetData.characters r` is the set of
its character values, and `SetData.strings r` is `Seq` of that set, so
`Value.seq_characters` states `Seq(Char) = STRING` with the ordinary
`Sequences` operator. `Repertoire.bookAscii` is the printed ASCII list in its
printed order: 98 distinct characters. The printed symbol list has no `!`, so
`!` is outside it, as is every non-ASCII character. Another repertoire is
another list. The laws below hold for every repertoire.
[Definitions](../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Strings/Defs.lean) ·
[Laws](../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Strings/Thms.lean)

| Law | Statement |
| --- | --- |
| `SetData.mem_strings` | A value is in `STRING` exactly when it is `Value.string s` for a string `s` whose characters are all in the repertoire. |
| `SetData.string_mem_strings` | `Value.string s ∈ STRING` exactly when every character of `s` is in the repertoire. |
| `SetData.string_mem_strings_iff_firstOutside` | The same test as a computable check: `Repertoire.firstOutside r s = none`. |
| `Repertoire.firstOutside_eq_some` | A reported position holds the reported character, and that character is outside the repertoire. |
| `Value.string_empty` | `"" = << >>`. |
| `Value.string_eq_integer_tuple_iff` | A string equals a tuple of integers only when both are empty. |
| `Value.len_string` | `Len(s)` is the number of decoded characters. |

## Source profile

String literals already lower in the ordinary collection profile to
`Term.string` with the decoded value, and evaluate to `Value.string`. The
parser accepts exactly the six escapes and rejects any other escape or a
raw line break in a literal. Like pinned SANY, it accepts other characters,
including tab and non-ASCII characters, unescaped.
[Pinned SANY literal grammar](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/javacc/tla%2B.jj#L1121-L1127)

`DataElab.Strings` adds one opt-in change. `Lowering.primitiveBuiltin` names
builtins that lower as primitive applications against the profile's
signature. Its default selects none, so every existing profile lowers
builtins as before, and `STRING` stays `unsupportedBuiltin` there.
`Strings.Checked.lowerState` selects only `STRING`. It lowers to the nullary
external `stringSet` at the builtin binding, and `Strings.external r`
interprets it as `SetData.strings r`. A caller cannot redeclare `STRING`: the
resolver reports a conflicting name, and SANY rejects it too.
[Profile](../../Silmaril/Logic/Temporal/TLA/DataElab/Strings/Defs.lean) ·
[Bridge](../../Silmaril/Logic/Temporal/TLA/DataElab/Strings/Thms.lean)

`Strings.Checked.literal r` admits a definition when its lowered body is a
single string literal and every decoded character is in `r`. Otherwise it
reports `notLiteral` or the first `outsideRepertoire` position and character.
An admitted `Literal` records its lowered term and the admission. Its bridge
theorems state that for any fixed policies and valuation the term evaluates
to `Value.string value` (`Literal.eval_eq`) and is a member of
`STRING = Seq(Char)` (`Literal.eval_mem`).

## Pinned SANY and TLC

The comparison uses TLA+ revision `bc1b506bdcad80bb518bf3776a9161c34ff0fc4c`.
Pinned TLC represents a string as a separate `StringValue` kind, not as a
function, and its `STRING` contains every Java string. So the tools agree on
decoded literals, string equality and in-repertoire membership. They differ
where §16.1.10's tuple representation or the choice of repertoire matters.
[TLC `StringValue`](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tlc2/value/impl/StringValue.java) ·
[TLC Sequences overrides](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tlc2/module/Sequences.java)

| Probe | Lean, book ASCII repertoire | Pinned SANY and TLC |
| --- | --- | --- |
| `"a\"b\\c\td\ne\ff\rg" \in STRING`, `"" \in STRING` | TRUE | TRUE |
| Decoded escaped literal | 13 characters, admitted | `Len` is 13 |
| `"x<tab>y" = "x\ty"`, `"ab" /= "a\tb"`, `"Ab" /= "ab"`, `"\"" /= "\\"`, escaped `/= ""` | TRUE | TRUE |
| `[ab \|-> 1].ab = [ab \|-> 1]["ab"]` | Same key term | TRUE |
| `"\q"`, `"\b"`, `"\'"`, `"\u0041"`, raw line break | Lexical error | Parse error |
| `STRING == {}` | Conflicting name | Built-in, cannot be redefined |
| `"Hi!" \in STRING`, `"é" \in STRING` | FALSE: `!` and `é` are outside the repertoire. Admission reports positions 2 and 0. | TRUE |
| `"" = << >>`, `<< >> \in STRING` | TRUE: a string is a tuple. | Error: a string compared with or tested against a non-string |
| `"ab" /= <<1, 2>>` | TRUE: characters are not integers. | Error: string compared with a non-string |
| `"abc"[1]`, `DOMAIN "abc"`, `Head("ab")` | Not in the fixture. | Error: a string is not a function or sequence |

TLC's `Len`, `\o` and `SubSeq` accept strings, but its `Head` does not.
Pinned SANY decodes the UTF-8 fixture, so TLC's `Len("é")` is 1. The two
repertoire rows are FALSE in Lean and TRUE in TLC. That is expected: the book
leaves `Char` open and TLC's is wider. A wider repertoire list matches TLC
there. The representation rows are values in Lean and errors in TLC.

## Verification

```sh
python3 -I scripts/tla-strings/check.py
python3 -I scripts/tla-strings/check.py --reference
```

The Lean test module parses and resolves the fixture, admits the escaped,
empty, spaced and raw-tab literals, and checks the rejection controls above.
It quotes the lowered terms, proves the membership, equality, repertoire and
representation values for arbitrary fixed policies and valuations, and audits
the transitive axioms of these and the public laws. The optional Java check
builds SANY and TLC from the pinned archive. It runs SANY on the fixture and
the rejected sources, and TLC on the agreed invariants, the lengths and the
differences in the table.
[Source fixture](../../Silmaril/Logic/Temporal/TLA/DataElab/Strings/Fixtures/StringsSource.tla) ·
[Lean equations and audit](../../Silmaril/Logic/Temporal/TLA/DataElab/Strings/Tests.lean) ·
[Oracle](../../scripts/tla-strings/check.py)

## Integration contract and open work

- Literals stay `Term.string`, and `Value.string` stays the encoding. A
  consumer that needs `STRING` uses the `Strings` profile, or adds
  `primitiveBuiltin` and a `stringId` signature entry to its own profile.
  It must interpret `stringId` as `SetData.strings r` for its chosen
  repertoire for the bridge theorems to apply.
- Sequence operators on strings are separate work: `\o`, `SubSeq`, `Len`,
  `Append`, `Head`, `Tail` and `SelectSeq` on string operands, and `Seq` in
  the same profile. The data laws already give `Len`. The mixed Sequences
  profile does not admit `STRING`.
- A literal is admitted only as a whole definition body. Admission of literals
  nested in larger expressions is open.

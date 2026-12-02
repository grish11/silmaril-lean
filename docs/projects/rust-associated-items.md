# Opt-in ordered associated items

One bounded `RS-AST-01` prerequisite, not an AST-family promotion. The
unchanged [#6113 pins](rust-syntax-coverage.md) apply: [Rust Reference:
associated items](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/associated-items.md), Rust 1.85.0 / Edition 2024,
stable [`proc_macro`](https://doc.rust-lang.org/1.85.0/proc_macro/),
[`syn` 2.0.98](https://docs.rs/syn/2.0.98/syn/enum.TraitItem.html), and
[`proc-macro2` 1.0.107](https://docs.rs/proc-macro2/1.0.107/proc_macro2/).

- `Grammar.parseOrderedAssociatedItemPrefix` accepts one decorated trait,
  positive trait impl or inherent impl using the **existing** header and
  disambiguation rules, then returns the untouched sibling suffix. It does
  not accept arbitrary free items or a file/module container. The normal
  item and file entries still parse function-only associated bodies.
- The ordered mode admits existing associated functions, plus unraw
  `type IDENT ;` in a trait and `type IDENT = Ty ;` in a trait impl. The RHS
  uses the exact existing type parser profile. The type member records
  the keyword, identifier, `=` when present, type AST, and semicolon. Its
  span runs from `type` through `;`; decoration is separate. Outer attrs
  attach to the next member, and inner attrs occur only at the beginning
  of the body. Associated type visibility is rejected; existing function
  visibility handling is unchanged. Inherent impls do not admit type members.
- In all three contexts, the same item macro parser accepts a supported
  simple path, `!`, and a physical group of opaque tokens. Parentheses and
  brackets require a following `;`; braces leave their following sibling
  untouched, and a standalone `;` there is not a body member. The node
  preserves the path/join punctuation, bang, delimiter spans, grouped
  children and optional semicolon. Visibility is rejected. Unraw `fn` and
  `type` commit to their existing productions; malformed forms do not
  fall back to macro parsing. Macro definitions are not admitted.
- `parseOrderedAssociatedBodyPrefix` takes an explicit `AssociatedItemMode`
  for a brace group. `parseAssociatedMemberPrefix` handles one member after
  outer attrs have been gathered. These reuse the existing attribute
  sequence policy with the closing brace start as child EOF and one step
  per attribute or member plus a final empty step. No new recursion-budget
  policy or change to function-local parsing.
- `OrderedAssociatedBody.members` is a single source-ordered list of
  `Decorated AssociatedItem`, with constructors for functions, types and
  macro invocations.
  `functionsOnly` projects the existing `AssociatedBody` without reordering.
  The item entry returns the existing header carrier with that projection
  alongside the complete members. It does not turn the projection into a
  proof that the default parser accepts the mixed source. No existing
  positional carrier, `Item` constructor or legacy API signature changes.
  Exhaustive matches on the opt-in `AssociatedItem` and `AssociatedItemMode`
  need the macro and inherent-context cases. The independent member rule's
  function constructor now states the committed `fn` head explicitly.

`Grammar/AssociatedItem/Thms.lean` states exact member and brace-body
correspondence. The independent rules match context, punctuation, attributes,
order, fuel and suffix. They use the independent bare-macro relation and
item-terminator rules; existing visibility, identifier, attribute, type and
function prefixes are delegates. They do not specify all Rust head,
resolution, type-checking or expansion behavior. The opt-in head adapter is
exercised by exact mixed-source fixtures and legacy function projections.

Run `python3 docs/projects/rust-associated-items-probe.py` with Rust 1.85.0 and
cached exact Cargo dependencies. It measures root parse, `-Zno-analysis`,
and stable metadata separately and probes live token and pinned `syn` shapes.
Trait type defaults and inherent associated types pass the earlier two
observations but fail metadata with E0658. A declaration without a definition
in a trait impl, and written visibility on a trait type, pass root parse but
fail the later observations. Stable GATs and associated type bounds are also
outside this slice. The three macro delimiters pass stable metadata in
supported contexts with defined macros. Missing paren/bracket semicolons or
an extra semicolon after braces fail already at root parse; macro resolution
and expansion are not part of the Lean node. Consts, receivers, new header
forms, local item dispatch, and compiler parity remain excluded.

Lean: `lake build --wfail +Silmaril.Languages.Rust.Frontend.AssociatedItemChecks`.

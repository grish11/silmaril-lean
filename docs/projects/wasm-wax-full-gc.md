# Wax full lowering: the gc lane

This lane covers garbage-collected data in the typing (T6) and lowering (T8) tracks of
[the full Wax lowering](wasm-wax-full-lowering.md):
- typed references and `null`;
- structs and arrays;
- reference casts and tests;
- `i31` and the `any`/`extern` conversions;
- reference equality;
- subtyping.

The reference is `ocsigen/wax` at commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047` (release
`v0.3.0`).

| Module | Contents | Upstream |
| --- | --- | --- |
| `Full.Elab.GC.Types.Defs` | `TypeTable` (declared types with their recursion groups), iso-recursive `equiv`, `declSub`, `heapSub`/`refSub`/`valSub`, `topHeap`, struct/array lookups, `structByFields` | `types.ml` `heap_subtype`/`val_subtype`, `typing.ml` `top_heap_type`, `infer_struct_by_fields` |
| `Full.Elab.GC.Types.Thms` | Reflexivity of every relation, nullable widening, `exact x <: x`, transitivity on the abstract hierarchy | — |
| `Full.Elab.GC.Defs` | The lane: `elab?`, `elabChecked?`, `checkSub`, and the hooks `signedCastRef?` and `refEq?` | `typing.ml` `subtype`, `cast`, `signed_cast`, `type_cast`, `type_aggregate_access`, `check_instruction`, `type_arith` (reference arms) |
| `Full.Compile.Lower.GC.Defs` | `lower?`, `lowerSignedCast?`, `refEq?` | `to_wasm.ml` `instruction` |
| `Full.Compile.Lower.GC.Thms` | Lossless immediates (`refType` injective under an injective remap); every reference cast lowers; a cast within `any` is one `ref.cast`; boxing; `ref.eq` | — |
| `Full.Compile.Lower.GC.Tests` | 40 functions matching the reference WAT instruction for instruction. 22 rejections, each one the reference compiler also rejects. The 3 unimplemented constructs are reported. Iso-recursive equality and declared-subtyping checks. | — |

## Interface

The lane is open-recursive. It takes the dispatcher as a callback (`Recur`, `LRecur`), so
it imports neither `Elab.Body` nor `Lower.Body`, and the dispatcher can call it.
`elab?` and `lower?` are monadic. A cast to an alias is claimed only when the alias
resolves to a reference type. When they answer `none`, they have not touched the
state, and the instruction goes on to the next lane.

```lean
-- Elab.GC
structure GCEnv where types : TypeTable; customDescriptors : Bool
abbrev Recur := Instr Loc → ElabM TypedInstr
def elab?          : GCEnv → Recur → Instr Loc → ElabM (Option TypedInstr)
def elabChecked?   : GCEnv → Recur → IValType → Instr Loc → Option (ElabM TypedInstr)
def checkSub       : GCEnv → Loc → Cell → IValType → ElabM Unit
def signedCastRef? : GCEnv → Loc → Cell → NumType → ElabM (Option Cell)
def refEq?         : GCEnv → Loc → Cell → Cell → ElabM (Option Cell)
-- Lower.GC (generic in the lowering monad: it reads `Typing`, it throws `String`)
def lower?           : LRecur m → TypedInstr → m (Option (List TInstr))
def lowerSignedCast? : LRecur m → TypedInstr → Option (m (List TInstr))
def refEq?           : BinOp → ValType → List TInstr → List TInstr → Option (List TInstr)
```

Wiring into the shared dispatcher (owned by the dispatcher track; not done here):
1. `ModuleEnv` carries the `TypeTable`. The module lane fills it, with aliases and
   `..` splices expanded.
2. `Env.check` delegates the reference arm to `valSub`, or calls `checkSub`. The
   current arm compares `ValType`s with `==`, which includes the source location of
   type names. As a result, the same named reference written in two places does not
   compare equal.
3. `elabInstr` tries `elab?` before its fallback. The binding, assignment, result
   and argument positions try `elabChecked?` first, so a construction there can omit
   its type name.
4. The numeric lane calls `refEq?` for `==`/`!=`, and `signedCastRef?` for signed
   casts.
5. `Lower.Body` calls `lower?`, `lowerSignedCast?` and `refEq?`.

`brOnNull`/`brOnNonNull` belong to the control lane. This lane does not touch them.

## Status

| Construct | Status |
| --- | --- |
| `null`, `e!`, `e is r`, `e as r` (also through an alias), `(e : t)` | done |
| `i32`/`i64 as &i31`, `as &extern`; `r as i32_s/u`, `i64_s/u` | done |
| `any.convert_extern`, `extern.convert_any`, and the casts through them | done |
| `{t \| …}` (name written, or inferred from the field set, or from the expected type), punned fields, `{t \| ..}` | done |
| `[t \| v; n]`, `[t \| ..; n]`, `[t \| e, …]`, `a[i]`, `a[i] = v`, `s.f`, `s.f = v`, packed reads under a signed cast | done |
| `==`/`!=` on references | done (hook) |
| subtyping: abstract hierarchy, declared supertypes, iso-recursive equivalence, `exact` | done |
| `br_on_cast`, `br_on_cast_fail` | open: needs the control lane's label typing |
| custom descriptors: `castDesc`, `structDesc`, `structDefaultDesc`, `.descriptor`, `br_on_cast_desc_eq*` | open, reported |
| casts to an inline function type `&fn(…)` | open, reported: needs a type synthesized by the module lane |
| continuation ascriptions `e as &k` | open, reported: handlers lane |
| `[t \| seg @ off; n]`, string literals | open, reported: need the module lane's segment tables |
| array methods `length()`, `fill`, `copy`, `init_*` | open: calls-lane syntax |
| `tab[i]` on a table | memory lane |

### Differences from upstream

These are deliberate:
- **The first error aborts**, as in the other lanes. Upstream records the error and
  keeps typing.
- **Declared types are compared by name.** Upstream interns recursion groups and
  compares ids. `TypeTable.equiv` decides the same equality: same position, groups
  of the same length, members equal with in-group references compared by position.
  The tests check that `{x: i32}` declared twice is one type, as upstream accepts.

### Upstream behaviour kept as is

- **An explicit upcast is still lowered.** `p as &any` emits `ref.cast (ref any)`,
  even though `p` is already an `any`. Plain subsumption emits nothing.
- **Asymmetric merge in `a == null`.** Upstream merges the two operand cells at the
  right operand's type. So `a == null` compares against `ref.null none`, not
  `ref.null` of `a`'s type. The lowering reproduces the reference bytes.

## Evidence

```sh
tests/wax-full/gc/golden.sh path/to/wax-linux-x86_64 path/to/SHA256SUMS   # checks the release digest
lake build --wfail Silmaril.Wasm.Wax.Full.Elab.GC.Types.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Lower.GC.Thms Silmaril.Wasm.Wax.Full.Compile.Lower.GC.Tests
```

What these do:
- `golden.sh` recompiles `tests/wax-full/gc/gc.wax` and diffs the result against
  `gc.wat`.
- `unfold.py` prints the unfolded instruction lines that the tests compare against.

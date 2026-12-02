# Python module-entry source profile

The source checker reads the actual module scope analysis and retains a
typed global reference for each read and write. Readers and assignment
targets carry their name and exact access, including an explicit
`global` declaration. An uninitialized name read still carries its key so
the runtime can give the defined lookup outcome.

The plan contains single-name assignments and assertions in source order.
Operands include signed integers, booleans, global reads, addition, floor
division and a single equality comparison. Bare `global` and `pass`
provide the corresponding scope and statement evidence. The plan supplies
operations to the module runtime, which gives the initialized store and
execution outcomes.
[Definitions and translation laws](../../Silmaril/Languages/Python/Compile/ModuleEntry/Thms.lean)

A list or tuple of signed integer literals can be indexed by a signed
integer literal. The checker adjusts a negative index once by the
sequence length and lowers a successful lookup to an integer operand.
All elements must be integer literals. Out-of-bounds indices, slices,
and dynamic receivers or indices are outside the profile.

Module `if` statements admit Boolean and signed integer literal guards.
Both arms must consist of single-name assignments, message-free assertions
and `pass`, with every operand checked by the scalar profile. Scope analysis
visits the entire statement before this check. Declarations, nested scopes,
and other statement forms in either arm prevent elision.

The translation certifies the decoded truth value and both arms, and emits
the selected actions in source order before the remaining module.
Literal Boolean assertions in an arm lower to the equivalent integer truth
tests. Both runners use their existing transitions, preserving writes before
a failing assertion or lookup and skipping later statements on failure.

Scalar conditional expressions accept the same literal guards. The checker
validates both operands in the analyzed module scope and emits only the
selected operand. A selected Boolean literal uses the existing Boolean
result of equality with `True`. The resulting value retains its Boolean
type in ordinary and seeded execution. Other operands keep their existing
value and failure semantics. The unselected operand performs no lookup.

The scalar checker folds single equality and inequality comparisons over
closed list and tuple expressions. Leaves are flat sequences of exact
Boolean or signed integer literals. A concatenation must join sequences
of the same kind and its certificate retains their element order. Both
sides of the comparison require certificates, including when their
kinds or lengths differ. Equality compares sequence kind, length and
corresponding values, including Boolean and integer equality at zero and
one. Tuple membership keeps the flat literal profile. The result is an
exact Boolean with no runtime sequence value or allocation.

A message-free assertion can compare `len(sequence)` for equality or
inequality against a checked scalar operand. The sequence uses the closed
list or tuple certificate above. Its elements and intermediate objects
have no runtime uses outside the call. The plan retains the checked global
read of `len` and the exact length. The ordinary namespace reports a missing
`len` or an unsupported function receiver, or raises a defined error for
a noncallable scalar. Seeded execution resolves the current module-first
binding and uses the certified length only with the exact stock `len`
descriptor. It records the call result before checking the right operand.
This path uses the existing explicit seed that already supplies `len`.

Run the CPython 3.13.5 controls and the fixed original inputs with
`python3.13 -I scripts/check-python-sequence-length.py --upstream /path/to/pinned/rigorous`.

The function-aware module checker also accepts tuple or list unpacking
from closed tuple and list displays. Each level must match its target
arity. The leaves are exact signed integers, Booleans or None assigned
to checked module names. The plan uses the existing scalar stores in
left-to-right target order, including repeated names. The intermediate
displays have no escaping references.

Flat tuple or list targets made up of module names can also unpack a
checked RHS in a module or its protected suite. The runner evaluates the
RHS once and checks the reached exact tuple or live list's arity before
storing any name. The left-to-right stores preserve references to list
children and allow repeated names. Too few or too many items raise the
stock `ValueError`, and supported non-iterable primitives raise the
stock `TypeError`. Reached RHS effects survive either failure and are
visible to the handler and cleanup. Starred targets, dynamic nested
targets and arbitrary iterator protocols remain outside this slice.

Unchanged `testassign5.py`, `testassign6.py` and `testassign7.py`
complete with their exception classes supplied explicitly as module
globals or builtin bindings. All four fixed profiles reach the unbound
handler class after unpacking fails. Run the CPython 3.13.5 comparison
and the ordinary/Finite controls with
`python3.13 -I scripts/check-python-sequence-unpack.py --upstream /path/to/pinned/rigorous`.

A message-free assertion can combine checked comparisons with `and`.
Each term uses the existing scalar or call assertion. The first false
term or reached error ends the assertion and skips the rest. The same
sequence is available in checked protected suites, with their existing
dispatch and cleanup rules. Live dictionary lookups and named calls
retain effects reached before the short circuit or error.

Unchanged `testassign2.py`, `testassign3.py` and `testassign4.py` now
complete in ordinary execution and all three fixed seeded profiles.
The first two lines of `testdicts1.py` exercise the indexed-read
conjunction. Run the CPython 3.13.5 comparison and the ordinary/Finite controls with
`python3.13 -I scripts/check-python-unpack-conjunction.py --upstream /path/to/pinned/rigorous`.

The same integer-result assertion path accepts `ord` with one positional
text literal containing exactly one Unicode code point. The checker
certifies the code point, including surrogate code points, before lowering.
The independent `legacyOrdSeed` supplies the stock descriptor. The live
module-first lookup precedes comparison against the right operand. A scalar
mask raises the defined noncallable error and a different callable falls
outside the profile. The call receipt records the integer result before a
right-operand failure, and both heaps keep their incoming contents.
Text arguments of other lengths fail the source check. Run the unchanged
`testord.py` and CPython 3.13.5 controls with
`python3.13 -I scripts/check-python-ordinal.py --upstream /path/to/pinned/rigorous`.

The positional argument checker can emit exact literals for closed signed
integer bit operations and single numeric comparisons. The integer profile
accepts unary sign and complement, bitwise AND, OR and XOR, and nonnegative
shifts. Left shift counts up to 4096 bound compile-time growth. Integer
power accepts a nonnegative integer exponent when the exponent times the
base's magnitude bit length, with a minimum bit length of one, is at most
4096. It emits the exact integer, including `0**0 == 1`. Closed guards
reuse this power check. Comparisons
accept exact Boolean literals and closed integer operands and retain the
Boolean result tag. Each operand is checked in full before a result is emitted.

Both runners receive the same literal argument and use their existing
call preparation and delivery. Lookup stays live and module-first. A missing
callee stops before reading arguments, while a noncallable binding is tested
after preparing the arguments. Seeded receipts come from the reached call
path and retain the existing error and result tags. Run the unchanged
`bool-compare.py` and `bitwise_test.py` with the CPython 3.13.5 controls using
`python3.13 -I scripts/check-python-numeric-arguments.py --upstream /path/to/pinned/rigorous`.

The integer-power replay exercises the first five statements of the pinned
`test_pow.py`. The original still stops at `2**-2` on line 6, whose result
is the float `0.25` in CPython 3.13.5. Floating-point power and reached true
division stay outside this integer check. Run
`python3.13 -I scripts/check-python-integer-power.py --upstream /path/to/pinned/rigorous`.

The Python Core operation `Binary64.trueDivide` takes two integers and returns
an exact finite binary64 value or a typed `ZeroDivisionError` or `OverflowError`.
It rounds the exact quotient magnitude once to nearest, ties to even. A
separate sign preserves negative zero, including after underflow. Overflow
starts at the midpoint between maximum finite and the virtual value
`2^1024`. The rule matches the arithmetic contract of CPython 3.13.5
[`long_true_divide`](https://github.com/python/cpython/blob/v3.13.5/Objects/longobject.c#L4493-L4588).

The module call path checks closed integer operands in a positional
division argument and evaluates the quotient after resolving the live callee.
Each runner carries a finite binary64 value, preserving the exact bits in
returned bindings and seeded receipts. The seeded path enters a same-run
published function with a single finite float through the ordinary binder.
Reached arithmetic errors leave the earlier bindings, heaps and receipts
intact. An argument that raises before call entry produces no outer receipt.
Integer-only closure equality and arithmetic report a profile fault if
reached with a finite float.

The AST emitter reads decimal float tokens from the original source, keeping
the integer coefficient and power of ten. The checker evaluates their exact
rational magnitude and rounds once to nearest, ties to even. The coefficient
binary logarithm and the absolute decimal exponent are bounded by 4096
before exponentiation. A single unary sign is allowed on a positional
literal. Literal conversion preserves signed zero and admits only finite results.

The live seeded equality helper compares finite float/float and int/float
pairs by their exact numeric values. Distinct zero encodings compare equal.
Mixed comparison embeds the integer exactly in the rationals. A failed
comparison retains the two original tags and encodings in its assertion
payload and receipt. Other descriptors keep their own call rules.

Mixed addition in a positional operand accepts one checked closed integer
and one signed finite decimal literal in either order. After live callee
lookup, the runner first rounds the integer to binary64, ties to even.
Integer conversion overflow raises `OverflowError`. The exact dyadic sum
of the converted operands is then rounded once.

Float–float addition in a positional operand accepts two signed decimal
literals whose checked conversions produce finite binary64 operands. The
compiler preserves their source order. Both runners defer the exact dyadic
sum until argument preparation and round it once to nearest, ties to even.
Exact cancellation and opposite zero signs produce positive zero. The sum
of two negative zeros is negative zero, and a sum on the subnormal grid
retains its magnitude bits and sign. At the overflow midpoint or beyond,
CPython produces an infinity. Both runners explicitly stop outside the
finite profile at that operand. A decimal literal conversion that produces
infinity fails checking. Both addition paths use the existing ordered call
preparation and seeded receipt delivery.

Subtraction checks two closed integer expressions with exact unbounded
integer arithmetic. A positional subtraction with a finite decimal
literal on at least one side keeps the source operand order and defers
evaluation until argument preparation. The runner first rounds the
integer operand, if present, to binary64. It then negates the right
operand's exact dyadic value, flips its sign bit for the zero rule, and
rounds the sum once. In particular, `-0.0 - 0` yields negative zero and
`-0.0 - -0.0` yields positive zero. Integer conversion failure raises
`OverflowError`. A finite-operand difference that rounds to infinity
stops at the operand outside the runtime profile. Nonfinite literals
and nonnumeric pairs remain outside the checked source profile.

Multiplication checks closed integer products exactly. The floating path
shares the ordered operand check and integer coercion with subtraction.
It multiplies the resulting exact dyadic values and rounds the product
once to nearest, ties to even. The exclusive-or of the input signs
supplies the result sign, including exact zero and underflow to zero.
Subnormal results use the same rounding rule. Integer conversion
overflow raises `OverflowError`, including when the other operand is
zero. A finite-operand product that rounds to infinity stops outside
the runtime profile. The source profile covers numeric operands.

True division with at least one checked finite decimal literal uses the
same ordered operand witness. The runner converts the integer operand,
if present, before checking the divisor. Thus a value beyond the integer
conversion limit raises `OverflowError` even with a zero float divisor.
After conversion, either zero sign as divisor raises `ZeroDivisionError`.
For a nonzero divisor the runner rounds the exact dyadic ratio once,
ties to even, using the exclusive-or of the operand signs. That sign
also applies to exact zero and underflow to zero. A ratio that rounds to
infinity stops outside the finite runtime profile. Integer–integer true
division uses its exact integer ratio and raises its defined overflow
error when rounding reaches infinity.

Positional floor division and modulo accept two closed integer expressions
from the same integer checker. After live callee lookup, both runners
evaluate the deferred operation as they prepare arguments left to right.
A zero divisor raises `ZeroDivisionError` before call entry. For a nonzero
divisor, the quotient and remainder satisfy `numerator = divisor * quotient + remainder`.
For a positive divisor the remainder lies in `[0, divisor)`. For a negative
divisor it lies in `(divisor, 0]`. These intervals uniquely determine the
floor quotient and the remainder for either numerator sign.

Positional floor division and modulo with one or two finite decimal literals
follow [CPython 3.13.5's float arithmetic](https://github.com/python/cpython/blob/v3.13.5/Objects/floatobject.c).
The runner converts a mixed integer to binary64 before checking for a zero
divisor. Conversion overflow and a zero divisor raise their defined errors.
The finite kernel obtains the truncating remainder and checks that its
binary64 encoding decodes to the exact value. It rounds the remainder's
sign correction once or gives a zero remainder the divisor's sign.
For floor division it rounds the subtraction of the raw remainder, the
division by the divisor, and the correction by one when selected.
The quotient snap uses a binary64 subtraction and a strict half comparison.
A zero input to the snap takes the sign of the original quotient.
The snap checks exact representability of its integral floor. A nonfinite
quotient step stops outside the finite runtime profile. Modulo evaluates
its remainder independently, including when floor division would overflow.

Line 28 of `test_int_float_primitives.py`, `___assertEqual(5 / 2, 2.5)`,
completes in isolation in both helper placements. Ordinary and empty-seeded
execution report the missing helper. The closed integer checker also lowers
the exact sum in line 1, `___assertEqual(4 + 2, 6)`, to an integer call
operand. Lines 1, 3 and 5 complete in isolation in both helper placements.
All 53 unchanged lines complete with `legacyNumericIsinstanceSeed`
in both helper placements. It installs the stock `float` class in the
builtin table and the Boolean assertion helper in the selected placement.
All 24 probes record exact Boolean `True` before the outer helper's
`None` receipt. The mixed and float–float sums, differences, and products
supply finite binary64 `6.0`, `2.0`, and `8.0` respectively. The four
true-division pairs supply binary64 `2.5`. Floor division and modulo
supply integer `2` and `1` for the integer pairs and binary64 `2.0` and
`1.0` for the float-containing pairs. Each placement records 72 receipts.
Instance dispatch uses the live module-first
descriptors. A saved class alias still works after rebinding `float`, and an `int` or `bool`
mask yields exact `False` before the assertion fails. The checked pairs use
exact Boolean, integer and finite float values against stock `bool`,
`int` and `float` classes. Class tuples, arbitrary subclasses, nonclass
arguments and calling `float` as a constructor are outside this profile.

Ordinary and empty-seeded runs stop at the missing equality helper on
line 1. The fixed stock profiles reach the missing Boolean assertion
helper on line 2. Supplying that helper and only the integer and Boolean
classes leaves the `float` lookup on line 4 undefined. The compiler
admits the entire file.
Run the binary64 arithmetic differential with
`python3.13 -I scripts/check-python-mixed-finite-addition.py --upstream /path/to/pinned/rigorous`.
Run the equality and positional arithmetic differential with
`python3.13 -I scripts/check-python-finite-numeric-equality.py --upstream /path/to/pinned/rigorous`.
Run the transport differential with
`python3.13 -I scripts/check-python-division-call-transport.py --upstream /path/to/pinned/rigorous`.
Negative exponent power uses CPython's separate floating power path, which
includes platform libm behavior. Run the quotient differential with
`python3.13 -I scripts/check-python-integer-true-division.py --upstream /path/to/pinned/rigorous`.

A bound `get` on a nonescaping dictionary display can use the checked
scalar operand path. The entire display, key and positional default must
be literals in the integer, Boolean or None profile. The checker validates
all entries and the explicit default even when a key matches. Lookup uses
the last equal key, including Python's shared Boolean and integer key
equality. A miss returns the exact default or None when omitted. The
existing scalar runners deliver the selected value to assignments and
assertions. The three unchanged assertions in `testdicts2.py` complete in
ordinary and seeded execution with no call receipts. Dictionary bindings,
unpacking, and dynamic keys and defaults are outside this profile.
Run the pinned differential with
`python3.13 -I scripts/check-python-literal-dictionary-get.py --upstream /path/to/pinned/rigorous`.

The function-aware runners also bind exact dictionary displays. Entries
use literal integers, Booleans, None or text. Construction follows display
order and replaces an equal key's value while retaining the first key's
tag and position. Every display, including an empty one, allocates a fresh
handle. Aliasing copies the handle and rebinding preserves the old object
for aliases. The shared heap validates each handle and supplies the live
entries for lookup and truth.

A message-free direct equality assertion at module entry compares two live
exact dictionaries after evaluating both operands from left to right. A
display, stock copy call, or tracked dictionary name identifies the
comparison site. The native equality rule ignores insertion order and
uses exact Python key and value equivalence, including Boolean and integer
equivalence. Reached allocations and call effects survive a false
comparison or a later operand failure.

The seeded module runner can pass an explicitly supplied, already allocated
frame builtins dictionary to stock `exec` via `runWithFrameBuiltins`. The
call carries the same handle through argument evaluation and heap updates
independently of the module's mutable `__builtins__` entry. The native
inserts that reference into an explicit globals dictionary only when its
own builtins entry is absent. An existing `None` or represented dictionary
takes precedence. The insertion happens before checking the source.

The parser checks the whole ASCII suite before executing any assignment or
class declaration. It accepts blank lines, `pass`, unindented single-name
assignments from decimals or names, one-line `class Name: pass` declarations,
and assertions comparing a linked class's `__module__` with a simple quoted
ASCII string. Class declarations read the stock builder from the captured
fallback and use `Class.build`. The implicit module name uses the explicit
globals dictionary first and then its fallback. A declaration allocates one
class and publishes its reference in the same dictionary in statement order.
Indexed reads return that live class reference. Defined errors and profile
faults retain the reached heap, including previous publications and builtin
insertion. Ordinary and Finite agree on the native result and heap.

The supplemental replay supplies a live represented builtin dictionary
with the stock class builder and builtin module name. It completes unchanged
`testclasses4.py`. Cross-frame builtin capture for arbitrary function
invocations, general class suites and assertions, custom builtin mappings
and class builders, and general operations on class-valued dictionaries
remain outside the profile.

## Function bindings and calls

The function plan keeps the source order of top-level assignments,
definitions and calls. A definition carries its analyzed child path,
fixed positional destinations and lowered body. Each call reads the
function by its module name and supplies ordered positional operands. The
result can be assigned to a name, discarded or tested by a message-free
assertion.

An implicit or declared global read in a function body retains its module
name. This supplies lookup in the namespace at call time, including writes
between a definition and call. Local references continue to use bounded
frame slots. The regression verifies both kinds of lookup.

An ordinary function body can assign a declared global name from a checked
operand. The scope witness selects the module namespace before execution.
The executor evaluates the RHS, then records the module write without
allocating a cell or changing frame slots. Later reads, nested calls and
returned closures use the same module binding, with the original builtin
namespace as fallback. The ordinary and Finite transition and prefix
theorems carry the same writes. Module delivery applies the reached writes
on success, Python exceptions, and profile faults. It publishes a
successful call's result binding after the writes from its body.

The unchanged `testfuncfinally1.py` completes in all fixed profiles. Its
module handler and cleanup use the binding reached by the function call.
The unchanged `nesting-plus-free-ref-to-global.py` completes in both legacy
helper placements and stops at the missing `___assertEqual` in ordinary and
empty-seeded profiles after the two factory writes. Function-local try
writes, global deletion, and cross-module function namespaces remain
outside this slice.

A dictionary display assigned to a module name can use checked expressions,
including calls, for its keys and values. Each key is evaluated before its
value, and the next entry uses the state reached by both. Construction
checks the prepared keys after the last expression succeeds. It uses the
stock ordered insertion rule, which preserves the first equal key and its
position while replacing its value. A failing expression or hashability
check retains prior effects and leaves the assignment's destination
unpublished. Computed displays cover up to fifteen explicit pairs of stock
atoms. Larger computed displays can interleave insertion with expression
evaluation in CPython 3.13.5. Dictionary unpacking and general hash or
equality dispatch remain outside this profile.

The pinned equality helper compares live keys or items views with exact
sets using the same set member equality in either operand order. It reads
the view after both operands have been evaluated and retains the original
operand handles on mismatch. The unchanged `dict-keys-effects.py` completes
in both legacy helper placements. The ordinary and empty-seeded profiles
construct its dictionary and then reach the missing `___assertEqual`.
Run the differential with
`python3.13 -I scripts/check-python-declared-global-writes.py --upstream /path/to/pinned/rigorous`.
[Function plan](../../Silmaril/Languages/Python/Compile/ModuleEntry/Functions/Thms.lean)

```sh
make check CHECK_TARGETS=+Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Thms
```

The module function runner links the selected bodies and publishes them in
the shared Core namespace, in source order. A positional call reads its
callable and its literal or name arguments through that namespace.
Positional arguments at a module call site may also be direct named calls
with literal or name operands. The ordinary runner saves the outer
callable in a frame local, evaluates each argument once from left to right
into separate locals, then invokes the saved callable. The result updates
the selected binding only on successful completion. The runner gives the
labelled invocation trace and a residual state that can be resumed with
further fuel. Its prefix composition theorem agrees with
a run using the combined fuel.

Inside a checked ordinary function, a named call used as a statement may
supply linked positional operands. The executor reads the live callee
first, prepares arguments once from left to right, and discards the return
value before continuing the body. Errors propagate with the reached heap.
The seeded runner uses the same body executor for a published function
invoked through its existing selector. The metadata collectors follow
callee and argument emission order for their checked operand subset.

A supplemental seed can supply the exact stock `object` class. The
callee is resolved from the live namespace. A zero-argument call allocates
a fresh witness in the closure heap, and copying the instance retains the
same reference. For a name receiver in a linked ordinary function,
`receiver.__class__` reads the current value and returns the stock class
when the reached heap verifies that reference. This ordinary operand
also runs through the Finite executor and through the seeded runner's
existing published-call path. Other receivers are outside this attribute
profile.

The existing seeded equality helper can be resolved inside a linked
function. Its projected callable reads from the live module-first
namespace and uses the ordinary executor's argument preparation.
The same checked equality rule covers exact integers and the exact stock
`object` class pair. An integer mismatch retains the ordered pair in the
assertion payload. The enclosing published call settles its own receipt.
Fixed seed entries are unchanged.

A linked positional argument can prepare a call through a live name.
The executor saves the outer callee before visiting its operands. Each
prepared call saves its own callee, then evaluates named arguments, text
literals, and nullary named calls from left to right. The exact stock
`object()` call allocates a fresh instance on the shared heap. Each later
operand and the enclosing dispatch receive that heap, including when a
read, profile check, or call fails. Native calls used as operands do not
publish separate receipts. The ordinary and Finite executions agree on
each step, including the reached heap. A supplemental `type` descriptor
returns the stock `object` class for a live exact instance and can be
resolved through an alias. Operand calls that require entering a Python
frame are outside this profile.

Linked `left != right` for two names reads the operands left to right.
After both reads succeed, the executor checks that the reached heap contains
both exact stock-object witnesses and compares their references. The same
witness yields false and distinct allocations yield true. Other operand
pairs are outside this comparison profile.

The linked pinned `___assertTrue` descriptor accepts an exact Boolean.
False raises an assertion with the Boolean as its payload. The descriptor
is resolved from the live namespace, so a saved helper remains usable
after its original binding is shadowed. With supplemental stock `object`
and `type` and either pinned equality and truth helper placement, the
byte-exact `test_object_class.py` prefix through line 8 completes.
The linked pinned `___assertFalse` descriptor uses the same checked Boolean
rule with the opposite expected value. A true operand raises with the
Boolean payload `True`. A supplemental stock `hasattr` descriptor validates
the exact object's reference in the reached heap. It recognizes
`__class__`, the absent `__dict__`, and missing text names that lack the
double-underscore prefix. Other double-underscore names and nonstock
receivers with text names are outside the profile. An exact integer attribute name raises a type error
after argument preparation and before any receiver query.

With stock `hasattr` and the pinned false helper also supplied, the prefix
through line 9 completes in both runners and CPython 3.13.5.

A linked `try` with handlers and optional `else` supports bounded
same-frame suites of slot writes, checked attribute stores, assertions,
passes, and bare raises. Each successful write updates the current frame or its
heap cell before the next action. A Python error selects a handler using
that reached environment. A selected suite receives the saved error
for bare re-raise, and its completion leaves the handler list. Normal
protected completion enters `else` directly. Profile failures bypass
handler selection.

Named filters and flat tuple displays of names read the live slots or
globals. Tuple construction reads names left to right before validating
the members as stock exception classes. Ancestry matching begins after
validation of the entire tuple. Filter errors replace the pending
completion with the reached frame and heap preserved. Both heap
presentations use this transfer, with a projection theorem relating
their completions and reached environments.

Attribute assignment first evaluates its RHS through the linked operand
path, then reads the named receiver. A live exact stock object and a
checked missing attribute produce the stock `AttributeError` text
with the heap reached by operand evaluation. The payload carries the
exception class and message. Exception attributes such as `name` and `obj`, nonstock
receivers, and descriptor writes are outside this profile. A message-bearing
assertion evaluates the message only if its condition is false. Exact text
becomes the single `AssertionError` argument. A reached message evaluation
error propagates as the completion.

Entered calls inside these suites, handler targets, nested try, cleanup,
and exception chaining are outside the profile.

A linked class statement uses the builtin `__build_class__` slot.
It resolves that slot before evaluating the optional base and tests a
present callable after base evaluation. The base uses the enclosing
function's reads and checked operand preparation. The ordinary stock
builder admits no explicit base, the exact stock `object` class, or a
validated linked class. The supported scalar non-type bases run the body
before their metaclass call reports the exact type error. Allocations
from the base expression survive subsequent errors.

The class body starts with the implicit `__name__` read for `__module__`.
It runs passes and scalar or text assignments in its own namespace. It
can define one undecorated fixed-positional method among those statements.
An analyzed class-name read checks the reached namespace before globals
and builtins. An analyzed free read checks the namespace before the live
enclosing cell. The method's closure captures the enclosing function's
cells through the class scope. Its body does not use the class namespace
as a lexical environment. The destination binds after class body and base
settlement. The class retains its attributes, method, module name and base.
Decorators, custom metaclasses, class cells, and general descriptor access
are outside the profile.

A stock class call captures the class before preparing the positional
arguments from left to right. It validates the class and the linked base
chain used to select an initializer. Without an initializer, construction
accepts zero arguments. With an initializer, stock allocation gives the
instance a live dictionary. The executor prepends the receiver and uses the
ordinary positional binder to enter the Python frame. The saved constructor continuation publishes
the instance after a `None` result. A reached non-`None` result raises the
stock `TypeError`, and an initializer exception propagates with its reached
heap. Operand-only prepared calls cannot enter an initializer frame.

The ordinary and Finite executors agree on the reached allocation,
initializer entry, return receipt, and final construction result. The seeded
runner retains its published-call settlement. A named instance's `__dict__`
operand validates the instance and class witnesses and reads its current
dictionary handle. Exact dictionary displays use the existing allocation
and comparison rules.

Ordinary linked instance attributes use the same backing dictionary as
the live `__dict__` handle. A checked attribute store looks up the receiver
after evaluating its right-hand side and inserts the field's text key into
that cell. A read checks the instance dictionary before the class namespace
and follows validated single-base links for inherited scalar fields. Missing
attributes deliver the stock `AttributeError` message.

Single-target item assignment evaluates the right-hand side, then the
dictionary receiver, then the key. Item deletion evaluates only the receiver
and key in that order. Both accept a live dictionary handle including an
alias saved before the mutation. Exact scalar and text keys and values use
the existing dictionary equality and insertion rules. A missing deletion
reports `KeyError` with the original evaluated key. A failed preparation
retains the reached heap and leaves the dictionary cell untouched. Ordinary
and Finite execution agree on the write and the reached state. These
mutations are in straight-line linked bodies, including admitted
initializers.

The stock `__dict__` setter evaluates its right-hand side before its
receiver. It checks the receiver's ordinary instance witness and installs
the validated dictionary handle verbatim. An exact dictionary display is
admitted directly at this setter. A non-dictionary value raises the stock
`TypeError` after reached operand effects. The class object exposes a
read-only mapping proxy in Python. The checked setter and deleter reject
changes to that class attribute. General descriptor access and class
mapping-proxy reads are outside this profile.

The instance reference carries its stable identity and class. Its heap
witness holds the current dictionary handle. Deletion detaches that handle
and records a logical empty dictionary. Existing dictionary aliases still
refer to their original cells. Repeated deletion and ordinary missing-name
queries leave the dictionary unmaterialized. The next dictionary read,
stock `hasattr` query for `__dict__`, or ordinary attribute write installs
a fresh cell. Ordinary and Finite execution agree on these updates and
reached failures.

The byte-exact `test_object_class.py` fixture is admitted in full and
completes with supplemental stock bindings under both pinned helper
placements. The four fixed profiles still stop at missing `object` on
line 3 of the admitted full fixture.

A one-method stock class can define `__call__`. The executor captures the
instance before evaluating positional arguments from left to right. It
validates the reached receiver and selects the method from the class and
its linked bases. An instance dictionary entry given the same name has
no effect on slot selection. The ordinary positional binder prepends the
instance. The caller receives the method's result or error with the reached
heap. An instance whose class has no call slot raises the stock
`TypeError`. Ordinary and Finite execution agree on slot selection, frame
entry, receipts and reached effects. Operand-only preparation cannot
enter a method frame.

The seeded runner can publish a live instance returned by a checked
straight-line factory. The factory must be a recorded publication with
the existing integer factory operands. Its linked body tracks local class
definitions, calls to those classes, and their aliases through the return.
Subsequent flat calls and nested module arguments dispatch through the
ordinary executor when the operands have ordinary value representations.
The byte-exact `nesting-through-class.py` fixture completes under both
pinned helper placements with explicit stock `__build_class__` and module
`__name__`. Its two factory results retain different enclosing cells. The
four fixed profiles admit the pin and stop at missing `__build_class__`
on line 2.

A module call can use the result of a named factory as its callee. The
ordinary executor finishes the factory in a private slot before preparing
the outer operands. A checked linked class uses the existing construction
and initializer continuation. Factory failure leaves the reached heap and
skips the outer operands. The seeded runner uses the recorded publication
and the existing integer factory operands, then passes the saved result to
the outer call. It publishes the destination only after that call settles.

An ordinary attribute read validates the named instance and consults its
dictionary before searching its class and linked bases. A class scalar
shadows an inherited method of the same name. A linked function found in
the class namespace binds the original receiver and retains its lexical
cells. Reading the bound method into an alias fixes that receiver even if
the source name or instance field is changed later. A method call uses the
ordinary positional binder with the saved receiver prepended. Attribute
lookup resolves before call operands. An instance call uses the type slot
directly. Explicit `instance.__call__` reads use ordinary attribute
precedence, including an instance dictionary entry with that name.

The module attribute forms cover names introduced by chained construction
and their aliases. They include an attribute binding, a named receiver’s
attribute call, and an attribute read or call as a module call argument. General descriptor protocols, class-object attribute reads,
bound method identity, and user frame entry during operand-only preparation
are outside this profile. The byte-exact `bound-and-free.py` fixture
completes under either pinned helper placement with the explicit stock
class builder and module name. The four fixed profiles admit it and stop at
missing `__build_class__` on line 4.

A recorded seeded factory can also publish a linked class for later
construction through the live module binding or an alias. Its straight-line
body tracks class definitions and copies through the returned slot. The
ordinary executor completes the factory and the seeded bridge checks the
returned class against the reached heap before publishing it. Later calls
use the ordinary class constructor and initializer continuation. A failed
factory or constructor preserves the previous destination and reached heap.

The stock `isinstance` path for a linked instance uses the live instance
and class witnesses. It follows earlier linked base identities to the end
of the chain and tests class identity, including the runtime class itself.
A validated linked instance also matches stock `object`. The checked
linked classinfo profile includes scalar non-type errors. The existing
seeded numeric cases use their own projections.

A module assertion can call the exact stock `isinstance` or `issubclass`
with one subject and one classinfo argument. The classinfo may be a scalar
leaf or a tuple display nested to the checked depth. The runner saves the
live callee, reads the subject, and prepares all leaves in source order.
Named nullary operand calls use ordinary immediate dispatch and retain any
reached allocations. After preparation, classinfo scanning stops at the
first match or error. An empty tuple is false, even for a non-class
`issubclass` subject. The reached failing leaf checks the exact argument
error. The ordinary and Finite runners share this preparation and use the
same stock class relation and linked-instance ancestry.

Unchanged `testisinstance2.py` and `testissubclass2.py` complete with supplied
stock bindings in either placement. Each fixed run reaches the missing
probe name. The custom metaclass declarations in `testisinstance1.py` and
`testissubclass1.py` remain a separate boundary. Arbitrary tuple values as
classinfo, unions, custom class hooks, and tuple delivery to a shadowing
callable are outside the checked profile. Run the differential with
`python3.13 -I scripts/check-python-stock-classinfo.py --upstream /path/to/pinned/rigorous`.

The byte-exact `class-bases-scope.py` completes with explicit stock
`__build_class__`, module `__name__`, stock `isinstance` and `NameError`, and
the pinned truth and fail helpers in either placement. The published class
retains its local base identity. Evaluating the missing module callee `C`
on line 18 raises `NameError`, which the stock handler catches before any
assignment to `c`. The else call is skipped. The four fixed profiles admit
the full fixture and stop at missing `__build_class__` on line 4.

The adjacent keyword discard profile checks a bare call immediately
after its undecorated function definition. The definition has one required
positional-or-keyword parameter without an annotation. The call has one
`**` mapping literal with one string key and one integer literal value.
The key must equal the parameter's code points. The typed plan records
the adjacent publication and the one-slot argument mapping. The runtime
reads the live function binding and invokes it through the ordinary
positional executor with that integer. The seeded selector requires a
published function with one slot and records the ordinary completion
and reached heap. The call's result is discarded.

An undecorated module function can have one keyword-only parameter with
an integer literal default when its body is a single message-free assertion
comparing that parameter to an integer literal. The checked linked entry
retains the literal and accepts zero positional arguments. After the
ordinary binder accepts omission, a store initializes the parameter's
local slot without touching the heap. A call through an alias uses its
function's own saved literal. Seeded discard uses its existing published
zero-argument selector and settlement rule. Explicit positional values
fail ordinary arity checking. Explicit keyword arguments, dynamic
defaults, and introspection of these defaulted definitions are outside
this profile.

Checked function bodies can add and multiply integer literals and values
read from fast locals, owned or forwarded cells, and live module globals.
The operations can nest. The executor reads the left operand and then the right operand
before checking their types. Booleans contribute 0 or 1 and the result is
an integer. A plain function or `None` operand raises `TypeError` after
both reads succeed. This value profile covers integer arithmetic without
custom operator methods or sequence concatenation. The ordinary and Finite
runners share operand evaluation, and the seeded runner uses it when an
existing selector admits the call.

At module call sites, deeper argument nesting, arithmetic operands,
and keyword or unpacked arguments outside the adjacent discard shape
are rejected. The seeded runner supports these
nested instructions within its [closed call profile](python-seeded-module-runner.md).
The CPython regression checks
result placement, lookup and argument error order, and residual bindings.
The Lean regression also checks the call-entry order across a live prefix.
The ordinary module runner also accepts a message-free `assert not test`
when `test` is an existing module operand. It evaluates the operand once,
propagates evaluation errors, and succeeds exactly when the result is
false by the ordinary truth rule. This includes a name bound to a
returned `None`. The seeded runner also handles this instruction for
its existing [seeded operands](python-seeded-module-runner.md).
[Module-call runner](../../Silmaril/Languages/Python/Compile/ModuleEntry/Functions/Run/Thms.lean)

```sh
make check CHECK_TARGETS=+Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms
```

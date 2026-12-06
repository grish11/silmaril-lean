module

public import Silmaril.Languages.Starlark.Lists.Denotation.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

/-- A name or a tuple/list pattern whose leaves are lexical bindings. -/
inductive LoopTarget where
  | name (binding : Binding)
  | sequence (children : List LoopTarget)

/-- Build a flat pattern from resolved names. -/
abbrev LoopTarget.unpack (bindings : List Binding) : LoopTarget :=
  .sequence (bindings.map .name)

instance : Coe Binding LoopTarget := ⟨LoopTarget.name⟩

/-- Resolved function suites. The index counts lexically enclosing loops. -/
inductive Suite : Nat → Type where
  | atomic {depth : Nat} (stmt : Stmt) : Suite depth
  | seq {depth : Nat} (first rest : Suite depth) : Suite depth
  | branch {depth : Nat} (test : Expr) (yes no : Suite depth) : Suite depth
  | forIn {depth : Nat} (target : LoopTarget) (iterable : Expr)
      (body : Suite (depth + 1)) : Suite depth
  | breakLoop {depth : Nat} : Suite (depth + 1)
  | continueLoop {depth : Nat} : Suite (depth + 1)
  | ret {depth : Nat} (value : Expr) : Suite depth

/-- The original list-only constructor spelling remains available to clients. -/
abbrev Suite.forList {depth : Nat} (target : Binding) (iterable : Expr)
    (body : Suite (depth + 1)) : Suite depth :=
  .forIn target iterable body

inductive Flow where
  | next | breakLoop | continueLoop | returned (value : Value)
  deriving DecidableEq, Repr

def finishState {α : Type} : Outcome α → State
  | .ok _ state | .error _ state => state

def restoreIterators {α : Type} (stack : List Address) : Outcome α → Outcome α
  | .ok value state => .ok value { state with iterators := stack }
  | .error error state => .error error { state with iterators := stack }

def pushIterator (state : State) (address : Address) : State :=
  { state with iterators := address :: state.iterators }

def truth : Value → Meaning Bool
  | .scalar value => pure value.truth
  | .function _ | .builtin _ => pure true
  | .string text => pure (!text.isEmpty)
  | .rawString text => pure (!text.bytes.isEmpty)
  | .stringElems _ | .stringElemOrds _ | .stringCodepoints _ _ => pure true
  | .range span => pure (span.length != 0)
  | .list address => (fun elements => !elements.isEmpty) <$> listElements address
  | .tuple address => (fun elements => !elements.isEmpty) <$> tupleElements address
  | .dict address => (fun entries => !entries.isEmpty) <$> dictEntries address
  | .set _ => throw .setTruthUnsupported

def iterationSource : Value → Meaning (Address × List Value)
  | .scalar _ | .function _ | .builtin _ | .string _ | .rawString _ | .stringElems _ | .stringElemOrds _ | .stringCodepoints _ _ | .range _ | .set _ => throw .notIterable
  | .list address => (fun elements => (address, elements)) <$> listElements address
  | .tuple address => (fun elements => (address, elements)) <$> tupleElements address
  | .dict address => (fun entries => (address, entries.map Entry.key)) <$> dictEntries address

/-- An acquired collection snapshot, arithmetic range, or immutable string element view. -/
inductive Cursor where
  | items (remaining : List Value)
  | dictKeys (remaining : List Entry)
  | range (current step : Int) (remaining : Nat)
  | stringElems (bytes : Array UInt8) (offset : Nat)
  | stringElemOrds (bytes : Array UInt8) (offset : Nat)

def Cursor.ofRange (span : RangeValue) : Cursor :=
  .range span.start span.step span.length

def Cursor.remaining : Cursor → Nat
  | .items values => values.length
  | .dictKeys rows => rows.length
  | .range _ _ count => count
  | .stringElems bytes offset | .stringElemOrds bytes offset => bytes.size - offset

/-- Test exhaustion without a cursor step or walking a list suffix. -/
def Cursor.exhausted : Cursor → Bool
  | .items values => values.isEmpty
  | .dictKeys rows => rows.isEmpty
  | .range _ _ count => count == 0
  | .stringElems bytes offset | .stringElemOrds bytes offset => bytes.size ≤ offset

def Cursor.advance : Cursor → Option (Value × Cursor)
  | .items [] | .dictKeys [] | .range _ _ 0 => none
  | .items (value :: rest) => some (value, .items rest)
  | .dictKeys (row :: rest) => some (row.key, .dictKeys rest)
  | .range current step (count + 1) =>
    some (.scalar (.int current), .range (current + step) step count)
  | .stringElems bytes offset =>
    if inBounds : offset < bytes.size then
      some (Value.ofStringBytes #[bytes[offset]'inBounds], .stringElems bytes (offset + 1))
    else none
  | .stringElemOrds bytes offset =>
    if inBounds : offset < bytes.size then
      some (byteOrdinal (bytes[offset]'inBounds), .stringElemOrds bytes (offset + 1))
    else none

theorem Cursor.advance_remaining {cursor next : Cursor} {value : Value}
    (step : cursor.advance = some (value, next)) : next.remaining + 1 = cursor.remaining := by
  cases cursor with
  | items values => cases values <;> simp [Cursor.advance] at step <;> simp [← step.2, Cursor.remaining]
  | dictKeys rows => cases rows <;> simp [Cursor.advance] at step <;> simp [← step.2, Cursor.remaining]
  | range current stride count => cases count <;> simp [Cursor.advance] at step <;> simp [← step.2, Cursor.remaining]
  | stringElems bytes offset | stringElemOrds bytes offset =>
    by_cases inBounds : offset < bytes.size
    · simp [Cursor.advance, inBounds] at step
      rw [← step.2]
      simp only [Cursor.remaining]
      omega
    · simp [Cursor.advance, inBounds] at step

theorem Cursor.advance_decreases {cursor next : Cursor} {value : Value}
    (step : cursor.advance = some (value, next)) : next.remaining < cursor.remaining :=
  Cursor.advance_remaining step ▸ Nat.lt_succ_self _

/-- Collect the cursor in yield order for operations that materialize an iterable. -/
def Cursor.collect (cursor : Cursor) : List Value := go cursor []
where
  go (cursor : Cursor) (reversed : List Value) : List Value :=
    match _step : cursor.advance with
    | none => reversed.reverse
    | some (value, rest) => go rest (value :: reversed)
  termination_by cursor.remaining
  decreasing_by exact Cursor.advance_decreases _step

/-- Ranges and string element views begin at their first element with no heap guard. -/
def acquireIterator : Value → Meaning (Option Address × Cursor)
  | .range span => pure (none, .ofRange span)
  | .stringElems bytes => pure (none, .stringElems bytes 0)
  | .stringElemOrds bytes => pure (none, .stringElemOrds bytes 0)
  | value => (fun (address, items) => (some address, .items items)) <$> iterationSource value

/-- Validate the entire bounded scalar snapshot before entering a loop.
Yield the original representatives, not the validation codes. A frozen set
needs no mutable-cell guard. -/
def setCursor (heap : Heap) (address : Address) : Except Error (Option Address × Cursor) := do
  let (members, frozen) ← GoSet.Runtime.readCell heap address
  let _ ← GoSet.Snapshot.memberCodes GoSet.Runtime.inputLimit members
  .ok (if frozen then none else some address, .items members)

/-- The loop (and comprehension) boundary only. Materialization, unpacking,
spreads, and iterable builtins still use `acquireIterator`. -/
def acquireForIn : Value → Meaning (Option Address × Cursor)
  | .set address => fun state => fromExcept (setCursor state.heap address) state
  | value => acquireIterator value

/-- Check whether the value has an admitted materialization iterator, without reading the heap. -/
def isIterable : Value → Bool
  | .list _ | .tuple _ | .dict _ | .range _ | .stringElems _ | .stringElemOrds _ => true
  | _ => false

/-- Collect from the reached heap before committing an in-place edit. In
particular the cursor for self-extension sees exactly the original fields. -/
def extension (state : State) (source : Value) (fields : List Value) : Except Error (List Value) :=
  match acquireIterator source state with
  | .ok (_, cursor) _ => .ok (fields ++ cursor.collect)
  | .error error _ => .error error

def extendList (address : Address) (source : Value) : Meaning Unit := fun state =>
  editList address (extension state source) state

def enterIterator (state : State) : Option Address → State
  | none => state
  | some address => pushIterator state address

/-- Read the elements of one pattern node, checking arity before collection. -/
def unpackValue (arity : Nat) (value : Value) (state : State) : Outcome (List Value) :=
  match acquireIterator value state with
  | .error error next => .error (if error = .notIterable then .unpackTarget value else error) next
  | .ok (_, cursor) next =>
    if cursor.remaining = arity then .ok cursor.collect next
    else .error (.unpackArity arity cursor.remaining) next

mutual
/-- Check each sequence node before its children. A failed child keeps the
writes performed by its earlier siblings. -/
def bindTarget : LoopTarget → Value → Meaning Unit
  | .name binding, value, state => .ok () (state.write binding value)
  | .sequence children, value, state =>
    Outcome.resume (unpackValue children.length value state) (bindTargets children)
termination_by target _ _ => sizeOf target
decreasing_by simp_wf <;> omega

/-- Bind paired children left to right, stopping at the first error.
The enclosing unpack has already checked that the two lengths match. -/
def bindTargets : List LoopTarget → List Value → Meaning Unit
  | [], _, state => .ok () state
  | _ :: _, [], state => .ok () state
  | target :: rest, value :: values, state =>
    Outcome.resume (bindTarget target value state) (fun () => bindTargets rest values)
termination_by targets _ _ => sizeOf targets
decreasing_by all_goals (simp_wf <;> omega)
end

/-- Consume one item, advancing only if the body permits another iteration. -/
def denoteCursor (target : LoopTarget) (body : Meaning Flow) (cursor : Cursor) (state : State) : Outcome Flow :=
  match _step : cursor.advance with
  | none => .ok .next state
  | some (value, rest) =>
    match Outcome.resume (bindTarget target value state) (fun () => body) with
    | .ok .next next | .ok .continueLoop next => denoteCursor target body rest next
    | .ok .breakLoop next => .ok .next next
    | .ok (.returned result) next => .ok (.returned result) next
    | .error error next => .error error next
termination_by cursor.remaining
decreasing_by all_goals exact Cursor.advance_decreases _step

abbrev denoteItems (target : Binding) (body : Meaning Flow) (items : List Value) : Meaning Flow :=
  denoteCursor target body (.items items)

/-- Acquire an iterator from a completed operand, run its cursor,
and restore the previous guard stack on every exit. -/
def denoteForIn (target : LoopTarget) (body : Meaning Flow) (operand : Outcome Value) : Outcome Flow :=
  Outcome.resume (Outcome.resume operand acquireForIn) fun (guard, cursor) next =>
    restoreIterators next.iterators (denoteCursor target body cursor (enterIterator next guard))

def denoteSuite {depth : Nat} : Suite depth → Meaning Flow
  | .atomic stmt, state => Outcome.resume (denote stmt state) fun () => pure .next
  | .seq first rest, state =>
    Outcome.resume (denoteSuite first state) fun
      | .next => denoteSuite rest
      | signal => pure signal
  | .branch test yes no, state =>
    Outcome.resume (Outcome.resume (denote test state) truth) fun test =>
      if test then denoteSuite yes else denoteSuite no
  | .forIn target iterable body, state =>
    denoteForIn target (denoteSuite body) (denote iterable state)
  | .breakLoop, state => .ok .breakLoop state
  | .continueLoop, state => .ok .continueLoop state
  | .ret value, state => Outcome.resume (denote value state) fun result => pure (.returned result)

end Silmaril.Languages.Starlark.Lists.Iteration

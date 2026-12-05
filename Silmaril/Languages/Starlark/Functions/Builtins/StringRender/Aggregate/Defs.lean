module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- A continuation carries the active *ancestor* lists, not a global visited set.
Tuple descent does not extend that path. The final delimiter is its own task. -/
inductive RenderTask where
  | visit (depth : Nat) (active : List Address) (value : Lists.Value)
  | fields (depth : Nat) (active : List Address) (values : List Lists.Value) (first : Bool)
  | emit (piece : FormatPiece)

/-- Maximum number of enclosing list/tuple entries on a branch. -/
def aggregateRenderDepth : Nat := 64

/-- Work is charged per task, including revisits through aliases. This bounds
unfolding even when the input heap is a small shared acyclic graph. -/
def aggregateRenderWork : Nat := 4 * sequenceSizeLimit

def tupleEnd : List Lists.Value → FormatPiece
  | [_] => .bytes #[44, 41]
  | _ => .byte 41

def renderTask (heap : Heap) (kind : StringRender) (task : RenderTask) (rest : List RenderTask) :
    Except Error (List RenderTask × Option FormatPiece) :=
  match task with
  | .emit piece => .ok (rest, some piece)
  | .fields _ _ [] _ => .ok (rest, none)
  | .fields depth active (value :: values) first =>
    .ok (.visit depth active value :: .fields depth active values false :: rest,
      if first then none else some (.bytes #[44, 32]))
  | .visit depth active (.list address) =>
    if address ∈ active then .error (.renderListCycle address) else
    match depth with
    | 0 => .error .renderDepthLimit
    | depth + 1 =>
      match heap[address]? with
      | none => .error (.danglingAddress address)
      | some ⟨.list values, _⟩ =>
        .ok (.fields depth (address :: active) values true :: .emit (.byte 93) :: rest, some (.byte 91))
      | some _ => .error (.wrongCellKind address)
  | .visit depth active (.tuple address) =>
    match depth with
    | 0 => .error .renderDepthLimit
    | depth + 1 =>
      match heap.tupleFields address with
      | .error error => .error error
      | .ok values =>
        .ok (.fields depth active values true :: .emit (tupleEnd values) :: rest, some (.byte 40))
  | .visit _ _ value =>
    match renderFormat true value with
    | .ok piece => .ok (rest, some piece)
    | .error _ => .error (.builtinType (.stringRender kind) value)

/-- Pure depth-first planning. The output fragments are accumulated in reverse;
quoted leaves keep their input bytes until final size preflight. -/
def scanAggregate (heap : Heap) (kind : StringRender) :
    Nat → List RenderTask → List FormatPiece → Except Error (List FormatPiece)
  | _, [], reversed => .ok reversed.reverse
  | 0, _ :: _, _ => .error .renderWorkLimit
  | fuel + 1, task :: rest, reversed =>
    match renderTask heap kind task rest with
    | .error error => .error error
    | .ok (tasks, piece) => scanAggregate heap kind fuel tasks (piece.toList ++ reversed)

/-- Charge quoted input bytes on each occurrence, before decoding or measuring
any quote. Repeated large strings cannot force unbounded quote preflight work. -/
def quoteInputSize : FormatPiece → Nat
  | .quoted bytes => bytes.size
  | _ => 0

def packAggregate (pieces : List FormatPiece) : Except Error Lists.Value :=
  if aggregateRenderWork < (pieces.map quoteInputSize).sum then .error .renderWorkLimit else do
    checkSequenceSize (pieces.map FormatPiece.size).sum
    return Lists.Value.ofStringBytes (pieces.flatMap FormatPiece.contents).toArray

def isRenderAggregate : Lists.Value → Bool
  | .list _ | .tuple _ => true
  | _ => false

/-- The stock call reads the heap reached by operand preparation. For a list or
tuple, both stock conversions quote nested strings, just as `repr` does. -/
def stringRenderIn (heap : Heap) (kind : StringRender) (value : Lists.Value) : Except Error Lists.Value :=
  if isRenderAggregate value then
    (scanAggregate heap kind aggregateRenderWork [.visit aggregateRenderDepth [] value] []).bind packAggregate
  else stringRenderQuery kind value

def stringRenderInAt (kind : StringRender) (value : Lists.Value) : Meaning Lists.Value := fun state =>
  fromExcept (stringRenderIn state.heap kind value) state

end Silmaril.Languages.Starlark.Functions.Builtins

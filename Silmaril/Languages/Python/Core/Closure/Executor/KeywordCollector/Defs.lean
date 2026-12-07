module

public import Silmaril.Languages.Python.Core.Closure.Executor.Defs

/-! # Packing a reached keyword mapping

Keyword names are supplied in call order. Duplicate bindings are not
mapping overwrites: the caller must reject them before packing. -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Executor.KeywordCollector

open Core.Module.Dictionary (Entry Object)

/-- Represent the reached keyword values without collapsing equal names
or reordering the inputs. The caller owns argument diagnostics. -/
def entries? (values : List (String × Value)) : Option (List Entry) :=
  values.mapM fun (name, value) =>
    (value.tupleElement?).map fun atom => (Class.Prepared.key name, atom)

/-- A fresh dictionary even for zero keywords. The address is a reference;
only the new heap cell stores the ordered entries. -/
def allocateWith {H : Type} (ops : Preparation H) (heap : H) (entries : List Entry) : Object × H :=
  (⟨(ops.project heap).next⟩, ops.allocate heap (.dictionaryData entries))

def readInputs (read : String → Except Failure Value)
    (inputs : List (String × Core.Module.Dictionary.Argument)) : Except Failure (List (String × Value)) :=
  inputs.mapM fun (name, operand) =>
    (match operand with
    | .literal atom => Except.ok (Value.ofTupleElement atom)
    | .global key => read key).map (name, ·)

/-- Prepare checked explicit keywords from left to right. The source
checker excludes repeated explicit keywords (a Python syntax error).
Do not allocate the collector until all actual reads succeed. -/
def prepareWith {H : Type} (ops : Preparation H) (read : H → String → Except Failure Value)
    (inputs : List (String × Core.Module.Dictionary.Argument)) (heap : H) :
    EStateM.Result Failure H Object :=
  match readInputs (read heap) inputs with
  | .error error => .error error heap
  | .ok values =>
    if !(decide ((values.map Prod.fst).Nodup) : Bool) then .error .unsupportedPreparedCall heap
    else match entries? values with
      | none => .error .unsupportedDictionaryOperand heap
      | some entries =>
        let (object, after) := allocateWith ops heap entries
        .ok object after

end Silmaril.Languages.Python.Core.Closure.Executor.KeywordCollector

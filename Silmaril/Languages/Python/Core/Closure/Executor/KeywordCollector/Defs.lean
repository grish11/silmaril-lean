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

end Silmaril.Languages.Python.Core.Closure.Executor.KeywordCollector

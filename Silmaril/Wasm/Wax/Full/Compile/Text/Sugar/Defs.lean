module

public import Silmaril.Wasm.Wax.Full.Compile.Target.TextModule.Defs

@[expose] public section

/-! # Wax full lowering: expanding Wax notations in a text module

`expand` replaces every `Instr.sugar` node (`(@string …)`, `(@char …)`) by its expansion,
the instructions upstream's `--desugar` prints for it. Plain WAT is rendered from the
expanded module, so it is unchanged by the notation; the resolver uses the expansion too.
-/

namespace Silmaril.Wasm.Wax.Full.SugarExpand

open Target Target.Text

mutual

def instr : TInstr → List TInstr
  | .sugar _ _ e => instrs e
  | .hinted h i =>
    match instr i with
    | [j] => [.hinted h j]
    | js => js
  | .block l bt b => [.block l bt (instrs b)]
  | .loop l bt b => [.loop l bt (instrs b)]
  | .if l bt t e => [.if l bt (instrs t) (instrs e)]
  | .tryTable l bt cs b => [.tryTable l bt cs (instrs b)]
  | .try l bt b cs ca => [.try l bt (instrs b) (catches cs) (opt ca)]
  | .ifAnnotation c t e => [.ifAnnotation c (instrs t) (opt e)]
  | i => [i]

def instrs : List TInstr → List TInstr
  | [] => []
  | i :: is => instr i ++ instrs is

def catches : List (TIdx × List TInstr) → List (TIdx × List TInstr)
  | [] => []
  | (t, b) :: cs => (t, instrs b) :: catches cs

def opt : Option (List TInstr) → Option (List TInstr)
  | none => none
  | some b => some (instrs b)

end

def field : ModuleField → ModuleField
  | .func id tu locals body ex p => .func id tu locals (instrs body) ex p
  | .global id g init ex => .global id g (instrs init) ex
  | .table id t (.expr e) ex => .table id t (.expr (instrs e)) ex
  | .table id t (.segment es) ex => .table id t (.segment (es.map instrs)) ex
  | .elem id t init m =>
    .elem id t (init.map instrs) (match m with | .active i off => .active i (instrs off) | m => m)
  | .data id init (.active i off) => .data id init (.active i (instrs off))
  | .moduleIf c th el => .moduleIf c (fields th) (match el with | some e => some (fields e) | none => none)
  | f => f
where
  fields : List ModuleField → List ModuleField
    | [] => []
    | f :: fs => field f :: fields fs

/-- The module with every Wax notation replaced by its expansion. -/
def expand (m : Text.Module) : Text.Module := { m with fields := m.fields.map field }

end Silmaril.Wasm.Wax.Full.SugarExpand

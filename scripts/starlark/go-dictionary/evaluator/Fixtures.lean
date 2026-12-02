module

import Lean.Data.Json
import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Checks
meta import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Checks

open Lean
open Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source (Control controls)

private def entry (control : Control) : Json :=
  Json.mkObj [("name", toJson control.name), ("source", toJson control.source),
    ("oracle", toJson control.oracle)]

public def main : IO Unit :=
  IO.println (Json.arr (controls.toArray.map entry)).compress

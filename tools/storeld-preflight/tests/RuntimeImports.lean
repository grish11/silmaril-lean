module

import Lean

open Lean

/-- Inspect the compiled executable module's actual import graph, including private imports. -/
public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `StoreldPreflight }] {}
  let imports := env.allImportedModuleNames
  unless imports.contains `Silmaril.Elf.Link.Storeld.Preflight.Defs do
    throw (IO.userError "did not load the STORELD preflight runtime module graph")
  let library := imports.filter (`Silmaril).isPrefixOf
  let proofModules := library.filter fun name =>
    (`Silmaril.Proofs).isPrefixOf name || (`Silmaril.Raw).isPrefixOf name ||
      (match name with | .str _ "Thms" => true | _ => false)
  unless proofModules.isEmpty do
    throw (IO.userError s!"STORELD preflight imports proof modules: {proofModules}")
  IO.println s!"STORELD preflight: no Proofs, Raw or Thms modules in {library.size} Silmaril imports"

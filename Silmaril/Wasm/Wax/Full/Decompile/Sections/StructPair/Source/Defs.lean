module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.Defs
public import Silmaril.Wasm.Wax.Full.Token.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.StructPair.Source

def line (i j : Nat) : String :=
  "    type " ++ Convert.typeName i ++ " = { next: &?" ++ Convert.typeName j ++ " };\n"

/-- One explicit recursion group. Indices count individual type definitions. -/
def text (n : Nat) : String :=
  "rec {\n" ++ line n (n + 1) ++ line (n + 1) n ++ "}\n"

def decl (i j : Nat) : List Token :=
  [.type_, .ident (Convert.typeName i), .equal, .lbrace, .ident "next", .colon,
   .ampersand, .questionmark, .ident (Convert.typeName j), .rbrace, .semi]

/-- The complete group window excludes any following declaration or end marker. -/
def tokens (n : Nat) : List Token :=
  [.rec_, .lbrace] ++ decl n (n + 1) ++ decl (n + 1) n ++ [.rbrace]

end Silmaril.Wasm.Wax.Full.Decompile.StructPair.Source

module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris Lifetime

/-- Preserve an ordered context at its lexical paths in an instruction postcondition. -/
def capturedOutput (T : Context) : ContextTemplate 1 :=
  T.map fun (path, slot) => (.capture path, slot)

/-- The existing retained context and optional result are a template instance. -/
def InstructionOutput.toTemplate (output : InstructionOutput) : ContextTemplate 1 :=
  capturedOutput output.retained ++ output.result.toList.map (fun slot => (.argument 0, slot))

/-- Source declaration for one instruction component. Its code and fixed-shape
context template are scoped over the declared lexical captures. -/
structure InstructionDecl where
  scope : List String
  external : ExternalCtx
  localCtx : LocalCtx
  input : Context
  rhs : Expr
  output : ContextTemplate 1
  closed : rhs.Closed scope
  inputScoped : ∀ entry ∈ input, PathBound scope entry.1
  outputScoped : ∀ path ∈ output.captures, PathBound scope path

/-- A client instruction comes from the ordinary source judgment or a
syntactically scoped declaration at its exact local lifetime context. -/
inductive ClientInstruction (imports : List InstructionDecl)
    (scope : List String) (L : LocalCtx) (E : ExternalCtx) :
    Context → Expr → ContextTemplate 1 → Prop where
  | source {input rhs output} (derivation : Instruction scope L E input rhs output) :
      ClientInstruction imports scope L E input rhs output.toTemplate
  | imported (decl : InstructionDecl) (member : decl ∈ imports)
      (captures : decl.scope ⊆ scope) (locals : decl.localCtx = L)
      (externalBound : decl.external ⊆ E) :
      ClientInstruction imports scope L E decl.input decl.rhs decl.output

theorem ClientInstruction.sourceSeq {imports scope L E input rhs output}
    (instruction : Instruction scope L E input rhs ⟨output, none⟩) :
    ClientInstruction imports scope L E input rhs (capturedOutput output) := by
  simpa [InstructionOutput.toTemplate] using (ClientInstruction.source (imports := imports) instruction)

/-- Compose declared and ordinary instructions with source control flow.
Existing source derivations can discharge any subtree via `body`. -/
inductive InstructionClient (imports : List InstructionDecl) :
    (ret : String) → (returnL : LocalCtx) → List String → Context → Expr →
    (localCont : LocalTargets := []) → (current : LocalCtx := returnL) →
    (returnTy : FunctionArgument := .owned .unit) → (external : ExternalCtx := []) → Prop where
  | body {ret returnL scope T e localCont L returnTy E}
      (derivation : Body ret returnL scope T e localCont L returnTy E) :
      InstructionClient imports ret returnL scope T e localCont L returnTy E
  | letInstr {ret returnL scope T input rest rhs output x next localCont L returnTy E}
      (instr : ClientInstruction imports scope L E input rhs output)
      (fresh : x ∉ scope) (take : ExtractInputs T input rest)
      (tail : InstructionClient imports ret returnL (x :: scope) (output.plug #v[.var x] ++ rest)
        next localCont L returnTy E) :
      InstructionClient imports ret returnL scope T (.letIn (.named x) rhs next) localCont L returnTy E
  | seqInstr {ret returnL scope T input rest rhs output next localCont L returnTy E}
      (instr : ClientInstruction imports scope L E input rhs (capturedOutput output))
      (take : ExtractInputs T input rest)
      (tail : InstructionClient imports ret returnL scope (output ++ rest) next localCont L returnTy E) :
      InstructionClient imports ret returnL scope T (.letIn .anon rhs next) localCont L returnTy E

  | consequence {ret returnL scope T U e localCont offered L entryL returnTy E}
      (lifetimes : LocalLifetimeIncl L entryL)
      (continuations : LocalTargets.Consequence localCont offered E)
      (resources : ContextIncl L E T U)
      (tail : InstructionClient imports ret returnL scope U e offered entryL returnTy E) :
      InstructionClient imports ret returnL scope T e localCont L returnTy E
  | ifBool {ret returnL scope T p yes no localCont L returnTy E}
      (bound : PathBound scope p) (condition : (p, .value .boolean) ∈ T)
      (whenTrue : InstructionClient imports ret returnL scope T yes localCont L returnTy E)
      (whenFalse : InstructionClient imports ret returnL scope T no localCont L returnTy E) :
      InstructionClient imports ret returnL scope T (.case p [no, yes]) localCont L returnTy E
  | caseOwn {ret returnL scope T rest p owner variants localCont L returnTy E}
      (arms : List (Expr × CaseMode)) (bound : PathBound scope p)
      (sum : owner.contents = .initialized (.sum variants)) (take : Extract p owner T rest)
      (length : variants.length = arms.length)
      (branches : ∀ (i : Nat) payload e mode, variants[i]? = some payload →
        arms[i]? = some (e, mode) →
        InstructionClient imports ret returnL scope (caseContext p owner variants payload rest mode)
          e localCont L returnTy E)
      (owning : owner.isOwner := by rfl) :
      InstructionClient imports ret returnL scope T (.case (.read .na1 p) (arms.map Prod.fst))
        localCont L returnTy E
  | caseBorrow {ret returnL scope T rest p κ variants localCont L returnTy E}
      (kind : BorrowKind) (arms : List (Expr × CaseMode)) (bound : PathBound scope p)
      (live : CallLifetime L κ E) (take : Extract p (kind.slot κ (.sum variants)) T rest)
      (length : variants.length = arms.length)
      (branches : ∀ (i : Nat) payload e mode, variants[i]? = some payload →
        arms[i]? = some (e, mode) →
        InstructionClient imports ret returnL scope (borrowCaseContext kind p κ variants payload rest mode)
          e localCont L returnTy E) :
      InstructionClient imports ret returnL scope T (.case (.read .na1 p) (arms.map Prod.fst))
        localCont L returnTy E
  | letContWithContract {ret returnL scope T label cont next localCont L entryL returnTy E n}
      (params : Vector String n) (contract : LocalContract n)
      (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
      (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
      (capturesBound : ∀ p ∈ contract.captures, PathBound scope p)
      (continuation : InstructionClient imports ret returnL (params.toList ++ scope) (contract.bind params)
        cont localCont entryL returnTy E)
      (tail : InstructionClient imports ret returnL (label :: scope) T next
        (⟨label, entryL, n, contract⟩ :: localCont) L returnTy E) :
      InstructionClient imports ret returnL scope T (.letCont (.named label) (params.toList.map Binder.named) cont next)
        localCont L returnTy E
  | letContRecWithContract {ret returnL scope T label cont next localCont L entryL returnTy E n}
      (params : Vector String n) (contract : LocalContract n)
      (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
      (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
      (capturesBound : ∀ p ∈ contract.captures, PathBound scope p)
      (continuation : InstructionClient imports ret returnL (label :: (params.toList ++ scope)) (contract.bind params)
        cont (⟨label, entryL, n, contract⟩ :: localCont) entryL returnTy E)
      (tail : InstructionClient imports ret returnL (label :: scope) T next
        (⟨label, entryL, n, contract⟩ :: localCont) L returnTy E) :
      InstructionClient imports ret returnL scope T (.letCont (.named label) (params.toList.map Binder.named) cont next)
        localCont L returnTy E

/-- A declaration family may refer to the actual entry lifetime in its slots
and lifetime contexts. The executable expression is uniform in that lifetime. -/
abbrev InstructionMainDerivation (imports : Lft → List InstructionDecl) (ret : String) (e : Expr) : Prop :=
  ∀ κ, InstructionClient (imports κ) ret [(κ, [])] [ret] [] e

/-- The link certificate is the frozen instruction judgment at the exact
declared lifetimes, under every closure of the declared lexical captures. -/
def InstructionCertificate {GF : BundledGFunctors} [TypeG GF] (decl : InstructionDecl) : Prop :=
  ∀ (env : Environment), decl.scope ⊆ env.names →
    ⊢ typedInstruction decl.external decl.localCtx (Context.interp (GF := GF) env decl.input)
      (env.close decl.rhs) (fun v => decl.output.interp env #v[v])

/-- Semantic certificates are supplied at the link, independently of the
syntax derivation and without a certificate for its tail. -/
abbrev InstructionCertificates {GF : BundledGFunctors} [TypeG GF] (imports : List InstructionDecl) : Prop :=
  ∀ decl ∈ imports, InstructionCertificate (GF := GF) decl

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

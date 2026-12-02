module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Function.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.FunctionExample

open Iris

abbrev Scope : List VarSort := [.val, .val, .val, .lft, .lft, .type]
abbrev InCall : List VarSort := .val :: Scope

def receiver : Val Scope := .var .here
def argument : Val Scope := .var (.there .here)
def flag : Val Scope := .var (.there (.there .here))
def loan : LftTerm Scope := .var (.there (.there (.there .here)))
def parent : LftTerm Scope := .var (.there (.there (.there (.there .here))))

def external : Edges Scope := [(loan, parent)]
def locals : LocalLifetimes Scope := [(loan, [])]

def signature : CallSignature Scope 1 1 :=
  let data : Ty (lfts Scope 1) := .unique (.var .here) .boolean
  ⟨.cons data .nil, data, [(.var (.there .here), parent.rename (fun i => .there (.there i)))]⟩

def captures : Resources Scope := [.hasty (.root flag) .boolean]

/-- The evaluated capture must be a Boolean. Each branch returns the
unchanged argument box through the function's return binder. -/
def closure (self : Binder)
    (fresh : "flag" ∉ Binder.names (self :: [.named "return", .named "arg"])) :
    FunctionIntro Scope 1 where
  self := self
  ret := "return"
  params := #v[.named "arg"]
  body := .case (.var "flag")
    [.app (.var "return") [.var "arg"], .app (.var "return") [.var "arg"]]
  captures := [("flag", flag)]
  fresh := by
    intro x member
    have eq : x = "flag" := List.mem_singleton.mp member
    subst x
    exact fresh
  closed := by simp [Expr.Closed, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?]

def namedClosure : FunctionIntro Scope 1 := closure (.named "self") (by decide)
def anonymousClosure : FunctionIntro Scope 1 := closure .anon (by decide)

def argumentInput : Resource Scope := .hasty (.root argument) (.box (.unique loan .boolean))
def callerInput : Resources Scope := argumentInput :: captures

def receiverContract : Continuation Scope :=
  ⟨receiver, locals, 1,
    [.hasty (.root (.var .here)) (.box (.unique (loan.rename (fun i => .there i)) .boolean))]⟩

def site : CallSite InCall 1 1 :=
  ⟨.root (.var .here), #v[.root (argument.rename (fun i => .there i))],
    receiver.rename (fun i => .there i), #v[loan.rename (fun i => .there i)]⟩

def callTail {GF : BundledGFunctors} [TypeG GF] (env : Env GF Scope) : Expr :=
  .app (.var "callee") [(endCallCont (env.resolveVal receiver)).toExpr,
    (env.resolveVal argument).toExpr]

def program {GF : BundledGFunctors} [TypeG GF] (env : Env GF Scope) : Expr :=
  .letIn (.named "callee") (namedClosure.code.interp env) (callTail env)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.FunctionExample

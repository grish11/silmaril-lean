module

public import Silmaril.Logic.Milawa.Level3.Checker.Defs
public import Silmaril.Logic.Milawa.Level4.Defs
public import Silmaril.Logic.Milawa.Level4.AuxSplit.Defs
public import Silmaril.Logic.Milawa.Level4.ReplaceLiteral.Defs
public import Silmaril.Logic.Milawa.Level4.SplitExtensions.Defs

@[expose] public section

namespace Silmaril.Milawa.Level4.Draft

inductive Route where
  | auxSplit | replaceLiteral | cutoff | caseSplit
  | splitExtension (rule : SplitExtensions.Rule)
  | unported | inherited
  deriving DecidableEq

/-- All 34 active source arms in order. The unported arms reject locally
until their guards and witness theorems are available. -/
def dispatch : List (String × Route) :=
  [ ("CLAUSE.SUBSTITUTE-IFF-INTO-LITERAL-BLDR", .unported)
  , ("CLAUSE.DISJOINED-SUBSTITUTE-IFF-INTO-LITERAL-BLDR", .unported)
  , ("CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR", .unported)
  , ("CLAUSE.STANDARDIZE-DOUBLE-NEGATIVE-TERM-BLDR", .unported)
  , (SplitExtensions.Rule.doubleNegateOne.tag, .splitExtension .doubleNegateOne)
  , (SplitExtensions.Rule.doubleNegateTwo.tag, .splitExtension .doubleNegateTwo)
  , ("CLAUSE.AUX-SPLIT-POSITIVE-BLDR", .auxSplit)
  , (SplitExtensions.Rule.positiveOne.tag, .splitExtension .positiveOne)
  , ("CLAUSE.AUX-SPLIT-POSITIVE-2-BLDR", .auxSplit)
  , ("CLAUSE.AUX-SPLIT-NEGATIVE-BLDR", .auxSplit)
  , ("CLAUSE.DISJOINED-AUX-SPLIT-NEGATIVE-BLDR", .auxSplit)
  , ("CLAUSE.AUX-SPLIT-DEFAULT-1-BLDR", .replaceLiteral)
  , ("CLAUSE.AUX-SPLIT-DEFAULT-2-BLDR", .replaceLiteral)
  , (LimsplitCutoff.methodName, .cutoff)
  , (CaseSplit.plainName, .caseSplit)
  , (CaseSplit.disjoinedName, .caseSplit)
  , ("CLAUSE.AUX-UPDATE-CLAUSE-LEMMA1-BLDR", .replaceLiteral)
  , ("CLAUSE.AUX-UPDATE-CLAUSE-LEMMA2-BLDR", .replaceLiteral)
  , ("CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA1-BLDR", .unported)
  , ("CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA2-BLDR", .unported)
  , ("RW.CCSTEP-LEMMA-1", .unported)
  , ("RW.CCSTEP-LEMMA-2", .unported)
  , ("RW.CCSTEP-LEMMA-3", .unported)
  , ("RW.CCSTEP-LEMMA-4", .unported)
  , ("CLAUSE.OBVIOUS-TERM-BLDR", .unported)
  , ("EVAL-LEMMA-1-BLDR", .unported)
  , ("EVAL-LEMMA-2-BLDR", .unported)
  , ("RW.COMPILE-CREWRITE-RULE-TRACE-LEMMA1", .unported)
  , ("RW.COMPILE-CREWRITE-RULE-TRACE-LEMMA2", .unported)
  , ("CLAUSE.FACTOR-BLDR-LEMMA-1", .unported)
  , ("CLAUSE.FACTOR-BLDR-LEMMA-2", .unported)
  , ("BUILD.EQUAL-BY-ARGS", .unported)
  , ("BUILD.DISJOINED-EQUAL-BY-ARGS", .unported)
  , ("CLAUSE.PROVE-ARBITRARY-FORMULA-FROM-ITS-CLAUSE", .unported) ]

def methodTag : Level1.Method → String
  | .unsupported tag => tag
  | _ => ""

def route (method : Level1.Method) : Route :=
  (dispatch.lookup (methodTag method)).getD .inherited

/-- A node checks its own rule using only its immediate child conclusions.
Delegation calls the landed Level 3 local step in the unchanged context. -/
def step (ctx : Context) (method : Level1.Method) (claim : Formula)
    (premises : List Formula) (extras : Extras) : Bool :=
  let tag := methodTag method
  match route method with
  | .auxSplit => claim.syntaxOk && AuxSplit.sourceOk tag claim premises extras.isNil
  | .replaceLiteral => claim.syntaxOk && ReplaceLiteral.sourceOk tag claim premises extras.isNil
  | .caseSplit => claim.syntaxOk && CaseSplit.sourceOk tag claim premises extras.isNil
  | .cutoff => claim.syntaxOk && LimsplitCutoff.sourceOk ⟨tag, claim, premises, extras.cutoff⟩
  | .splitExtension rule => claim.syntaxOk && SplitExtensions.sourceOk rule claim premises extras.isNil
  | .unported => false
  | .inherited => match extras with
    | .inherited lower => Level3.step ctx method claim premises lower
    | .limsplitCutoff _ => false

/-- Typed source conditions for the implemented arms and the Level 3 fallback. -/
def SourceStep (ctx : Context) (method : Level1.Method) (claim : Formula)
    (premises : List Formula) (extras : Extras) : Prop :=
  let tag := methodTag method
  match route method with
  | .auxSplit => claim.syntaxOk = true ∧ AuxSplit.SourceGuard tag claim premises extras.isNil
  | .replaceLiteral => claim.syntaxOk = true ∧ ReplaceLiteral.SourceGuard tag claim premises extras.isNil
  | .caseSplit => claim.syntaxOk = true ∧ CaseSplit.SourceGuard tag claim premises extras.isNil
  | .cutoff => claim.syntaxOk = true ∧ LimsplitCutoff.SourceGuard ⟨tag, claim, premises, extras.cutoff⟩
  | .splitExtension rule =>
    claim.syntaxOk = true ∧ SplitExtensions.SourceGuard rule claim premises extras.isNil
  | .unported => False
  | .inherited => match extras with
    | .inherited lower => Level3.SourceStep ctx method claim premises lower
    | .limsplitCutoff _ => False

inductive SourceTree (ctx : Context) : Appeal → Prop where
  | node {method : Level1.Method} {claim : Formula} {extras : Extras} {children : List Appeal} :
      SourceStep ctx method claim (children.map Appeal.claim) extras →
      (∀ child ∈ children, SourceTree ctx child) → SourceTree ctx (.node method claim children extras)

mutual
  def checkTree (ctx : Context) : Appeal → Bool
    | .node method claim children extras =>
      step ctx method claim (children.map Appeal.claim) extras && checkForest ctx children

  def checkForest (ctx : Context) : List Appeal → Bool
    | [] => true
    | proof :: proofs => checkTree ctx proof && checkForest ctx proofs
end

/-- Draft checker. Recursive calls use Level 4 at every child of every step. -/
def level : Level Appeal where
  check ctx appeal :=
    if checkContext ctx && checkTree ctx appeal then some appeal.claim else none

end Silmaril.Milawa.Level4.Draft

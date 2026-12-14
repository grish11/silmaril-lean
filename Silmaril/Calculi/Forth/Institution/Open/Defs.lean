module

public import Silmaril.Calculi.Forth.Institution.Semantics.Thms
public import Silmaril.Semantics.ITree.Trace.Thms

/-! # Open traces, finite returns and possible nontermination -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Institution

open CategoryTheory Effects Denotation Elgot

/-- All finite observations of the weak tree, including pending requests
and each actual reply. No restriction from the primitive relation. -/
def openTraces : Observation System.sig where
  Result t := t.Reply × ITree.Trace (Event t.sig.Atom t.sig.Op t.World) t.Reply
  behavior t ws := {io | ITree.HasTrace ((treeSemantics t.sig t.rules).map (arrow ws) io.1) io.2}

def openInstitution := openTraces.institution

/-- Finite returns under the world's chosen primitive specification. -/
def treeFinite : Observation System.sig where
  Result := finite.Result
  behavior t ws := {io | Returns t.spec (tree t.rules (t.start ws io.1)) io.2}

def setFinite : Observation System.sig where
  Result := finite.Result
  behavior t ws := {io | support.returns (code t.rules (relational t.spec) ws io.1) io.2}

/-- Nonexclusive kinds of path. One input may have all three. -/
inductive Exit (t : System) where
  | returned (reply : t.Reply)
  | blocked
  | diverged

def Exit.operational (t : System) (c : Config t.sig.Atom t.sig.Name t.sig.Op t.World) :
    Exit t → Prop
  | .returned o => Exec t.rules t.spec c o
  | .blocked => ∃ n d, Runs t.rules t.spec n c (.inr d) ∧ Stuck t.rules t.spec d
  | .diverged => Diverges t.rules t.spec c

def Exit.observed (t : System) (u : Open t.sig t.World t.Reply) : Exit t → Prop
  | .returned o => Returns t.spec u o
  | .blocked => MayBlock t.spec u
  | .diverged => MayDiverge t.spec u

/-- The full input, each finite reply, and separate possible blocking
and divergence markers. The latter carry no final store. -/
def paths : Observation System.sig where
  Result t := t.Store × Exit t
  behavior t ws := {io | Exit.operational t (t.start ws io.1) io.2}

def pathInstitution := paths.institution

def treePaths : Observation System.sig where
  Result := paths.Result
  behavior t ws := {io | Exit.observed t (tree t.rules (t.start ws io.1)) io.2}

end Silmaril.Calculi.Forth.Institution

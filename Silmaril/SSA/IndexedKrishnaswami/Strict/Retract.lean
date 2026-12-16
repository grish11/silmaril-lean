module

public import Silmaril.SSA.IndexedKrishnaswami.Strict.Defs
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict.Retract

/-! # Exact quotation and semantics-preserving normalization of SSA trees -/

@[expose] public section

namespace SSA.Indexed

open SSA.Ord (ARgn SRgn)
open Silmaril.SSA.IndexedProducts (Split)

variable {S : Sig} {Γ L : Ctx S} {d : Dialect}

@[simp] theorem AnfTree.expand_quote (d : Dialect) (t : ARgn S Γ L) :
    (quote d t).expand = t :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict.anf_expand_quote d t

@[simp] theorem StrictTree.expand_quote (d : Dialect) (t : SRgn S Γ L) :
    (quote d t).expand = t :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict.strict_expand_quote d t

def AnfTree.split (d : Dialect) : Split (AnfTree d S Γ L) (ARgn S Γ L) :=
  ⟨expand, quote d, expand_quote d⟩

def StrictTree.split (d : Dialect) : Split (StrictTree d S Γ L) (SRgn S Γ L) :=
  ⟨expand, quote d, expand_quote d⟩

/-- Expose instruction order and label scope in the native lexical semantics. -/
def AnfTree.rgn (t : AnfTree d S Γ L) : Rgn S Γ L := t.expand.rgn

def StrictTree.rgn (t : StrictTree d S Γ L) : Rgn S Γ L := t.expand.rgn

/-- Krishnaswami's ANF pass sequences general expressions. -/
def Region.anfTree (r : Region d S Γ L) : AnfTree d S Γ L :=
  AnfTree.quote d r.expand.ANF

/-- Move non-terminator arms into local blocks via Krishnaswami's SSA pass. -/
def AnfTree.strict (t : AnfTree d S Γ L) : StrictTree d S Γ L :=
  StrictTree.quote d t.expand.ssa

theorem Region.anfTree_eqv (r : Region d S Γ L) : Rgn.Eqv r.anfTree.rgn r.expand := by
  rw [anfTree, AnfTree.rgn, AnfTree.expand_quote]
  exact r.expand.ANF_eqv

theorem AnfTree.strict_eqv (t : AnfTree d S Γ L) : Rgn.Eqv t.strict.rgn t.rgn := by
  rw [strict, StrictTree.rgn, StrictTree.expand_quote]
  exact t.expand.ssa_eqv

/-- Terminal block with no local declarations. -/
def StrictTree.finish (e : Exit d S Γ L) : StrictTree d S Γ L :=
  .tmr [] e fun _ x => nomatch x

end SSA.Indexed

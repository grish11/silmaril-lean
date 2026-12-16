module

public import Silmaril.SSA.IndexedKrishnaswami.Strict.Defs

public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict

open _root_.SSA SSA.Indexed
open SSA.Ord (ARgn SRgn)

variable {S : Sig} {Γ L : Ctx S} (d : Dialect)

theorem anf_expand_quote (t : ARgn S Γ L) : (AnfTree.quote d t).expand = t := by
  induction t with
  | br | let_ | pop | eop | abort =>
    simp only [AnfTree.quote, AnfTree.expand, Atom.expand_quote, *]
  | letpair v t ih =>
    change ARgn.letpair (Atom.quote d v).expand (AnfTree.quote d t).expand = _
    rw [Atom.expand_quote, ih]
  | case v l r il ir =>
    change ARgn.case (Atom.quote d v).expand (AnfTree.quote d l).expand (AnfTree.quote d r).expand = _
    rw [Atom.expand_quote, il, ir]
  | wh N t W ih iw =>
    simp only [AnfTree.quote, AnfTree.expand, ih, iw]

theorem strict_expand_quote (t : SRgn S Γ L) : (StrictTree.quote d t).expand = t := by
  induction t with
  | let_ | pop | eop =>
    simp only [StrictTree.quote, StrictTree.expand, Atom.expand_quote, *]
  | letpair v t ih =>
    change SRgn.letpair (Atom.quote d v).expand (StrictTree.quote d t).expand = _
    rw [Atom.expand_quote, ih]
  | tmr N τ W iw =>
    simp only [StrictTree.quote, StrictTree.expand, Exit.expand_quote, iw]

end Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict

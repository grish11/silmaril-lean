module

import Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm.Comparisons

/-! Exercise comparisons with independent signature, model, atom and index levels. -/

namespace Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm

universe u v w m n i

private def toCNF (A : Inst.{u,v,w,m,n}) :
    Inst.CoHom (tree.{w,i}.inst A) (conjunctive.{w,i}.inst A) :=
  treeCNF.coHom A

private theorem dnf_entails (R : Room.{w,m,n}) (Γ : Set (Form.{w,i} R.Sen))
    (x : Form.{w,i} R.Sen) :
    (disjunctive.{w,i}.room R).Entails Γ x ↔
      (tree.{w,i}.room R).Entails (realizeDNF '' Γ) (realizeDNF x) :=
  dnfTree.entails_iff R Γ x

private def fromFiniteCNF (A : Inst.{u,v,w,m,n}) :
    Inst.CoHom ((ofFragment Fragments.cnf).raise.{w,w,max w (i+1)}.inst A)
      (conjunctive.{w,i}.raise.{w,max w (i+1),w}.inst A) :=
  finiteCNF.{w,i}.aligned.coHom A

private theorem merge_rows :
    map (fun _ : Bool => ()) (ofLists.{0,1} [[true], [false], []]) =
      ofLists [[()], [()], []] :=
  (ofLists_map (fun _ : Bool => ()) [[true], [false], []]).symm

private theorem empty_clause_false (p : Bool → Prop) :
    ¬ evalCNF p (ofLists.{0,1} [[true], []]) :=
  fun h => Fragments.CNF.empty_clause p _ (by simp) ((evalCNF_ofLists p _).mp h)

private theorem empty_term_true (p : Bool → Prop) :
    evalDNF p (ofLists.{0,1} [[false], []]) :=
  (evalDNF_ofLists p _).mpr (Fragments.DNF.empty_term p _ (by simp))

end Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm

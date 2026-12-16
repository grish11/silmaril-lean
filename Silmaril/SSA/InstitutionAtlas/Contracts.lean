module

public import Silmaril.SSA.IndexedKrishnaswami.Program
public import Silmaril.SSA.IndexedConcurrent.Institution
public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Languages

/-!
# Release/acquire execution of indexed graphs and concurrent labels

A flat program in Neel Krishnaswami's standard signature carries its
own dominance derivation. Use exactly that derivation to state the
contract on a tree, then keep the expanded graph as the program name.
For concurrent labels the contract can name the indexed syntax directly.
-/

public section

namespace Silmaril.SSA.InstitutionAtlas.Contracts

open _root_.SSA _root_.SSA.Nom _root_.SSA.Ref SeparationInstitution
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ K : Ctx Std.sig}
    {d : Indexed.Dialect} (g : Indexed.Flat d Std.sig Γ K) (m : Mode)
    (L : LTyR (Std.thr A).parts Γ (lty K)) (P : CAssn (Std.thr A) Γ)

/-- The contract holds of the well-formed graph exactly when it holds of
its nesting. This uses literal expansion, without quotienting by equations. -/
theorem graph_iff_tree :
    (Native.room (Concurrent.regions (.safety m)) (Concurrent.ordinary (Std.thr A) g.der)).Entails ∅
      (Native.contract P.sat g.expand.prog L.at) ↔
    (Native.room (Concurrent.regions (.safety m)) (Concurrent.lexical (Std.thr A) Γ K)).Entails ∅
      (Native.contract P.sat g.region.expand L.at) := by
  rw [Indexed.Flat.expand_region]
  exact (Concurrent.ordinary_iff g.der g.expand.prog m L P).trans (Concurrent.lexical_iff m L _ P).symm

open ReleaseAcquire

/-- The release/acquire interpretation reserves the input names. Total
mode also requires discharge of the root's obligations at the exits. -/
theorem run_graph
    (h : (Native.room (Concurrent.regions (.safety m)) (Concurrent.lexical (Std.thr A) Γ K)).Entails ∅
      (Native.contract P.sat g.region.expand L.at))
    (γ : (Std.model A).env Γ) (hd : m = .tot → Discharged L γ) :
    Compiled (fun t => ((g.der.reg t).tr.emb (Std.thr A)).den γ) m (supp γ)
      g.expand.prog (entry (P.sat γ)) (Machine.plus (postD L γ (Obs.obs ⊤ ∅))) :=
  ordinary g.der g.expand.prog ((graph_iff_tree g m L P).mpr h) γ hd

/-- A concurrent label takes one more input than a graph. Reserve the
names in that argument too. The contract names the raw indexed term. -/
theorem run_label {l k : Std.sig.LTy} (t : Indexed.CControl d (Std.thr A) Γ l (.lab k))
    (out : LTyR (Std.thr A).parts Γ l) (arg : LTyR (Std.thr A).parts Γ k)
    (h : Indexed.CJudgment.Label (.safety m) out t arg)
    (γ : (Std.model A).env Γ) (x : (Std.model A).lab k) (hd : m = .tot → Discharged out γ) :
    Compiled (fun u : Indexed.CControl d (Std.thr A) Γ l (.lab k) => u.den γ x)
      m (supp γ ∪ supp x) t (entry (arg.at γ x)) (Machine.plus (postD out γ (Obs.obs ⊤ ∅))) :=
  (compiled_iff _ _).mpr (label ((Indexed.Contracts.contract_pull ..).mp h) γ x hd)

end Silmaril.SSA.InstitutionAtlas.Contracts

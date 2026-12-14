module

public import Silmaril.SSA.Isotope.LetParIter.While.Atomic.Institution.Defs
public import Silmaril.SSA.Isotope.LetParIter.While.Atomic.Thms
public import Silmaril.Logic.WhileInstitution.Brookes.Thms

/-!
# Partial-state and Brookes models of sequential WHILE

The return/completion theorem compares finite results with contiguous
terminating traces (Brookes, [1996](https://doi.org/10.1006/inco.1996.0056),
§6). The agreement concerns endpoints at one signature. Parallel syntax
enters only by including sequential trees. This gives no comparison in
arbitrary fork contexts or of infinite runs.
-/

public section

namespace Silmaril.Isotope.LetParIter.While.Atomic.Institution

open CategoryTheory
open Silmaril.Logic.WhileInstitution
open Silmaril.Logic.Institution.Observational (Sentence)
open Silmaril.Semantics.Brookes (Behavior Command)
open Silmaril.Semantics.While.Syntax (Cmd)
open Silmaril.Semantics.While.Atomic (Store)

variable {σ : Type}

/-- Match command results and both Boolean guard outcomes, including their final stores. -/
theorem seqModel_eq {X Y : Type*}
    {pa : X → PartialState σ Unit} {pg : Y → PartialState σ Test}
    {qa : X → Command σ} {qg : Y → Behavior σ Bool}
    (ha : ∀ a, Agrees (pa a) (qa a)) (hg : ∀ g, GuardAgrees (pg g) (qg g)) :
    seqModel pa pg = Brookes.seqModel qa qg :=
  funext fun p => Set.ext fun st => eval_agrees ha hg p st.1 st.2

universe u v a g

variable {Sign : Type u} [Category.{v} Sign] (A : Sign ⥤ Type a) (G : Sign ⥤ Type g)
  (S : Sign) {pa : A.obj S → PartialState σ Unit} {pg : G.obj S → PartialState σ Test}
  {qa : A.obj S → Command σ} {qg : G.obj S → Behavior σ Bool}
  (ha : ∀ a, Agrees (pa a) (qa a)) (hg : ∀ g, GuardAgrees (pg g) (qg g))

include ha hg in
theorem sat_iff (φ : Sentence (Cmd (A.obj S) (G.obj S))) :
    (seqInst A G (σ × σ)).Sat (S := S) (seqModel pa pg) φ ↔
      (seqInst A G (σ × σ)).Sat (S := S) (Brookes.seqModel qa qg) φ := by
  rw [seqModel_eq ha hg]

include ha hg in
theorem sat_toPar (φ : Sentence (Cmd (A.obj S) (G.obj S))) :
    (parInst A G (σ × σ)).Sat (S := S) (Brookes.parModel qa qg) (φ.map Cmd.toPar) ↔
      (seqInst A G (σ × σ)).Sat (S := S) (seqModel pa pg) φ :=
  (Brookes.sat_toPar A G S qa qg φ).trans (sat_iff A G S ha hg φ).symm

/-- The existing atomic interpretations agree for every shared total extension handler. -/
theorem atomic_seqModel_eq {ι V : Type} {X : Type*} [DecidableEq ι]
    (extra : X → Store ι V → Store ι V) :
    seqModel (act extra) observe =
      Brookes.seqModel (Semantics.While.Atomic.Trace.act extra)
        Semantics.While.Atomic.Trace.observe :=
  funext fun p => Set.ext fun st => returns_iff_completes extra p st.1 st.2

end Silmaril.Isotope.LetParIter.While.Atomic.Institution

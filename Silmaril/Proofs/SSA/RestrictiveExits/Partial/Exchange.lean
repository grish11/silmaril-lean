module

public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Separate

/-! Exchanging two non-returning children gives a genuine outer equation
on which the eager interpretation fails. -/

public section
noncomputable section
namespace SSA.HeapTest.Locks
open Ref SSA.Std Nom SepAlg
open Silmaril.SSA.RestrictiveExits Outer Partial Uniform
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N]
local notation "T" => thr N
local notation "D" => CDer (specs N) (eff N) (ax N)
open Outer.Witness

private abbrev E : FmlIn T [] := empty
private abbrev called (r : Reg sig [] .top) : CTm T [] (.arr .unit) .reg := .slet .top (r.emb T)
private abbrev incoming : CAssn T [] := (Ref.obsA T [] 0 ∅).star E.assn
private abbrev outgoing : LTyR (T).parts [] (.arr .unit) :=
  .arr .unit ((obsAny T _).star E.wk.assn) .none

private theorem called_type {r : Reg sig [] .top} (hr : D (.reg .part .top (r.emb T) incoming Fx.none)) :
    D (.reg .part outgoing (called r) incoming Fx.none) :=
  .sletReg _ (.top _) hr

private theorem typeBoth {r s : Reg sig [] .top}
    (hr : D (.reg .part .top (r.emb T) incoming Fx.none))
    (hs : D (.reg .part .top (s.emb T) incoming Fx.none)) :
    D (.reg .part target (spawnTwo N r s) .emp Fx.none) := by
  let F : CAssn T [.base .tid] := (Ref.handle (.var .z) E.wk).star .emp
  have t : D (.reg .part target (.fork E.wk E.wk (called s).wk jump) F Fx.none) := by
    rw [← Std.emp_star F, ← show ((E (N := N)).wk (A := (.base .tid : sig.Ty))).assn = Assn.emp from fml_emp_assn 0]
    refine .subEffectReg .part (.fork (𝓔 := eff N) (φ := Fx.none) (ε := Fx.none) (εc := Fx.none)
      (fun γ => thr_precise _) ((called_type hs).wk' ax_substClosed (.base .tid)) ?_) (Fx.le_none _)
    exact .conseq _ (.app _ (.stoup _) _ (Fx.le_none _)) (fun _ _ _ => trivial)
  have j := CDer.fork (𝓔 := eff N) (L := target) (P := E) (Q := E) (F := .emp)
    (ε := Fx.none) (φ := Fx.none) (fun γ => thr_precise _) (called_type hr) t
  rw [Std.star_emp, show (E (N := N)).assn = Assn.emp from fml_emp_assn 0] at j
  exact .subEffectReg _ j (Fx.le_none _)

theorem exchanged {A : Law → Prop} (i : A .forkFork) :
    Outer.Der (specs N) (eff N) (ax N) A (.eqReg true target
      (spawnTwo N Scheduler.one Scheduler.two) (spawnTwo N Scheduler.two Scheduler.one) .emp) := by
  obtain ⟨u, v⟩ := Scheduler.both (𝔸 := N) incoming
  exact .law (.forkFork i E E E E (called Scheduler.one) (called Scheduler.two) jump)
    (typeBoth u v) (typeBoth v u)

private theorem first_mark (r s : Reg sig [] .top) (t : State N) :
    (test true (spawnTwo N r s) () () t).mark ↔ (HeapTest.test (r.emb T) () () t).mark := by
  simp only [spawnTwo, test, ↓reduceIte, seq_assoc, real]
  exact ⟨fun h => h.elim id (fun ⟨_, ⟨x, _⟩, _⟩ => x.elim), .inl⟩

theorem eager_obstruction :
    ¬ Outer.Der (specs N) (eff N) (ax N) withoutForkMotion (.eqReg true target
      (spawnTwo N Scheduler.one Scheduler.two) (spawnTwo N Scheduler.two Scheduler.one) .emp) := by
  intro d
  obtain ⟨s, i⟩ := start (N := N) (P := .emp) (w := emp) (o := .none) rfl
  have e := (sound (eager := true) d rfl () emp s i).2
  exact unmarked s ((first_mark ..).mp (e ▸ (first_mark ..).mpr (marked s)))

end SSA.HeapTest.Locks

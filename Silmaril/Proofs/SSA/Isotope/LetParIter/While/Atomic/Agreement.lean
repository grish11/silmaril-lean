module

public import Silmaril.SSA.Isotope.LetParIter.While.Atomic.Defs
public import Silmaril.Semantics.While.Atomic.Trace.Thms

public section

namespace Silmaril.Isotope.LetParIter.While.Atomic

open Silmaril.Semantics.Brookes (Command Behavior)

namespace Proofs

variable {σ : Type}

private theorem exists_unit (P : Unit → Prop) : (∃ u, P u) ↔ P () :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

variable {g : PartialState σ Test} {p r : PartialState σ Unit}
variable {h : Behavior σ Bool} {q k : Command σ}

private theorem seq_agrees (hp : Agrees p q) (hr : Agrees r k) :
    Agrees (seq p r) (Command.seq q k) := by
  intro s t
  rw [Command.seq_completes_iff]
  simp [seq, StateT.run_bind, Part.mem_bind_iff, Prod.exists, exists_unit, ← hp _ _, ← hr _ _]

private theorem branch_agrees (hg : GuardAgrees g h) (hp : Agrees p q) (hr : Agrees r k) :
    Agrees (branch g p r) (Semantics.Brookes.While.branch h q k) := by
  intro s t
  rw [Semantics.Brookes.While.branch_completes_iff]
  simp [branch, StateT.run_bind, Part.mem_bind_iff, Prod.exists, exists_unit, Sum.exists,
    ← hg _ _ _, ← hp _ _, ← hr _ _, or_comm]

private theorem exits (hg : GuardAgrees g h) (s t : σ) :
    Sum.inl ((), t) ∈ Elgot.StateT.body (step g p) ((), s) ↔ h.completes s t false := by
  simp [Elgot.StateT.body, step, StateT.run_bind, Part.mem_bind_iff,
    Prod.exists, exists_unit, Sum.exists, Elgot.StateT.distribute, ← hg _ _ _]

private theorem continues (hg : GuardAgrees g h) (hp : Agrees p q) (s t : σ) :
    Sum.inr ((), t) ∈ Elgot.StateT.body (step g p) ((), s) ↔
      Semantics.Brookes.While.continues h q s t := by
  simp [Elgot.StateT.body, step, StateT.run_bind, Part.mem_bind_iff,
    Prod.exists, exists_unit, Sum.exists, Elgot.StateT.distribute,
    Semantics.Brookes.While.continues, ← hg _ _ _, ← hp _ _]

private theorem loop_agrees (hg : GuardAgrees g h) (hp : Agrees p q) :
    Agrees (loop g p) (Semantics.Brookes.While.loop h q) := by
  intro s t
  rw [returns_iff, Semantics.Brookes.While.loop_completes_iff]
  constructor
  · intro run
    have go {a b : Unit × σ} (run : Elgot.Part.Runs (Elgot.StateT.body (step g p)) a b) :
        ∃ r, Relation.ReflTransGen (Semantics.Brookes.While.continues h q) a.2 r ∧
          h.completes r b.2 false := by
      induction run with
      | done hx => exact ⟨_, .refl, (exits hg _ _).mp hx⟩
      | more hx _ ih =>
        obtain ⟨r, path, finish⟩ := ih
        exact ⟨r, path.head ((continues hg hp _ _).mp hx), finish⟩
    exact go run
  · rintro ⟨r, path, finish⟩
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact .done ((exits hg _ _).mpr finish)
    | head hx _ ih => exact .more ((continues hg hp _ _).mpr hx) ih

theorem eval_agrees {A G : Type*}
    {pa : A → PartialState σ Unit} {pg : G → PartialState σ Test}
    {qa : A → Command σ} {qg : G → Behavior σ Bool}
    (ha : ∀ a, Agrees (pa a) (qa a)) (hg : ∀ b, GuardAgrees (pg b) (qg b))
    (c : Semantics.While.Syntax.Cmd A G) :
    Agrees (LetParIter.While.eval pa pg c) (Semantics.While.Brookes.denote qa qg c) := by
  induction c with
  | skip =>
    intro s t
    change ((), t) ∈ Part.some ((), s) ↔ Command.skip.completes s t ()
    simp [Command.skip, Behavior.ret, Behavior.atomic_completes_iff, eq_comm]
  | atom a => exact ha a
  | seq _ _ ih ih' => exact seq_agrees ih ih'
  | ite b _ _ ih ih' => exact branch_agrees (hg b) ih ih'
  | whileDo b _ ih => exact loop_agrees (hg b) ih

open Semantics.While (Atom BExpr Program)
open Semantics.While.Atomic (Store)

variable {ι V : Type} {X : Type*} [DecidableEq ι] (extra : X → Store ι V → Store ι V)

theorem returns_iff_completes (c : Program ι V X) (s t : Store ι V) :
    ((), t) ∈ (denote extra c).run s ↔
      (Semantics.While.Atomic.Trace.denote extra c).completes s t () := by
  apply eval_agrees _ _ c s t
  · intro a u v
    simp
  · intro b u v z
    cases z <;> cases h : Semantics.While.Atomic.test b u <;>
      simp [Semantics.While.Atomic.guard, h]

private theorem countdown_unfold (x : ι) (s : Store ι UInt8) :
    (denote Empty.elim (countdown x)).run s =
      if s x = 0 then Part.some ((), s)
      else (denote Empty.elim (countdown x)).run (Function.update s x (s x - 1)) := by
  let g := observe (.rel (· != ·) (.var x) (.val (0 : UInt8)))
  let p := act Empty.elim (.assign x (.bin (· - ·) (.var x) (.val (1 : UInt8))))
  change (loop g p).run s = if s x = 0 then _ else (loop g p).run _
  conv_lhs => rw [loop_unfold]
  by_cases hx : s x = 0 <;>
    simp [branch, seq, StateT.run_bind, g, p, Semantics.While.Atomic.guard,
      Semantics.While.Atomic.test, Semantics.While.Atomic.step, Semantics.While.Atomic.assign,
      Semantics.While.Atomic.value, hx]

theorem countdown_run (x : ι) (s : Store ι UInt8) :
    (denote Empty.elim (countdown x)).run s = Part.some ((), Function.update s x 0) := by
  rw [countdown_unfold]
  split
  · rename_i hz
    rw [← hz, Function.update_eq_self]
  · rw [countdown_run x (Function.update s x (s x - 1)), Function.update_idem]
termination_by (s x).toNat
decreasing_by
  have hn : s x ≠ 0 := by assumption
  have pos : (s x).toNat ≠ 0 := fun h => hn (UInt8.toNat_inj.mp h)
  rw [Function.update_self, UInt8.toNat_sub_of_le]
  · change (s x).toNat - 1 < (s x).toNat
    omega
  · rw [UInt8.le_iff_toNat_le]
    change 1 ≤ (s x).toNat
    omega

end Proofs
end Silmaril.Isotope.LetParIter.While.Atomic

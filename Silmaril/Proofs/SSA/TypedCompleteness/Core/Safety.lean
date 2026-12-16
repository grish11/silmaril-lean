module

public import Silmaril.SSA.TypedCompleteness.Core.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Existing.Outcomes
public import Silmaril.SSA.AllocationFreshness.Step.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Core.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}


abbrev R (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (A : sig.Ty) :=
  RTm (model N) Γ (.arr A) .reg

variable {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)} {γ : (model N).env Γ}
  {w q : Heap N} {B : Finset N} {b : (model N).ty (sig.etrg f)}

theorem alloc (v : Tm sig .pure Γ (.base .val)) {x : N} (hw : x ∉ supp w) (hg : x ∉ supp γ) :
    (model N).M.Exits ((model N).act .alloc ((model N).val v γ)) w {x} x
      (w.set x ((model N).val v γ)) := by
  let s : R N (.base .loc :: Γ) (.base .loc) := .app .stoup (.var .z)
  have ret (x : N) : s.den (γ, x) = Tree.ret x := by simp only [s, RTm.den, Model.val, Model.var]
  have h := AllocationFreshness.alloc_exit v s γ w x (ret x) hw hg
  change (model N).M.Exits (Tree.bind _ fun x => s.den (γ, x)) _ _ _ _ at h
  rwa [funext ret, Tree.bind_ret] at h

-- Every other action exit fresh for the environment is a permutation
-- fixing the environment. Safety of the tail at one such exit suffices.
theorem safe_op {r : R N (sig.etrg f :: Γ) A} (hf : f ≠ .ch)
    (hx : (model N).M.Exits ((model N).act f ((model N).val v γ)) w B b q)
    (hd : Disjoint B (supp γ)) (ht : ¬ (model N).M.Faults (r.den (γ, b)) q) :
    ¬ (model N).M.Faults ((RTm.op f v r).den γ) w := by
  have em : (model N).M.Equivariant := Machine.withGhost_equivariant equivariant
  have det := (effects N).det_act f v (by cases f <;> trivial)
  obtain ⟨O, he, ho, _⟩ := Machine.exits_op_iff.mp hx
  intro h
  rcases Machine.Halts.of_bind em em.fault (supports_act v γ) h (supp γ) with
    bad | ⟨C, a, u, hy, hd', hbad⟩
  · change (model N).M.Faults ((model N).act f ((model N).val v γ)) w at bad
    have e := Machine.faults_op_iff.mp bad
    rw [he] at e
    exact Option.some_ne_none _ e
  obtain ⟨O', he', ho', _⟩ := Machine.exits_op_iff.mp hy
  obtain rfl := Option.some.inj (he.symm.trans he')
  have same := det _ _ _ he _ ho' _ ho
  obtain ⟨π, eq, fix, _⟩ := Res.exists_perm_of_mk_eq same (supp γ) hd' hd
  have ea : π • a = b := congrArg Prod.fst eq
  have eu : π • u = q := congrArg Prod.snd eq
  have eg : π • γ = γ := smul_eq_of_fixes_supp fix
  have ee : π • r.den (γ, a) = r.den (γ, b) := by
    have ee : π • r.den (γ, a) = r.den (π • γ, π • a) := RTm.den_smul π r (γ, a)
    rw [ee]
    change r.den (π • γ, π • a) = _
    rw [ea, eg]
  have hh := Machine.Faults.smul em hbad π
  rw [ee, eu] at hh
  exact ht hh

variable {d n : ℕ} {r : R N Γ A} {a : (model N).ty A}

-- Restrict temporarily to safe heaps of size at most that of this
-- input. Total typing there supplies a unique, terminating outcome.
theorem single (hr : Block A d n r) (hs : ¬ (model N).M.Faults (r.den γ) w)
    (hx : (model N).M.Exits (r.den γ) w B a q) :
    (model N).M.OutIs (r.den γ) w {Res.mk B (a, q)} := by
  let H : Assn (model N) Γ := {
    sat := fun γ => {w | ¬ (model N).M.Faults (r.den γ) w}
    smul_mem := fun π δ u h => by
      change ¬ (model N).M.Faults (r.den (π • δ)) (π • u)
      have ee : π • r.den δ = r.den (π • δ) := RTm.den_smul π r δ
      rw [← ee, Machine.faults_smul_iff (Machine.withGhost_equivariant equivariant)]
      exact h }
  let P := FootprintCompleteness.small w.dom.card H
  have hp : Named P := named_iff_bounded.mpr ⟨_, fun _ _ h => h.2⟩
  have ok : LocalPost n r P .top := fun _ _ h => ⟨h.1, fun _ _ _ _ _ _ => trivial⟩
  have dt := Existing.Proofs.sound (block_total hr hp ok)
  have hd := ((dt γ).2 .det trivial).1 w ⟨hs, le_rfl⟩ _ _ (join_emp w)
  have ex : (model N).M.ExitsTo (r.den γ) w (Res.mk B (a, q)) := ⟨_, _, _, hx, rfl⟩
  rcases hd.2 with ⟨_, hn⟩ | ⟨_, _, nd, hu⟩
  · exact (hn _ ex).elim
  exact ⟨hs, nd, fun _ => ⟨fun he => (hu _ he).trans (hu _ ex).symm, fun e => e ▸ ex⟩⟩

end SSA.TypedCompleteness.Core.Proofs

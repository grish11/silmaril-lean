module

public import Silmaril.SSA.RestrictiveExits.ReadOnly.Defs
public import Silmaril.SSA.RestrictiveExits.Terminating.Thms
import Silmaril.Proofs.SSA.RestrictiveExits.ReadOnly.Lifting

/-! # Partial S8 at read-only entries on the standard threaded heap

Neel Krishnaswami’s *ssa-v2*, `notes/concurrent/theorems.md` §6.1 at
`80df7eaef18731316a51ccf036a32b6eb662b033`. These new proofs use
his unmodified calculus. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.ReadOnly
open _root_.SSA _root_.SSA.Ref _root_.SSA.Std
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "T" => thr N
local notation "D" => CDer (specs N) (eff N) (ax N)
local notation "M" => Model.Mt (model N)

variable {b : Bool} {r s : Reg sig Γ l} {L U V : LTyR (thr N).parts Γ l}
  {P : CAssn (thr N) Γ} {α β ε δ : Fx} {B : sig.Ty} {γ : (model N).env Γ}
  {g : Owned (thr N)} {Q : Family (thr N) ((model N).lab l)}

/-- Every exit of this shape is impossible. -/
theorem noExit_at (l : sig.LTy) (γ : (model N).env Γ) :
    (noExit (N := N) l).at γ = fun _ => ∅ :=
  Arguments.noExit_at l γ

/-- At impossible entries any two partially typed labels are equated,
including labels with ghost and thread operations. -/
theorem noExit_eq (t u : CTm T Γ l (.lab k))
    (dt : D (.lab .part L t (noExit k))) (du : D (.lab .part L u (noExit k))) :
    D (.eqLab b L t u (noExit k)) :=
  Arguments.empty_eq t u dt du

/-- Two real programs with impossible exits are equated at any stoup if
each also admits a read-only typing. No source equation is required. -/
theorem nonreturning
    (hr : D (.reg .part U (r.emb T) P α)) (ro : α.ro)
    (hs : D (.reg .part V (s.emb T) P β)) (so : β.ro)
    (d : D (.reg .part (noExit l) (r.emb T) P ε))
    (e : D (.reg .part (noExit l) (s.emb T) P δ)) :
    D (.eqReg b L (r.emb T) (s.emb T) P) :=
  Arguments.nonreturning hr ro hs so d e

/-- For real code, absence of faults and divergence on the unframed
first segment upgrades any partial calculation at this input to an
inductive one with the same exit family and exclusion sort. -/
theorem inductive_of_no_divergence
    (hf : ¬ (M).Faults (Tree.cut ((r.emb T).den γ)) g.1.1)
    (hn : ¬ (M).Diverges (Tree.cut ((r.emb T).den γ)) g.1.1)
    (hp : g ∈ wp (specs N) B (r.emb T) γ Q ()) :
    g ∈ Terminating.twp (specs N) B (r.emb T) γ Q () :=
  Arguments.inductive_of_no_divergence hf hn hp

/-- If the unframed segment has no fault and no ordinary exit,
any admitted input still qualifies when every exit is forbidden. -/
theorem empty_of_no_exits
    (hf : ¬ (M).Faults (Tree.cut ((r.emb T).den γ)) g.1.1)
    (hn : ∀ C x h, ¬ (M).Exits (Tree.cut ((r.emb T).den γ)) g.1.1 C (.inl x) h)
    (hp : g ∈ wp (specs N) B (r.emb T) γ Q ()) :
    g ∈ wp (specs N) B (r.emb T) γ (fun _ => ∅) () :=
  Arguments.empty_of_no_exits hf hn hp

/-- A read-only grade supplies the operational alternative input by
input, even if the region admits no single total typing on the domain. -/
theorem split (d : D (.reg .part L (r.emb T) P ε)) (ro : ε.ro) (hg : g ∈ P.sat γ)
    (hp : g ∈ wp (specs N) B (r.emb T) γ Q ()) :
    g ∈ Terminating.twp (specs N) B (r.emb T) γ Q () ∨
    g ∈ wp (specs N) B (r.emb T) γ (fun _ => ∅) () :=
  Arguments.split d ro hg hp

/-- The read-only typings may use different exit contracts. Only one
partial typing is needed at the desired exits. -/
theorem heap_at (e : LEqv r s) (d : D (.reg .part L (r.emb T) P ε))
    (hr : D (.reg .part U (r.emb T) P α)) (ro : α.ro)
    (hs : D (.reg .part V (s.emb T) P β)) (so : β.ro) :
    D (.eqReg b L (r.emb T) (s.emb T) P) :=
  Arguments.lift_reg e d hr ro hs so

/-- S8 from two read-only partial region typings. Full λ_lab equality,
including uniformity, lifts to either flag. -/
theorem heap_reg (e : LEqv r s)
    (d : D (.reg .part L (r.emb T) P ε)) (ro : ε.ro)
    (f : D (.reg .part L (s.emb T) P δ)) (so : δ.ro) :
    D (.eqReg b L (r.emb T) (s.emb T) P) :=
  heap_at e d d ro f so

/-- The replacement can keep the exact grade of the original. -/
theorem same_reg (e : LEqv r s)
    (d : D (.reg .part L (r.emb T) P ε)) (ro : ε.ro)
    (f : D (.reg .part L (s.emb T) P δ)) (so : δ.ro) :
    D (.reg .part L (s.emb T) P ε) :=
  .eqEffectReg .part f (.symmReg (heap_reg e d ro f so)) d

/-- S8 at the same label refinement. Only entries with inhabited
input assertions need to promise read-only behavior. -/
theorem heap_lab {s t : Lbl sig Γ l k} {K : LTyR (thr N).parts Γ k}
    (e : LEqv s t) (d : D (.lab .part L (s.emb T) K)) (f : D (.lab .part L (t.emb T) K))
    (ro : ∀ γ x, (K.at γ x).Nonempty → (K.fx x).ro) : D (.eqLab b L (s.emb T) (t.emb T) K) :=
  Arguments.lift_lab e d f ro

end Silmaril.SSA.RestrictiveExits.ReadOnly

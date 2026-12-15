module

public import Silmaril.Logic.WhileInstitution.Support.Defs
public import Silmaril.Semantics.While.Syntax.Thms
import Silmaril.Proofs.Logic.WhileInstitution.Support.Transport

/-! # Structural support, renaming and fork warnings -/

public section

namespace Silmaril.Logic.WhileInstitution.Support

open Silmaril.Semantics.While
open Effects (Kind)

universe u u' v w w'
variable {ι : Type u} {κ : Type u'} {V : Type v} {X : Type w} {Y : Type w'}

@[simp] theorem mem_support (a : Occurrences ι) (x : ι) :
    x ∈ support a ↔ x ∈ a .read ∨ x ∈ a .write := List.mem_append

@[simp] theorem summarizePar_toPar (extra : X → Occurrences ι) (p : Program ι V X) :
    summarizePar extra p.toPar = summarize extra p := Syntax.Cmd.fold_toPar _ _ _ _ _ _ p

@[simp] theorem summarize_forks (extra : X → Occurrences ι) (p : Program ι V X) :
    (summarize extra p).forks = [] := by
  unfold summarize
  induction p <;> simp_all [Syntax.Cmd.fold, Summary.leaf, Summary.join, Summary.branch,
    Summary.guarded]

@[simp] theorem summarize_no_warning (extra : X → Occurrences ι) (p : Program ι V X) :
    ¬ (summarize extra p).HasWarning := by simp [Summary.HasWarning]

variable (f : ι → κ) (h : X → Y) (extra : X → Occurrences ι) (extra' : Y → Occurrences κ)

@[simp] theorem valueReads_map (e : VExpr ι V) : valueReads (e.map f) = (valueReads e).map f :=
  Proofs.Logic.WhileInstitution.Support.valueReads_map f e

@[simp] theorem guardReads_map (b : BExpr ι V) : guardReads (b.map f) = (guardReads b).map f :=
  Proofs.Logic.WhileInstitution.Support.guardReads_map f b

@[simp] theorem support_rename (a : Occurrences ι) :
    support (rename f a) = (support a).map f := List.map_append.symm

theorem atomAccesses_map (he : ∀ a, extra' (h a) = rename f (extra a)) (a : Atom ι V X) :
    atomAccesses extra' (a.map f h) = rename f (atomAccesses extra a) :=
  Proofs.Logic.WhileInstitution.Support.atomAccesses_map f h extra extra' he a

/-- Also transports the two sides of every fork, preserving their pairing. -/
theorem summarizePar_map (he : ∀ a, extra' (h a) = rename f (extra a)) (p : PProgram ι V X) :
    summarizePar extra' (p.map (Atom.map f h) (BExpr.map f)) =
      (summarizePar extra p).map f :=
  Proofs.Logic.WhileInstitution.Support.summarizePar_map f h extra extra' he p

theorem summarize_map (he : ∀ a, extra' (h a) = rename f (extra a)) (p : Program ι V X) :
    summarize extra' (p.map (Atom.map f h) (BExpr.map f)) =
      (summarize extra p).map f := by
  rw [← summarizePar_toPar, Syntax.Cmd.toPar_map, summarizePar_map f h extra extra' he,
    summarizePar_toPar]

@[simp] theorem Summary.accesses_map (s : Summary ι) (k : Kind) :
    (s.map f).accesses k = (s.accesses k).map f := rfl

@[simp] theorem Summary.support_map (s : Summary ι) :
    support (s.map f).accesses = (support s.accesses).map f := support_rename f _

/-- Direct image for either kind, including many-to-one renamings. -/
theorem Summary.mem_accesses_map (s : Summary ι) (k : Kind) (y : κ) :
    y ∈ (s.map f).accesses k ↔ ∃ x ∈ s.accesses k, f x = y := List.mem_map

theorem Summary.mem_support_map (s : Summary ι) (y : κ) :
    y ∈ support (s.map f).accesses ↔ ∃ x ∈ support s.accesses, f x = y := by
  rw [Summary.support_map, List.mem_map]

theorem Summary.mem_accesses_map_iff (hf : Function.Injective f) (s : Summary ι)
    (k : Kind) (x : ι) : f x ∈ (s.map f).accesses k ↔ x ∈ s.accesses k := by
  simp [hf.eq_iff]

theorem Summary.mem_support_map_iff (hf : Function.Injective f) (s : Summary ι) (x : ι) :
    f x ∈ support (s.map f).accesses ↔ x ∈ support s.accesses := by
  simp [hf.eq_iff]

/-! ## Static conflicts -/

theorem conflict_iff (l r : Occurrences ι) (x : ι) :
    Conflict l r x ↔ ∃ a b : Kind, a.clashes b ∧ x ∈ l a ∧ x ∈ r b := by
  unfold Conflict Effects.Kind.clashes
  rw [mem_support]
  grind [cases Kind]

theorem conflict_comm (l r : Occurrences ι) (x : ι) :
    Conflict l r x ↔ Conflict r l x := by
  simp only [Conflict, mem_support]
  grind

theorem Conflict.mem_left {l r : Occurrences ι} {x : ι} (c : Conflict l r x) :
    x ∈ support l :=
  (mem_support l x).mpr (c.elim (fun a => .inr a.1) (fun b => .inl b.1))

theorem Summary.hasWarning_iff (s : Summary ι) : s.HasWarning ↔ ∃ x, s.Warns x :=
  ⟨fun ⟨p, hp, x, _, c⟩ => ⟨x, p, hp, c⟩,
   fun ⟨x, p, hp, c⟩ => ⟨p, hp, x, c.mem_left, c⟩⟩

@[simp] theorem Summary.not_warns_leaf (a : Occurrences ι) (x : ι) :
    ¬ (Summary.leaf a).Warns x := by simp [Summary.Warns, Summary.leaf]

@[simp] theorem Summary.warns_guarded (g : BExpr ι V) (s : Summary ι) (x : ι) :
    (s.guarded g).Warns x ↔ s.Warns x := Iff.rfl

@[simp] theorem Summary.warns_join (l r : Summary ι) (x : ι) :
    (l.join r).Warns x ↔ l.Warns x ∨ r.Warns x := by
  simp [Summary.Warns, Summary.join, or_and_right, exists_or]

@[simp] theorem Summary.warns_fork (l r : Summary ι) (x : ι) :
    (l.fork r).Warns x ↔ Conflict l.accesses r.accesses x ∨ l.Warns x ∨ r.Warns x := by
  simp [Summary.Warns, Summary.fork, Summary.join, or_and_right, exists_or]

theorem summarizePar_warns_write (extra : X → Occurrences ι) (p : PProgram ι V X) (x : ι) :
    (summarizePar extra p).Warns x → x ∈ (summarizePar extra p).accesses .write := by
  unfold summarizePar
  induction p <;> simp [Syntax.PCmd.fold, Summary.branch] <;>
    simp_all [Summary.guarded, Summary.join, Summary.fork, Summary.leaf, Conflict] <;> grind

theorem conflict_rename {l r : Occurrences ι} {x : ι} (c : Conflict l r x) :
    Conflict (rename f l) (rename f r) (f x) := by
  obtain ⟨a, b, hk, hl, hr⟩ := (conflict_iff l r x).mp c
  exact (conflict_iff _ _ _).mpr ⟨a, b, hk, List.mem_map_of_mem hl, List.mem_map_of_mem hr⟩

theorem conflict_rename_iff (hf : Function.Injective f) (l r : Occurrences ι) (x : ι) :
    Conflict (rename f l) (rename f r) (f x) ↔ Conflict l r x := by
  simp [Conflict, support, rename, hf.eq_iff]

theorem Summary.warns_map {s : Summary ι} {x : ι} (hw : s.Warns x) :
    (s.map f).Warns (f x) := by
  obtain ⟨p, hp, c⟩ := hw
  exact ⟨_, List.mem_map_of_mem hp, conflict_rename f c⟩

theorem Summary.warns_map_iff (hf : Function.Injective f) (s : Summary ι) (x : ι) :
    (s.map f).Warns (f x) ↔ s.Warns x := by
  refine ⟨fun ⟨_, hp, c⟩ => ?_, Summary.warns_map f⟩
  obtain ⟨p, hm, rfl⟩ := List.mem_map.mp hp
  exact ⟨p, hm, (conflict_rename_iff f hf _ _ _).mp c⟩

theorem Summary.warns_map_in_range {s : Summary ι} {y : κ} (hw : (s.map f).Warns y) :
    ∃ x, f x = y := by
  obtain ⟨_, hp, c⟩ := hw
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hp
  exact (List.mem_map.mp ((support_rename f p.1) ▸ c.mem_left)).imp fun _ hx => hx.2

theorem Summary.warns_map_image (hf : Function.Injective f) (s : Summary ι) (y : κ) :
    (s.map f).Warns y ↔ ∃ x, s.Warns x ∧ f x = y := by
  refine ⟨fun hw => ?_, fun ⟨x, hw, e⟩ => e ▸ Summary.warns_map f hw⟩
  obtain ⟨x, rfl⟩ := Summary.warns_map_in_range f hw
  exact ⟨x, (Summary.warns_map_iff f hf s x).mp hw, rfl⟩

theorem Summary.hasWarning_map_iff (hf : Function.Injective f) (s : Summary ι) :
    (s.map f).HasWarning ↔ s.HasWarning := by
  simp only [Summary.hasWarning_iff, Summary.warns_map_image f hf]
  exact ⟨fun ⟨_, x, hw, _⟩ => ⟨x, hw⟩, fun ⟨x, hw⟩ => ⟨f x, x, hw, rfl⟩⟩

/-- No injectivity of the opaque extension map is needed. -/
theorem summarizePar_warns_map_iff (he : ∀ a, extra' (h a) = rename f (extra a))
    (hf : Function.Injective f) (p : PProgram ι V X) (x : ι) :
    (summarizePar extra' (p.map (Atom.map f h) (BExpr.map f))).Warns (f x) ↔
      (summarizePar extra p).Warns x := by
  rw [summarizePar_map f h extra extra' he, Summary.warns_map_iff f hf]

theorem summarizePar_hasWarning_map_iff (he : ∀ a, extra' (h a) = rename f (extra a))
    (hf : Function.Injective f) (p : PProgram ι V X) :
    (summarizePar extra' (p.map (Atom.map f h) (BExpr.map f))).HasWarning ↔
      (summarizePar extra p).HasWarning := by
  rw [summarizePar_map f h extra extra' he, Summary.hasWarning_map_iff f hf]

/-- Two disjoint byte assignments conflict after identifying their targets. -/
theorem merging_creates_warning :
    let p : PProgram Bool UInt8 Empty :=
      .par (.atom (.assign false (.val 7))) (.atom (.assign true (.val 9)))
    let merge : Bool → Bool := fun _ => false
    ¬ Function.Injective merge ∧ ¬ (summarizePar Empty.elim p).HasWarning ∧
      (summarizePar Empty.elim (p.map (Atom.map merge id) (BExpr.map merge))).Warns false := by
  refine ⟨fun inj => Bool.false_ne_true (inj rfl), ?_⟩
  decide

/-! ## Conditional connection to execution observations -/

theorem Summary.warns_of_conflict {s : Summary ι} {l r : Occurrences ι} {x : ι}
    (hp : (l, r) ∈ s.forks ∨ (r, l) ∈ s.forks) (c : Conflict l r x) : s.Warns x :=
  hp.elim (fun h => ⟨_, h, c⟩) (fun h => ⟨_, h, (conflict_comm l r x).mp c⟩)

variable {T R : Type} {I : Type u} {s : Summary R} {x : R}

theorem Summary.warns_of_race {e : Effects.Execution T R} (hc : s.CoversConcurrent e)
    (hr : e.Race x) : s.Warns x := by
  obtain ⟨a, b, ⟨ha, hb, hk⟩, hab⟩ := hr
  obtain ⟨l, r, hp, hl, hr⟩ := hc a b hab (ha.trans hb.symm)
  exact Summary.warns_of_conflict hp ((conflict_iff l r x).mpr ⟨_, _, hk, ha ▸ hl, hb ▸ hr⟩)

theorem Summary.raceFree_of_no_warning {o : I → Effects.Execution T R} {A : I → Prop}
    (hc : ∀ i, A i → s.CoversConcurrent (o i)) (hw : ¬ s.Warns x) : Effects.RaceFree o A x :=
  fun ⟨i, hi, hr⟩ => hw (Summary.warns_of_race (hc i hi) hr)

end Silmaril.Logic.WhileInstitution.Support

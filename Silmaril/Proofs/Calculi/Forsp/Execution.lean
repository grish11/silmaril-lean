module

public import Silmaril.Calculi.Forsp.Machine
public import Silmaril.Calculi.Forsp.Spec
import Silmaril.Proofs.Calculi.Forsp.Prefixes
import Silmaril.Proofs.Calculi.Forsp.Dispatch

public section
namespace Silmaril.Calculi.Forsp.Proofs

variable {S D P W : Type} [DecidableEq S] {rules : Rules S W} {rel : PrimSpec S D P W}
variable {c : ListConfig S D P W} {r : ListResult S D P W} {n : Nat}

theorem withinZero : Within rules rel 0 c r ↔ .more c = r := by
  constructor
  · rintro ⟨i, hi, h, _⟩
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    cases h
    rfl
  · rintro rfl
    exact ⟨0, Nat.le_refl _, .zero, .inl rfl⟩

theorem withinSucc : Within rules rel (n + 1) c r ↔
    (Step rules rel c r ∧ r.terminal) ∨
    ∃ c', Step rules rel c (.more c') ∧ Within rules rel n c' r := by
  constructor
  · rintro ⟨i, hi, h, hr⟩
    cases h with
    | zero => simp [Result.terminal] at hr
    | done h | error h => exact .inl ⟨h, True.intro⟩
    | step h hs =>
      exact .inr ⟨_, h, _, Nat.le_of_succ_le_succ hi, hs, hr.imp_left Nat.succ.inj⟩
  · rintro (⟨h, hr⟩ | ⟨_, h, i, hi, hs, hr⟩)
    · exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), single h, .inr hr⟩
    · exact ⟨i + 1, Nat.succ_le_succ hi, .step h hs, hr.imp_left (congrArg Nat.succ)⟩

variable {f : ListHandler S D P W}

theorem runIff : Within rules (graph f) n c r ↔ run rules f n c = r := by
  induction n generalizing c with
  | zero => exact withinZero
  | succ n ih =>
    rw [withinSucc, run]
    simp only [stepIff, ih]
    cases step rules f c <;> cases r <;> simp [Result.terminal]

theorem moreIff {d : ListConfig S D P W} :
    Runs rules (graph f) n c (.more d) ↔ run rules f n c = .more d := by
  rw [← runIff]
  simp [Within, Result.terminal]

theorem terminalIff (hr : r.terminal) :
    (∃ i, i ≤ n ∧ Runs rules (graph f) i c r) ↔ run rules f n c = r := by
  rw [← runIff]
  simp [Within, hr]

theorem runAdd {E K : Type} [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]
    (rules : Rules S W) (h : Handler S D P E K W) (i j : Nat) (c : Config S D P E K W) :
    run rules h (i + j) c = match run rules h i c with
      | .more c' => run rules h j c'
      | r => r := by
  induction i generalizing c with
  | zero => simp [run]
  | succ i ih =>
    rw [Nat.succ_add, run, run]
    cases step rules h c <;> simp [ih]

theorem divergesIff : Diverges rules (graph f) c ↔
    ∀ n, ∃ d, run rules f n c = .more d := by
  constructor
  · rintro ⟨path, rfl, h⟩ n
    have reaches : ∀ i, Runs rules (graph f) i (path 0) (.more (path i)) := by
      intro i
      induction i with
      | zero => exact .zero
      | succ i ih => exact append ih (single (h i))
    exact ⟨_, moreIff.mp (reaches n)⟩
  · intro h
    let path := fun i => match run rules f i c with
      | .more d => d
      | _ => c
    have reaches (i) : run rules f i c = .more (path i) := by
      obtain ⟨d, hd⟩ := h i
      simp [path, hd]
    refine ⟨path, rfl, fun i => stepIff.mpr ?_⟩
    have h' := reaches (i + 1)
    rw [runAdd, reaches i] at h'
    cases hs : step rules f (path i) <;> simp [run, hs] at h'
    exact congrArg Result.more h'

end Silmaril.Calculi.Forsp.Proofs

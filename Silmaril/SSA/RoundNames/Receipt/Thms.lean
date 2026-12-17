module

public import Silmaril.SSA.RoundNames.Receipt.Defs
public import Silmaril.SSA.RoundNames.Access.Thms
public import Silmaril.SSA.PoolScripts.History.Thms
import Silmaril.Proofs.SSA.RoundNames.Receipt.Patch
import Silmaril.Proofs.SSA.RoundNames.Receipt.Replay
import Silmaril.Proofs.SSA.RoundNames.Receipt.Steps

/-! Actual receipts on the source side of Neel Krishnaswami's SC pool order.
The decisive coverage test is at the edited start. -/

public section
namespace SSA.Pool.RoundNames.Receipt
open _root_.SSA Nom SepAlg Pool PoolTraces.History
open scoped Pointwise ProdAlg

variable {A F X : Type} [DecidableEq A] [Infinite A] {S : ActSig} [Nominal A F]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S (Heap A)} {sem : F → Set (Part A (Heap A) F)}
  {E : Env A (Heap A) F X}

variable {w : A} {keys : Set (Slot A)} {T U : Tbl A (Heap A) F}
  {σ : Cfg A S (Heap A) F X} {g g' z : Part A (Heap A) F}

/-- A named pool and observer bound the support of any fitting heap product. -/
theorem heap_known [MulAction (FinPerm A) E.Q] {D : Finset A} {q : E.Q}
    (known : Known E D σ q) (fit : FitsAt sem σ (E.part q) z) : supp z.1 ⊆ D :=
  Proofs.heap_known known fit

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
/-- Simultaneous payload and frame edits preserve fit and the layout of the whole. -/
theorem Patch.fits (h : Patch sem w keys σ.toTbl U) (frame : SameLayout g g')
    (fit : FitsAt sem σ g z) :
    ∃ z', FitsAt sem (σ.withTbl U) g' z' ∧ SameLayout z z' :=
  Proofs.patch_fits h frame fit

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
/-- A direct disclosure through an exempt slot survives any such edit. -/
theorem Exposed.access (h : Patch sem w keys T σ.toTbl) (frame : SameLayout g g')
    (hit : Exposed keys w T g) (fit : Fits sem σ g') : Access sem w σ.toTbl g' :=
  Proofs.exposed_access h frame hit fit

variable {x y : PoolScripts.Whole S E} {es : List (Event E)} {ts : List (Turn A S F X)}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Forget the private schedule. -/
theorem Logged.along (h : Logged M sem E es ts x y) : Along M sem E es x y :=
  Proofs.along h

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Every literal finite history has at least one private schedule. -/
theorem log (h : Along M sem E es x y) : ∃ ts, Logged M sem E es ts x y :=
  Proofs.log h

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
/-- An unaltered outside step is sufficient when neither direction transfers w. -/
theorem Outside.keep {e : Event E} (off : w ∉ e.label.given) (clean : w ∉ deposited e.label) :
    Outside sem w keys S E id e :=
  Proofs.keep off clean

/-- Include the last stretch of private steps after the last public line.
The recording fixes the cursors. It need not fix a unique private schedule. -/
theorem log_recording {s : PoolScripts.Script A (Heap A) F X}
    {xs : ℕ → PoolScripts.Core A S (Heap A) F X} {q : ℕ → PoolScripts.Side S E}
    {v : PoolScripts.Core A S (Heap A) F X} {D : Finset A} {n : ℕ}
    (rc : PoolScripts.Recording M sem E s xs q) (active : ∀ i < n, s.active i)
    (tailSteps : PoolScripts.Steps M sem (s.frame n) (xs n) v) :
    ∃ ts, Logged M sem (s.test D) (s.history D (fun π => ∀ a ∈ D, π a = a) n) ts
      ((xs 0).withEnv (s.atPos D 0)) (v.withEnv (s.atPos D n)) :=
  log (PoolScripts.Recording.along (fun _ _ => rfl) rc active tailSteps)

variable {H : Env A (Heap A) F X} [MulAction (FinPerm A) E.Q] [MulAction (FinPerm A) H.Q]
  {f : E.Q → H.Q}

/-- Replay a receipt-free prefix with the same private endpoint and scheduler
reservation. Only the table, outside states and public letters can differ. -/
theorem Logged.replay (pers : ∀ a, M.PersAct a) (h : Logged M sem E es ts x y)
    (edit : Patch sem w keys x.2.1.toTbl U) (frame : SameLayout (E.part x.2.2) (H.part (f x.2.2)))
    (known : Known E x.1 x.2.1 x.2.2) (other : Known H x.1 (x.2.1.withTbl U) (f x.2.2))
    (initial : Fits sem x.2.1 (E.part x.2.2))
    (safe : ∀ v, (sys M sem E).Reach x v → ¬ LFault M sem v.1 v.2.1)
    (outside : ∀ e ∈ es, Outside sem w keys S H f e) (none : ∀ t ∈ ts, ¬ t.took sem w) :
    ∃ V word, Along M sem H word (x.1, x.2.1.withTbl U, f x.2.2) (y.1, y.2.1.withTbl V, f y.2.2) ∧
      Patch sem w keys y.2.1.toTbl V ∧ SameLayout (E.part y.2.2) (H.part (f y.2.2)) ∧
      Fits sem (y.2.1.withTbl V) (H.part (f y.2.2)) ∧ ∀ e ∈ word, w ∉ deposited e.label :=
  Proofs.replay pers h edit frame known other initial safe outside none

variable {D d : Finset A} {tid : A} {q : E.Q} {p : Part A (Heap A) F}
  {c c' : Tree (thrSigF A F S).R X} {o : Option F} {Sp : Finset A → Set (Part A (Heap A) F)}

/-- A disclosure forces a receipt by an actor of this very source schedule.
Only finite coverage at the edited start is required. -/
theorem covers_took (pers : ∀ a, M.PersAct a) (invent : M.NoInvent)
    (valid : ValidRuns M sem (fun _ => Set.univ) Sp d c p)
    (valid' : ValidRuns M sem (fun _ => Set.univ) Sp d c' p)
    (more : d ⊆ D) (mem : w ∈ D) (start : Start E D T tid p o q)
    (fit : Fits sem (Cfg.one T tid c p o) (E.part q)) (stop : StopOk sem Sp o)
    (apart : Apart w (Cfg.one T tid c' p o))
    (path : Logged M sem E es ts (D, Cfg.one T tid c p o, q) y)
    (exposed : Exposed keys w y.2.1.toTbl (E.part y.2.2))
    (edit : Patch sem w keys T U) (clear : ¬ Stored w U)
    (second : Start H D U tid p o (f q)) (frame : SameLayout (E.part q) (H.part (f q)))
    (outside : ∀ e ∈ es, Outside sem w keys S H f e)
    (cover : CoversAt M sem D (Cfg.one U tid c p o) (Cfg.one U tid c' p o) (H.part (f q))) :
    ∃ t ∈ ts, t.took sem w :=
  Proofs.covers_took pers invent valid valid' more mem start fit stop apart path exposed
    edit clear second frame outside cover

/-- The uniform order supplies the coverage test at the edited start. -/
theorem leR_took (pers : ∀ a, M.PersAct a) (invent : M.NoInvent)
    (ord : LeR M sem Sp d c c' p) (more : d ⊆ D) (mem : w ∈ D)
    (start : Start E D T tid p o q) (fit : Fits sem (Cfg.one T tid c p o) (E.part q))
    (stop : StopOk sem Sp o) (apart : Apart w (Cfg.one T tid c' p o))
    (path : Logged M sem E es ts (D, Cfg.one T tid c p o, q) y)
    (exposed : Exposed keys w y.2.1.toTbl (E.part y.2.2))
    (edit : Patch sem w keys T U) (clear : ¬ Stored w U)
    (second : Start H D U tid p o (f q)) (frame : SameLayout (E.part q) (H.part (f q)))
    (outside : ∀ e ∈ es, Outside sem w keys S H f e) :
    ∃ t ∈ ts, t.took sem w :=
  Proofs.leR_took pers invent ord more mem start fit stop apart path exposed edit clear second frame outside

end SSA.Pool.RoundNames.Receipt

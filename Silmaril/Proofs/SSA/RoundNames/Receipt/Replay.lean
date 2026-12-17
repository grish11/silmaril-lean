module

public import Silmaril.SSA.RoundNames.Receipt.Defs
import Silmaril.SSA.RoundNames.Access.Thms
import Silmaril.SSA.PoolScripts.History.Thms
import Silmaril.Proofs.SSA.RoundNames.Receipt.Actions
import Silmaril.Proofs.SSA.RoundNames.Receipt.Patch
import Silmaril.Proofs.SSA.RoundNames.Receipt.Steps

namespace SSA.Pool.RoundNames.Receipt.Proofs
open _root_.SSA Nom SepAlg Pool PoolTraces.History
open scoped Pointwise ProdAlg

variable {A F X : Type} [DecidableEq A] [Infinite A] {S : ActSig} [Nominal A F]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S (Heap A)} {sem : F → Set (Part A (Heap A) F)}
  {E : Env A (Heap A) F X}

variable {w : A} {keys : Set (Slot A)} {T U : Tbl A (Heap A) F}
  {σ : Cfg A S (Heap A) F X} {g g' z : Part A (Heap A) F}

variable {x y : PoolScripts.Whole S E} {es : List (Event E)} {ts : List (Turn A S F X)}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Concatenate both histories at a common native state. -/
public theorem trans {v : PoolScripts.Whole S E} {fs : List (Event E)} {us : List (Turn A S F X)}
    (first : Logged M sem E es ts x y) (last : Logged M sem E fs us y v) :
    Logged M sem E (es ++ fs) (ts ++ us) x v := by
  induction last with
  | refl => simpa using first
  | step _ fit act dis ih =>
    rw [← List.append_assoc]
    exact .step (ih first) fit act dis
  | move e _ mv ih =>
    rw [← List.append_assoc]
    exact .move e (ih first) mv

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
public theorem along (h : Logged M sem E es ts x y) : Along M sem E es x y := by
  induction h with
  | refl => exact .refl _
  | step _ fit act dis ih => exact .step ih (.mk fit act dis)
  | move e _ mv ih => exact .move e ih mv

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
public theorem log (h : Along M sem E es x y) : ∃ ts, Logged M sem E es ts x y := by
  induction h with
  | refl => exact ⟨[], .refl _⟩
  | step _ s ih =>
    obtain ⟨_, pre⟩ := ih
    cases s with
    | mk fit act dis => exact ⟨_, .step pre fit act dis⟩
  | move e _ mv ih =>
    obtain ⟨_, pre⟩ := ih
    exact ⟨_, .move e pre mv⟩

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
public theorem keep {e : Event E} (off : w ∉ e.label.given) (clean : w ∉ deposited e.label) :
    Outside sem w keys S E id e := by
  intro σ τ U N h rd mv
  obtain ⟨_, mv', next⟩ := move h mv off
  exact ⟨_, _, rd, mv', next, ⟨rfl, rfl⟩, clean⟩

variable {H : Env A (Heap A) F X} [MulAction (FinPerm A) E.Q] [MulAction (FinPerm A) H.Q]
  {f : E.Q → H.Q}

public theorem replay (pers : ∀ a, M.PersAct a) (h : Logged M sem E es ts x y)
    (edit : Patch sem w keys x.2.1.toTbl U) (frame : SameLayout (E.part x.2.2) (H.part (f x.2.2)))
    (known : Known E x.1 x.2.1 x.2.2) (other : Known H x.1 (x.2.1.withTbl U) (f x.2.2))
    (initial : Fits sem x.2.1 (E.part x.2.2))
    (safe : ∀ v, (sys M sem E).Reach x v → ¬ LFault M sem v.1 v.2.1)
    (outside : ∀ e ∈ es, Outside sem w keys S H f e) (none : ∀ t ∈ ts, ¬ t.took sem w) :
    ∃ V word, Along M sem H word (x.1, x.2.1.withTbl U, f x.2.2) (y.1, y.2.1.withTbl V, f y.2.2) ∧
      Patch sem w keys y.2.1.toTbl V ∧ SameLayout (E.part y.2.2) (H.part (f y.2.2)) ∧
      Fits sem (y.2.1.withTbl V) (H.part (f y.2.2)) ∧ ∀ e ∈ word, w ∉ deposited e.label := by
  induction h with
  | refl =>
    obtain ⟨_, fit⟩ := initial
    obtain ⟨_, fit', _⟩ := patch_fits edit frame fit
    exact ⟨U, [], .refl _, edit, frame, ⟨_, fit'⟩, by simp⟩
  | @step es ts x D σ q t B N τ z pre fit act dis ih =>
    obtain ⟨V, word, path, rel, same, _, clean⟩ := ih edit frame known other initial safe outside
      (fun t ht => none t (List.mem_append_left _ ht))
    have r := reach_iff.mpr ⟨_, along pre⟩
    have k := Known.reach Heap.w1 r known
    have k' := Known.reach Heap.w1 (reach_iff.mpr ⟨_, path⟩) other
    obtain ⟨z', fit', layout⟩ := patch_fits rel same fit
    have old : supp z.1 ⊆ D := heap_known k fit
    have now : supp z'.1 ⊆ D := heap_known k' fit'
    have fresh := dis.mono_right Finset.subset_union_left
    obtain ⟨V', N', next, eq, patch⟩ := step pers rel same fit fit' layout k.pool old now (safe _ r)
      act fresh (none _ (by simp))
    have fr : Disjoint B (D ∪ supp z'.1) := by rwa [Finset.union_eq_left.mpr now]
    have edge := Along.step path (.mk fit' next fr)
    have total : D ∪ N' ∪ supp z'.1 = D ∪ N ∪ supp z.1 := by
      rw [Finset.union_eq_left.mpr (now.trans Finset.subset_union_left), eq,
        Finset.union_eq_left.mpr (old.trans Finset.subset_union_left)]
    erw [total] at edge
    exact ⟨V', word, edge, patch, same, next.fits ⟨_, fit'⟩, clean⟩
  | move e pre mv ih =>
    obtain ⟨V, word, path, rel, same, _, clean⟩ := ih edit frame known other initial safe
      (fun e he => outside e (List.mem_append_left _ he)) none
    have k := Known.reach Heap.w1 (reach_iff.mpr ⟨_, along pre⟩) known
    have k' := Known.reach Heap.w1 (reach_iff.mpr ⟨_, path⟩) other
    have rule := outside e (by simp)
    cases mv with
    | @mk D σ τ q q' B N l z fit info mv after dis =>
      rw [info.2] at rule
      obtain ⟨l', V', rd, mv', patch, same', off⟩ := rule σ τ V N rel info.1 mv
      obtain ⟨z', fit', _⟩ := patch_fits rel same fit
      obtain ⟨_, hz⟩ := after
      obtain ⟨_, hz', _⟩ := patch_fits patch same' hz
      have old : supp z.1 ⊆ D := heap_known k fit
      have now : supp z'.1 ⊆ D := heap_known k' fit'
      have fr : Disjoint B (D ∪ supp z'.1) := by
        rw [Finset.union_eq_left.mpr now]
        exact dis.mono_right Finset.subset_union_left
      let e' : Event H := ⟨f q, B, l', e.mark, f q'⟩
      have edge := Along.move e' path (.mk fit' ⟨rd, rfl⟩ mv' ⟨_, hz'⟩ fr)
      have total : D ∪ N ∪ supp z'.1 = D ∪ N ∪ supp z.1 := by
        rw [Finset.union_eq_left.mpr (now.trans Finset.subset_union_left),
          Finset.union_eq_left.mpr (old.trans Finset.subset_union_left)]
      erw [total] at edge
      refine ⟨V', _, edge, patch, same', ⟨_, hz'⟩, fun a ha => ?_⟩
      rcases List.mem_append.mp ha with prev | last
      · exact clean _ prev
      · rw [List.mem_singleton.mp last]; exact off

variable {D d : Finset A} {tid : A} {q : E.Q} {p : Part A (Heap A) F}
  {c c' : Tree (thrSigF A F S).R X} {o : Option F} {Sp : Finset A → Set (Part A (Heap A) F)}

public theorem covers_took (pers : ∀ a, M.PersAct a) (invent : M.NoInvent)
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
    ∃ t ∈ ts, t.took sem w := by
  by_contra! none
  have tree := valid.sup.mono (Finset.coe_subset.mpr more)
  have safe := valid.runs E D q tid T o more start stop fit
  obtain ⟨V, word, run, rel, shape, done, clean⟩ :=
    replay pers path edit frame (start.known tree) (second.known tree) fit
      (fun y hy => (safe y.1 y.2.1 y.2.2 hy).nofault) outside none
  have hit := exposed_access (σ := y.2.1.withTbl V) rel shape exposed done
  obtain ⟨_, whole⟩ := fit
  obtain ⟨_, init, _⟩ := patch_fits (σ := Cfg.one T tid c p o) edit frame whole
  rcases covers_access Heap.w1 pers invent cover valid' more second stop ⟨_, init⟩ apart mem run hit with
    stored | ⟨e, used, sent⟩
  · exact clear stored
  · exact clean e used sent

public theorem leR_took (pers : ∀ a, M.PersAct a) (invent : M.NoInvent)
    (ord : LeR M sem Sp d c c' p) (more : d ⊆ D) (mem : w ∈ D)
    (start : Start E D T tid p o q) (fit : Fits sem (Cfg.one T tid c p o) (E.part q))
    (stop : StopOk sem Sp o) (apart : Apart w (Cfg.one T tid c' p o))
    (path : Logged M sem E es ts (D, Cfg.one T tid c p o, q) y)
    (exposed : Exposed keys w y.2.1.toTbl (E.part y.2.2))
    (edit : Patch sem w keys T U) (clear : ¬ Stored w U)
    (second : Start H D U tid p o (f q)) (frame : SameLayout (E.part q) (H.part (f q)))
    (outside : ∀ e ∈ es, Outside sem w keys S H f e) :
    ∃ t ∈ ts, t.took sem w := by
  refine covers_took pers invent ord.valid ord.valid' more mem start fit stop apart path exposed edit clear
    second frame outside ?_
  intro G _ s s' named state eq reach
  obtain ⟨_, whole⟩ := fit
  obtain ⟨_, init, _⟩ := patch_fits (σ := Cfg.one T tid c p o) edit frame whole
  have initial : Fits sem (Cfg.one U tid c p o) (G.part s) := by rw [eq]; exact ⟨_, init⟩
  exact ord.shows.covers G D s tid U o more ⟨named, second.id, second.tbl, second.part, second.tok, state⟩
    stop initial s' reach

open PoolScripts

public theorem script_took {s : Script A (Heap A) F X} {K : Finset A} {n : ℕ} {v : Core A S (Heap A) F X}
    (pers : ∀ a, M.PersAct a) (invent : M.NoInvent) (ord : LeR M sem Sp d c c' p)
    (more : d ⊆ D) (mem : w ∈ D) (visible : Visible s K) (reserve : K ⊆ D)
    (idMem : tid ∈ D) (table : Supports (↑D : Set A) T) (part : supp p ⊆ D)
    (token : ∀ Q, o = some Q → supp Q ⊆ D) (stop : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T tid c p o) (s.frame 0)) (apart : RoundNames.Apart w (Cfg.one T tid c' p o))
    (path : Logged M sem (s.test K) (s.history K (fun π => ∀ a ∈ K, π a = a) n) ts
      (D, Cfg.one T tid c p o, s.atPos K 0) (v.withEnv (s.atPos K n)))
    (exposed : Exposed keys w v.2.toTbl (s.frame n))
    (edit : Patch sem w keys T U) (clear : ¬ Stored w U) (bound : Supports (↑D : Set A) U)
    (lines : ∀ i < n, w ∉ (s.line i).label.given ∧ w ∉ deposited (s.line i).label) :
    ∃ t ∈ ts, t.took sem w := by
  have start : Start (s.test K) D T tid p o (s.atPos K 0) :=
    ⟨visible.named.mono reserve, idMem, table, part, token,
      (supports_at (i := 0) visible.initial).mono (Finset.coe_subset.mpr reserve)⟩
  have second : Start (s.test K) D U tid p o (s.atPos K 0) :=
    ⟨start.env, idMem, bound, part, token, start.state⟩
  refine leR_took (f := id) pers invent ord more mem start fit stop apart path exposed edit clear
    second ⟨rfl, rfl⟩ ?_
  intro e he
  obtain ⟨i, lt, rfl⟩ := Script.mem_history.mp he
  exact keep (lines i lt).1 (lines i lt).2

end SSA.Pool.RoundNames.Receipt.Proofs

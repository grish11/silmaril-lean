module

public import Silmaril.SSA.RoundNames.Receipt.Defs

namespace SSA.Pool.RoundNames.Receipt.Proofs
open _root_.SSA Nom SepAlg Pool PoolTraces.History
open scoped Pointwise ProdAlg

variable {A F X : Type} [DecidableEq A] [Infinite A] {S : ActSig} [Nominal A F]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S (Heap A)} {sem : F → Set (Part A (Heap A) F)}
  {E : Env A (Heap A) F X}

variable {w : A} {keys : Set (Slot A)} {T U : Tbl A (Heap A) F}
  {σ : Cfg A S (Heap A) F X} {g g' z : Part A (Heap A) F}

public theorem thIns (h : Patch sem w keys T U) (a : A) (v : F × ThrE (Part A (Heap A) F)) :
    Patch sem w keys (T.thIns a v) (U.thIns a v) := by
  refine ⟨h.locks, fun b => ?_⟩
  by_cases eq : b = a
  · left; simp [Tbl.thIns, eq]
  · simpa [Tbl.thIns, eq] using h.threads b

private theorem thDel (h : Patch sem w keys T U) (a : A) :
    Patch sem w keys (T.thDel a) (U.thDel a) := by
  refine ⟨h.locks, fun b => ?_⟩
  by_cases eq : b = a
  · left; simp [Tbl.thDel, eq]
  · simpa [Tbl.thDel, eq] using h.threads b

private theorem lkIns (h : Patch sem w keys T U) (a : A) (v : F × LockE (Part A (Heap A) F)) :
    Patch sem w keys (T.lkIns a v) (U.lkIns a v) := by
  refine ⟨fun b => ?_, h.threads⟩
  by_cases eq : b = a
  · left; simp [Tbl.lkIns, eq]
  · simpa [Tbl.lkIns, eq] using h.locks b

private theorem lkDel (h : Patch sem w keys T U) (a : A) :
    Patch sem w keys (T.lkDel a) (U.lkDel a) := by
  refine ⟨fun b => ?_, h.threads⟩
  by_cases eq : b = a
  · left; simp [Tbl.lkDel, eq]
  · simpa [Tbl.lkDel, eq] using h.locks b

public theorem thread (h : Patch sem w keys T U) {a : A} {v : Option (F × ThrE (Part A (Heap A) F))}
    (old : T.th.val a = v) (ok : ∀ Q p, v = some (Q, .stopped p) → w ∉ supp p) : U.th.val a = v := by
  rcases h.threads a with eq | ⟨Q, p, _, hit, _, _, has, _⟩
  · exact eq.trans old
  · exact (ok Q p (old.symm.trans hit) has).elim

private theorem lock (h : Patch sem w keys T U) {a : A} {v : Option (F × LockE (Part A (Heap A) F))}
    (old : T.lk.val a = v) (ok : ∀ Q p, v = some (Q, .free p) → w ∉ supp p) : U.lk.val a = v := by
  rcases h.locks a with eq | ⟨Q, p, _, hit, _, _, has, _⟩
  · exact eq.trans old
  · exact (ok Q p (old.symm.trans hit) has).elim

public theorem action (h : Patch sem w keys T U) {T'} {l : Lbl A (Heap A) F}
    (act : TAct sem T g l T' g') (miss : w ∉ l.given) :
    ∃ U', TAct sem U g l U' g' ∧ Patch sem w keys T' U' := by
  cases act with
  | fork a Q absent j =>
    exact ⟨_, .fork a Q (thread h absent (by simp)) j, thIns h _ _⟩
  | stop a Q p run ok j =>
    exact ⟨_, .stop a Q p (thread h run (by simp)) ok j, thIns h _ _⟩
  | join a Q p j hit k =>
    exact ⟨_, .join a Q p j (thread h hit (by rintro _ _ e; cases e; exact miss)) k, thDel h _⟩
  | detach a Q e j ok hit empty =>
    have here := thread h hit (by
      rintro _ _ eq; cases eq
      change _ = emp at empty
      simp only [ThrE.part] at empty
      simp [empty, NomSepAlg.supp_emp])
    exact ⟨_, .detach a Q e j ok here empty, thDel h _⟩
  | newlock a Q p precise absent ok j k =>
    exact ⟨_, .newlock a Q p precise (lock h absent (by simp)) ok j k, lkIns h _ _⟩
  | acquire a cl p unheld j hit k add =>
    exact ⟨_, .acquire a cl p unheld j (lock h hit (by rintro _ _ e; cases e; exact miss)) k add,
      lkIns h _ _⟩
  | release a cl p held j hit ok k add =>
    exact ⟨_, .release a cl p held j (lock h hit (by simp)) ok k add, lkIns h _ _⟩
  | destroy a Q p j hit k =>
    exact ⟨_, .destroy a Q p j (lock h hit (by rintro _ _ e; cases e; exact miss)) k, lkDel h _⟩

private theorem envAction (h : Patch sem w keys T U) {T'} {l : Lbl A (Heap A) F}
    (act : EAct sem T g l T' g') (miss : w ∉ l.given) :
    ∃ U', EAct sem U g l U' g' ∧ Patch sem w keys T' U' := by
  cases act with
  | fork a Q act j =>
    obtain ⟨_, doIt, next⟩ := action h act miss
    exact ⟨_, .fork a Q doIt j, next⟩
  | stop a Q p j run act =>
    obtain ⟨_, doIt, next⟩ := action h act miss
    exact ⟨_, .stop a Q p j (thread h run (by simp)) doIt, next⟩
  | gone a Q p j absent ok => exact ⟨_, .gone a Q p j (thread h absent (by simp)) ok, h⟩
  | node plain act =>
    obtain ⟨_, doIt, next⟩ := action h act miss
    exact ⟨_, .node plain doIt, next⟩

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
public theorem move (h : Patch sem w keys σ.toTbl U) {τ l}
    (mv : Move sem σ g l τ g') (miss : w ∉ l.given) :
    ∃ U', Move sem (σ.withTbl U) g l (τ.withTbl U') g' ∧ Patch sem w keys τ.toTbl U' := by
  cases mv with
  | quiet eq => exact ⟨_, .quiet eq, h⟩
  | cont hit j k => exact ⟨_, .cont hit j k, h⟩
  | node act dis =>
    obtain ⟨_, doIt, next⟩ := envAction h act miss
    exact ⟨_, .node doIt dis, next⟩

end SSA.Pool.RoundNames.Receipt.Proofs

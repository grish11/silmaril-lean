module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Cons.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolEnv.Thms

/-!
# A pool with release/acquire histories and an open environment

Neel Krishnaswami's *ssa-v2*, `notes/concurrent/ra/proofs.md` at b387723,
poses RA-O. This extension keeps his control and token rules and adds
history and view transfers to his open pool. See the accompanying README.
-/

@[expose] public section

namespace SSA.RAV.OpenPool

open Pool Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W U F X : Type} [NomSepAlg A W] [NomSepAlg A U] [Nominal A F] [Nominal A X]
  {M : Machine A S W}

/-- A memory and a view at each ownership slot, including the environment.
Only occupied slots enter the product. -/
abbrev Store (A U : Type) := Slot A → U × RA.View A

/-- The SC memory coordinate in each slot. -/
def footprint (s : Cfg A S W F X) (g : Part A W F) (i : Slot A) : W :=
  (s.part g i).1

/-- Each history is over the specified memory, current at its *own*
view, and uses only known names. -/
structure Current (H : Over M U) (D : Finset A) (w : W) (x : U × RA.View A) : Prop where
  erase : H.erase x.1 = w
  cur : H.Cur x.2 x.1
  mem : supp (𝔸 := A) x.1 ⊆ D
  view : supp (𝔸 := A) x.2 ⊆ D

/-- Pointwise consistency of a store. -/
def Aligned (H : Over M U) (D : Finset A) (f : Slot A → W) (r : Store A U) : Prop :=
  ∀ i, Current H D (f i) (r i)

/-- Direction of transfer at a synchronization boundary. -/
inductive Flow (A : Type) where
  | idle
  | send (src dst : Slot A)
  | take (dst src : Slot A)
  | quiet

/-- Split the actual history and copy its view, or join two histories
and take the supremum of their views. Only a quiet environment move
can replace a history. Uninvolved slots stay unchanged. -/
inductive Transfer : Flow A → Store A U → Store A U → Prop where
  | idle (r) : Transfer .idle r r
  | send {r i j x y} : i ≠ j → (r j).1 = emp → Join x y (r i).1 →
      Transfer (.send i j) r
        (Function.update (Function.update r j (y, (r i).2)) i (x, (r i).2))
  | take {r i j x} : i ≠ j → Join (r i).1 (r j).1 x →
      Transfer (.take i j) r
        (Function.update (Function.update r j (emp, RA.View.zero)) i (x, (r i).2 ⊔ (r j).2))
  | quiet {r x V} : (r .env).2 ≤ V → Transfer .quiet r (Function.update r .env (x, V))

/-- Which two slots synchronize at a thread node? The fresh name
is determined by the singleton binder of a fork or a new lock. -/
def nodeFlow (s : Cfg A S W F X) (t : A) (B : Finset A) (f : Flow A) :
    (k : ThrKind.{0}) → ThrKind.ArgF A F k → Prop
  | .fork, _ => ∃ a, B = {a} ∧ f = .send (.thr t) (.thr a)
  | .stop, _ => f = if t ∈ s.th.dom then .send (.thr t) (.ent t) else .take .rest (.thr t)
  | .join, a => f = .take (.thr t) (.ent a)
  | .detach, _ => f = .idle
  | .newlock, _ => ∃ a, B = {a} ∧ f = .send (.thr t) (.lock a)
  | .acquire, a => f = .take (.thr t) (.lock a)
  | .release, a => f = .send (.thr t) (.lock a)
  | .destroy, a => f = .take (.thr t) (.lock a)

/-- Only returns and synchronization nodes have a control transfer. -/
inductive Control (s : Cfg A S W F X) (t : A) (B : Finset A) : Flow A → Prop where
  | ret {x p} : s.pool.val t = some (Tree.ret x, p) → Control s t B (.send (.thr t) (.out t))
  | node {k v κ p f} : s.pool.val t = some (Tree.node ⟨.inr k, v⟩ κ, p) →
      nodeFlow s t B f k v → Control s t B f

/-- The environment has a single aggregate part. Its node moves
synchronize with the same table entries as thread moves. -/
def envFlow (s : Cfg A S W F X) : MvLbl A W F X → Flow A
  | .quiet => .quiet
  | .cont t _ _ _ => .take .env (.out t)
  | .node (.fork ..) | .node (.detach ..) => .idle
  | .node (.stop a _) => if a ∈ s.th.dom then .send .env (.ent a) else .idle
  | .node (.join a _) => .take .env (.ent a)
  | .node (.acquire l _) | .node (.destroy l _) => .take .env (.lock l)
  | .node (.newlock l ..) | .node (.release l _) => .send .env (.lock l)

end SSA.RAV.OpenPool

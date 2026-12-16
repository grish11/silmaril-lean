module

public import Silmaril.SSA.Krishnaswami.Par.Merge.Thms
public import Silmaril.SSA.Krishnaswami.Par.AlongNom.Thms

/-!
# Steps and changing frames in Neel Krishnaswami's SSA machine

Silmaril definitions for *ssa-v2*, `notes/lab-assertions-par.md` §§7.5–7.6.
See `NOTICES/KrishnaswamiSSA` for attribution and source revision.
-/

@[expose] public section
universe u
namespace SSA.MergeRuns
open Nom SepAlg Machine

/-- The frames compatible with an owned part. -/
def room {W : Type*} [SepAlg W] (h : W) : Set W := {g | ∃ w, Join h g w}

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  (M : Machine 𝔸 S W)

/-- A particular machine step available in every frame to which it can be moved.
The empty frame gives the step on the part alone. -/
def Mobile (c : Tree S.R X) (h : W) (B : Finset 𝔸) (e : Tree S.R X) (k : W) : Prop :=
  ∀ {g v w}, Join h g v → Join k g w → Disjoint B (supp g) → M.Step c v B e w

/-- A finite path of thread steps with pairwise disjoint private names. The list
includes both endpoints. There is no safety requirement on the last tree. -/
inductive Path : Tree S.R X → W → Finset 𝔸 → Tree S.R X → W → List W → Prop
  | refl (c : Tree S.R X) (h : W) : Path c h ∅ c h [h]
  | step {c d e : Tree S.R X} {h i k : W} {B B' : Finset 𝔸} {hs : List W} :
      Mobile M c h B d i → Disjoint B B' → Path d i B' e k (i :: hs) →
      Path c h (B ∪ B') e k (h :: i :: hs)

/-- The environment states and the name set and mark of each move, in order. -/
inductive Walk (E : Env 𝔸 W) : E.Q → Finset 𝔸 → E.Q → List E.Q → List (Finset 𝔸 × Bool) → Prop
  | refl (q : E.Q) : Walk E q ∅ q [q] []
  | move {q p r : E.Q} {N N' : Finset 𝔸} {acc : Bool} {qs : List E.Q}
      {ms : List (Finset 𝔸 × Bool)} :
      E.move q N acc p → Disjoint N N' → Walk E p N' r (p :: qs) ms →
      Walk E q (N ∪ N') r (q :: p :: qs) ((N, acc) :: ms)

/-- An `ARuns` derivation recording the successive parts and the environment walk.
The initial frame must fit, even on a run of length zero. -/
inductive Trace (E : Env 𝔸 W) :
    Finset 𝔸 → Tree S.R X → W → E.Q → Finset 𝔸 → Finset 𝔸 → Tree S.R X → W → E.Q →
      List W → List E.Q → List (Finset 𝔸 × Bool) → Prop
  | refl (D : Finset 𝔸) (c : Tree S.R X) {h : W} {q : E.Q} :
      E.Fits h q → Trace E D c h q ∅ ∅ c h q [h] [q] []
  | step {D B B' N : Finset 𝔸} {c d e : Tree S.R X} {h i k v w : W} {q r : E.Q}
      {hs : List W} {qs : List E.Q} {ms : List (Finset 𝔸 × Bool)} :
      Join h (E.frame q) v → M.Step c v B d w → Join i (E.frame q) w → Disjoint B D →
      Trace E (D ∪ B) d i q B' N e k r (i :: hs) (q :: qs) ms →
      Trace E D c h q (B ∪ B') N e k r (h :: i :: hs) (q :: qs) ms
  | move {D B N N' : Finset 𝔸} {c e : Tree S.R X} {h k w : W} {q p r : E.Q}
      {acc : Bool} {hs : List W} {qs : List E.Q} {ms : List (Finset 𝔸 × Bool)} :
      E.Fits h q → E.move q N acc p → Join h (E.frame p) w →
      Disjoint N D → Disjoint N (supp h) →
      Trace E (D ∪ N) c h p B N' e k r (h :: hs) (p :: qs) ms →
      Trace E D c h q B (N ∪ N') e k r (h :: hs) (q :: p :: qs) ((N, acc) :: ms)

/-- Reach a node whose next action faults at environment state `r`.
Blocked actions have a defined empty outcome set and do not count. -/
def FaultAt (E : Env 𝔸 W) (D : Finset 𝔸) (c : Tree S.R X) (h : W) (q r : E.Q) : Prop :=
  ∃ B N e k w a κ, M.ARuns E D c h q B N e k r ∧
    Join k (E.frame r) w ∧ e = Tree.node a κ ∧ M.step a w = none

end SSA.MergeRuns

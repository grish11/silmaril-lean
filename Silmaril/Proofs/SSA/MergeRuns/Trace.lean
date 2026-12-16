module

public import Silmaril.SSA.MergeRuns.Defs

/-! Silmaril proofs relating the paths to Neel Krishnaswami's `ARuns` and `Cov`.
See `NOTICES/KrishnaswamiSSA`. -/

public section
universe u
namespace SSA.MergeRuns.Proofs
open Nom SepAlg Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W} {c d e : Tree S.R X} {h i k : W} {q r : E.Q}
  {D B N : Finset 𝔸} {hs : List W} {qs : List E.Q} {ms : List (Finset 𝔸 × Bool)}
  {J : Tree S.R X → W → Prop}

theorem runs (t : Trace M E D c h q B N e k r hs qs ms) : M.ARuns E D c h q B N e k r := by
  induction t with
  | refl => exact .refl _ _ _ _
  | step j s j' hb _ ih => exact .step j s j' hb ih
  | move _ m j hn ha _ ih => exact .move m j hn ha ih

theorem trace (t : M.ARuns E D c h q B N e k r) (hf : E.Fits h q) :
    ∃ hs qs ms, Trace M E D c h q B N e k r (h :: hs) (q :: qs) ms := by
  induction t with
  | refl => exact ⟨[], [], [], .refl _ _ hf⟩
  | step j s j' hb _ ih =>
    obtain ⟨_, _, _, t⟩ := ih ⟨_, j'⟩
    exact ⟨_, _, _, .step j s j' hb t⟩
  | move m j hn ha _ ih =>
    obtain ⟨_, _, _, t⟩ := ih ⟨_, j⟩
    exact ⟨_, _, _, .move hf m j hn ha t⟩

theorem covers (t : Trace M E D c h q B N e k r hs qs ms) : Cov E.Fits hs qs := by
  induction t with
  | refl _ _ hf => exact .one hf
  | step j _ _ _ _ ih => exact .step ⟨_, j⟩ ih
  | move hf _ _ _ _ _ ih => exact .move hf ih

theorem walk (t : Trace M E D c h q B N e k r hs qs ms) : Walk E q N r qs ms := by
  induction t with
  | refl => exact .refl _
  | step _ _ _ _ _ ih => exact ih
  | move _ m _ _ _ t ih =>
    exact .move m ((runs t).names_disjoint.mono_right Finset.subset_union_right).symm ih

theorem path_of (t : Trace M E D c h q B N e k r hs qs ms)
    (edge : ∀ {c h g w B d i v}, J c h → Join h g w → M.Step c w B d v → Join i g v →
      Mobile M c h B d i ∧ J d i) (hc : J c h) :
    Path M c h B e k hs := by
  induction t with
  | refl => exact .refl _ _
  | move _ _ _ _ _ _ ih => exact ih hc
  | step j s j' _ t ih =>
    obtain ⟨m, he⟩ := edge hc j s j'
    exact .step m
      ((runs t).disjoint.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)).symm
      (ih he)

theorem path (t : Trace M E D c h q B N e k r hs qs ms) (hj : M.PersInv J) (hc : J c h) :
    Path M c h B e k hs := by
  refine path_of t ?_ hc
  intro _ _ _ _ _ _ _ _ hc j s j'
  obtain ⟨_, je, he⟩ := hj.frame hc j s
  obtain rfl := join_cancel je j'
  exact ⟨fun ji jk hf => hj.move hc j s j' ji jk hf, he⟩

private theorem path_head (p : Path M c h B e k hs) : hs.head? = some h := by cases p <;> rfl

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] in
private theorem walk_head (a : Walk E q N r qs ms) : qs.head? = some q := by cases a <;> rfl

/-- The global name conditions imply the local freshness tests in any shuffle.
`AKnown` grows at each step of the reconstructed run. -/
theorem replay [MulAction (FinPerm 𝔸) E.Q] (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (g : AKnown E D c h q) (p : Path M c h B e k hs) (a : Walk E q N r qs ms)
    (hb : Disjoint B (D ∪ N)) (hn : Disjoint N D) (cv : Cov E.Fits hs qs) :
    Trace M E D c h q B N e k r hs qs ms := by
  induction cv generalizing D c h q B N ms with
  | one hf =>
    cases p
    cases a
    exact .refl _ _ hf
  | step hf cv ih =>
    obtain rfl := Option.some.inj (walk_head a)
    cases p with
    | step s dis p =>
      obtain ⟨_, hj⟩ := hf
      obtain ⟨_, hj'⟩ := cv.head
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right] at hb
      obtain ⟨⟨hd, hbn⟩, hb'⟩ := hb
      have st := s hj hj' (hd.mono_right (g.env.supp_frame g.state))
      refine .step hj st hj' hd (ih (g.step hI hW hj st hj') p a ?_ ?_)
      · rw [Finset.union_right_comm]
        exact Finset.disjoint_union_right.mpr ⟨hb', dis.symm⟩
      · exact Finset.disjoint_union_right.mpr ⟨hn, hbn.symm⟩
  | move hf cv ih =>
    obtain rfl := Option.some.inj (path_head p)
    cases a with
    | move m dis a =>
      obtain ⟨_, hj⟩ := cv.head
      obtain ⟨hd, hn'⟩ := Finset.disjoint_union_left.mp hn
      refine .move hf m hj hd (hd.mono_right g.part) (ih (g.move m) p a ?_ ?_)
      · rwa [Finset.union_assoc]
      · exact Finset.disjoint_union_right.mpr ⟨hn', dis.symm⟩

theorem runs_iff [MulAction (FinPerm 𝔸) E.Q] (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (g : AKnown E D c h q) (hf : E.Fits h q)
    (edge : ∀ {c h g w B d i v}, J c h → Join h g w → M.Step c w B d v → Join i g v →
      Mobile M c h B d i ∧ J d i) (hc : J c h) :
    M.ARuns E D c h q B N e k r ↔
      ∃ hs qs ms, Path M c h B e k hs ∧ Walk E q N r qs ms ∧ Disjoint B (D ∪ N) ∧
        Disjoint N D ∧ Cov E.Fits hs qs := by
  constructor
  · intro rr
    obtain ⟨_, _, _, t⟩ := trace rr hf
    exact ⟨_, _, _, path_of t edge hc, walk t, rr.disjoint, rr.names_disjoint, covers t⟩
  · rintro ⟨_, _, _, p, a, hb, hn, cv⟩
    exact runs (replay hI hW g p a hb hn cv)

end SSA.MergeRuns.Proofs

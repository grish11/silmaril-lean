module

public import Silmaril.Semantics.BrookesRA.Expanded.Defs
import Silmaril.Semantics.BrookesRA.Profile.Thms

public section

namespace Silmaril.Semantics.BrookesRA.Expanded.Proofs

attribute [local instance] Publication.byte_countable
variable {L V Γ X Y : Type} {M : Model} {n k j : Nat}

private theorem closed_length (m : M = .null ∨ M = .generating)
    {P : Frame L V → Prop} {t : Frame L V} (h : Close M P t)
    (len : ∀ s, P s → s.word.length = k) : t.word.length = k := by
  induction h with
  | seed _ hp => exact len _ hp
  | step _ r _ ih =>
    rcases m with rfl | rfl
    · exact r.elim
    · exact (Profile.generating_length r).symm.trans ih

private theorem ret_len (m : M = .null ∨ M = .generating) (x : X) :
    hasLength (ret (L := L) (V := V) (M := M) x) 1 :=
  fun _ _ h => Profile.return_length m h

private theorem bind_len (m : M = .null ∨ M = .generating)
    {p : Behavior L V M X} {f : X → Behavior L V M Y}
    (hp : hasLength p k) (hf : ∀ x, hasLength (f x) j) : hasLength (bind p f) (k + j) := by
  intro t y h
  apply closed_length m h
  rintro _ ⟨s, u, x, hs, hu, _, rfl⟩
  simp [append, hp _ _ hs, hf x _ _ hu]

private theorem par_len (m : M = .null ∨ M = .generating)
    {p : Behavior L V M X} {q : Behavior L V M Y}
    (hp : hasLength p k) (hq : hasLength q j) : hasLength (parallel p q) (k + j) := by
  have shuffle {s u w : Chronicle L V} (h : Brookes.Shuffle s u w) :
      w.length = s.length + u.length := by
    induction h with
    | nil => rfl
    | left _ _ ih | right _ _ ih => simp only [List.length_cons]; omega
  intro t z h
  apply closed_length m h
  rintro _ ⟨s, u, hs, hu, sh, _⟩
  rw [shuffle sh, hp _ _ hs, hq _ _ hu]

private theorem store_len (m : M = .null ∨ M = .generating) (l : L) (v : V) :
    hasLength (store (M := M) l v) 1 := by
  intro t x h
  apply closed_length m h
  rintro _ ⟨_, _, _, _, rfl⟩
  rfl

private theorem load_len [Countable V] (m : M = .null ∨ M = .generating) (l : L) :
    hasLength (load (V := V) (M := M) l) 1 := by
  intro t x h
  apply closed_length m h
  rintro _ ⟨_, _, _, _, _, _, _, rfl⟩
  rfl

theorem literal_length (m : M = .null ∨ M = .generating) (i : Fin n) (γ : Γ) :
    hasLength (literal (L := L) (V := V) (M := M) i γ) 2 := by
  exact bind_len m (ret_len m _) (fun _ => ret_len m _)

theorem literal_ne_return (m : M = .null ∨ M = .generating) {a : View L} {μ : Memory L V}
    (init : Initial a μ) (i : Fin n) (γ : Γ) :
    literal (L := L) (V := V) (M := M) i γ ≠ ret (tag i) := by
  intro eq
  have h := ret_hits (M := M) (initial_wellFormed init) (initial_down init) (tag i)
  rw [← eq] at h
  have bad := literal_length m i γ _ _ h
  change 1 = 2 at bad
  cases bad

theorem race_lengths (m : M = .null ∨ M = .generating) (v : UInt8) :
    hasLength (parallel (store (M := M) () v) (load (V := UInt8) ())) 2 ∧
    hasLength (Publication.race M v ()) 6 ∧ hasLength (Expanded.race M v ()) 9 := by
  refine ⟨par_len m (store_len m () v) (load_len m ()), ?_, ?_⟩
  · apply par_len (k := 3) (j := 3) m
    · exact bind_len m (ret_len m _) fun _ =>
        bind_len m (ret_len m _) fun _ => store_len m _ _
    · exact bind_len m (ret_len m _) fun _ =>
        bind_len m (ret_len m _) fun _ => load_len m _
  · apply par_len (k := 5) (j := 4) m
    · exact bind_len m (literal_length m _ _) fun _ =>
        bind_len m (literal_length m _ _) fun _ => store_len m _ _
    · exact bind_len m (literal_length m _ _) fun _ =>
        bind_len m (ret_len m _) fun _ => load_len m _

end Silmaril.Semantics.BrookesRA.Expanded.Proofs

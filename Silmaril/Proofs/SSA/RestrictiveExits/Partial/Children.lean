module

public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Prefix

/-! An eager child gets a separate obligation and deposits its postcondition at its handle. -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Locks
open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
local notation "I" => model 𝔸
local notation "T" => thr 𝔸
local notation "W" => Heap 𝔸
local notation "K" => Tok 𝔸 (ThrModel.Fml (thr 𝔸))
local notation "V" => Owned 𝔸
local notation "Rsrc" => Part 𝔸 W (ThrModel.Fml (thr 𝔸))

local infixl:70 " ⋆ " => SepAlg.star
variable {Γ : Ctx sig} {γ : (model 𝔸).env Γ} {z : Owned 𝔸} {s : State 𝔸}
  {P Q : FmlIn (thr 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {v : Tm sig .pure Γ (.base .tid)} {a : Prop}

private theorem handle_set :
    (Ref.handle v Q).sat γ = {ticket .handle ((I).val v γ) (Q.at γ)} := by
  ext w
  exact ⟨fun h => Prod.ext h.1 h.2, fun h => by cases h; exact ⟨rfl, rfl⟩⟩

theorem joined (h : At γ z (((Ref.handle v Q).star F).sat γ) s) : At γ z ((Q.assn.star F).sat γ) s := by
  change At γ z (star _ _) s at h
  rw [handle_set] at h
  exact h.redeem.1

theorem joinedTotal {m O} (h : At γ z ((((Ref.obsA T Γ m O).star (Ref.handle v Q)).star F).sat γ) s) :
    At γ z ((((Ref.obsA T Γ m O).star Q.assn).star F).sat γ) s := by
  rw [Std.star_comm (Ref.obsA ..), Std.star_assoc] at h ⊢
  exact joined h

theorem detached (i : ∀ γ, ∀ pq ∈ (T).sem (Q.at γ), pq = emp)
    (h : At γ z (((Ref.handle v Q).star F).sat γ) s) : At γ z (F.sat γ) s := by
  apply (joined h).map
  rintro _ ⟨u, y, p, q, j⟩
  have : u = emp := Prod.ext (i _ _ p.1) p.2
  subst u
  exact join_func (join_comm (join_emp y)) j ▸ q

theorem completed (h : At γ z ((Q.assn.star F).sat γ) s) :
    Prefix ((Ref.handle (.var .z) Q.wk).star F.wk) γ z a False s (run false fresh) := by
  apply nonread _ (fun _ => fresh_has s)
  rintro _ y ⟨E, g⟩ ⟨_, i, _, n, rfl, rfl⟩
  have k : s.1.Knows (Q.at γ) := fun _ d => h.known (supp_map_subset Q.at Q.at_smul γ d)
  have e := At.deposit (k := .handle) h k i n
  change At (Γ := .base .tid :: Γ) (γ, y) z (star _ _) _
  rw [handle_set, Std.val_var_z]
  exact e.push (A := .base .tid) (x := y) ((knows_name y).mpr (n (Finset.mem_singleton_self y)).1)

private theorem known_obs {u : Owned 𝔸} (i : s.1.Knows u) (o : Obs) : s.1.Knows (u.1, o) := by
  exact (knows_pair ..).mpr ⟨((knows_pair ..).mp i).1, by simp [World.Knows]⟩

theorem child (h : At γ z (P.assn.sat γ) s) (n : ℕ) :
    At γ (z.1, .none) (((Ref.obsA T Γ n ∅).star P.assn).sat γ) s := by
  obtain ⟨i, w, e, m, r, k, _, _, ⟨p, _, j, rfl, q⟩, rfl, g⟩ := at_iff.mp h
  let o := Obs.obs n ∅
  refine at_iff.mpr ⟨i, (w.1, o), e, known_obs m o, _, k, (_, o), _, ?_, rfl, g.1, .inr ⟨k.none, rfl⟩⟩
  exact ⟨(p.1, o), _, ⟨(emp, o), p, ⟨rfl, rfl⟩, j, join_comm (join_emp _), .inr ⟨j.2, rfl⟩⟩, rfl,
    q.1, join_emp _⟩

theorem parent {H : Set V} (e : ∀ u ∈ H, u.1 = emp)
    (h : At γ (z.1, .none) (H ⋆ Q.assn.sat γ) s) : At γ z (Q.assn.sat γ) s := by
  obtain ⟨i, w, t, m, r, k, _, _, ⟨_, _, ⟨u, p, b, j, h⟩, rfl, q⟩, rfl, g⟩ := at_iff.mp h
  have y := join_func h.1 ((e u b).symm ▸ join_comm (join_emp p.1))
  refine at_iff.mpr ⟨i, (w.1, z.2), t, known_obs m z.2, _, k, (_, z.2), _, ?_, rfl, g.1, .inr ⟨k.none, rfl⟩⟩
  exact ⟨p, z, j, rfl, y ▸ q.1, .inl ⟨j.2, rfl⟩⟩

theorem Framed.returned {u : V} (i : Framed F γ z u) (h : At γ u (Q.assn.sat γ) s) :
    At γ z ((Q.assn.star F).sat γ) s := by
  obtain ⟨y, p, t⟩ := i
  obtain ⟨g, w, e, m, r, j, x, _, ⟨v, _, q, rfl, l⟩, rfl, k⟩ := at_iff.mp h
  obtain ⟨d, a, b⟩ := join_assoc' l t
  exact at_iff.mpr ⟨g, w, e, m, _, j, x, _, ⟨d, z, ⟨v, y, q, p, a⟩, rfl, b⟩, rfl, k⟩

variable {eager : Bool} {μ : Mode} {l : sig.LTy} {L : LTyR (thr 𝔸).parts Γ l} {φ ε δ : Fx}
  {c c' : CTm (thr 𝔸) Γ (.arr .unit) .reg} {r r' : CTm (thr 𝔸) (.base .tid :: Γ) l .reg}
  {H : CAssn (thr 𝔸) (.unit :: Γ)}

theorem fork_type (h : At γ z ((P.assn.star F).sat γ) s)
    (hc : Holds eager (.reg μ (.arr .unit (H.star Q.wk.assn) φ) c ((Ref.obsA T Γ Q.lv ∅).star P.assn) ε))
    (hr : Holds eager (.reg μ L.wk r ((Ref.handle (.var .z) Q.wk).star F.wk) δ))
    (e : ∀ u ∈ H.sat (γ, ()), u.1 = emp) :
    Valid L γ z (total μ) False s (test eager (.fork P Q c r) γ ()) := by
  cases eager
  · exact stopped
  · obtain ⟨u, i, j⟩ := h.unframe
    have k := hc γ _ s (child j Q.lv)
    simp only [test, ↓reduceIte, Valid]
    apply Good.seq (Good.mono k id False.elim (fun _ _ => id) (fun _ b _ => b))
    intro x t p
    cases x
    have l := i.returned (parent (Q := Q) e p.2)
    exact ((completed l).then_ hr).down False.elim

theorem fork_cong (h : At γ z ((P.assn.star F).sat γ) s)
    (hc : Holds eager (.eqReg false (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c c'
      ((Ref.obsA T Γ Q.lv ∅).star P.assn)))
    (hr : Holds eager (.eqReg false L.wk r r' ((Ref.handle (.var .z) Q.wk).star F.wk))) :
    Equal L γ z s (test eager (.fork P Q c r) γ ()) (test eager (.fork P Q c' r') γ ()) := by
  cases eager
  · exact ⟨fun _ _ _ => False.elim, rfl⟩
  · obtain ⟨u, i, j⟩ := h.unframe
    have k := hc rfl γ _ s (child j Q.lv)
    have cont (x : Unit) (t : State 𝔸)
        (p : arrive (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) γ (u.1, .none) x t) :=
      (completed (a := False) (i.returned (parent (Q := Q) (H := (obsAny T (.unit :: Γ)).sat (γ, x)) (fun _ m => m.1) p.2))).cong hr
    refine ⟨k.1.seq (fun x t p => (cont x t p).1), ?_⟩
    simp only [test, ↓reduceIte]
    exact (k.1.cong (fun x t p => (cont x t p).2)).trans (by simp only [seq, k.2])

end SSA.HeapTest.Locks

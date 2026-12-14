module

public import Silmaril.Calculi.Forth.Institution.Open.Defs

public section
namespace Silmaril.Calculi.Forth.Institution.Proofs

open Effects Denotation Elgot

variable {A P W B : Type} {spec : PrimSpec A P W} {t u v : ITree.Tree (Event A P W) B}

/-- Each admissible finite path lifts, retaining trace inclusion at its endpoint. -/
theorem reaches_mono (h : ITree.TraceLE t u) (path : Reaches spec t v) :
    ∃ v', Reaches spec u v' ∧ ITree.TraceLE v v' := by
  induction path using Relation.ReflTransGen.head_induction_on generalizing u with
  | refl => exact ⟨u, .refl, h⟩
  | head hs _ ih =>
    obtain ⟨p, st, k, r, rfl, hr, rfl⟩ := hs
    let e := Event.prim p st
    obtain ⟨l, hl⟩ := h (.request e) (ITree.hasTrace_vis_request e k)
    have eq : u = ITree.vis e l := ITree.out_injective (hl.trans (ITree.out_vis e l).symm)
    subst u
    have next : ITree.TraceLE (k r) (l r) := fun obs ho =>
      (ITree.hasTrace_vis_exchange_iff e l r obs).mp
        (h (.exchange e r obs) ((ITree.hasTrace_vis_exchange_iff e k r obs).mpr ho))
    obtain ⟨v', rest, hv'⟩ := ih next
    exact ⟨v', rest.head ⟨p, st, l, r, rfl, hr, rfl⟩, hv'⟩

theorem returns_mono (h : ITree.TraceLE t u) {x : B} (ret : Returns spec t x) :
    Returns spec u x := by
  obtain ⟨v, path, hv⟩ := reaches_mono h ret
  have eq : v = ITree.ret x :=
    ITree.out_injective ((hv (.result x) (ITree.out_ret x)).trans (ITree.out_ret x).symm)
  subst v; exact path

theorem block_mono (h : ITree.TraceLE t u) (hb : MayBlock spec t) : MayBlock spec u := by
  obtain ⟨v, path, p, st, k, rfl, no⟩ := hb
  obtain ⟨v', path', hv'⟩ := reaches_mono h path
  let e := Event.prim p st
  obtain ⟨l, hl⟩ := hv' (.request e) (ITree.hasTrace_vis_request e k)
  exact ⟨v', path', p, st, l, ITree.out_injective (hl.trans (ITree.out_vis e l).symm), no⟩

theorem inline_arrow {X : Alphabet} (M : Model X System.sig) (n : X.Name) (ws : List X.Word)
    (entry : M.target.rules.dict (M.names.name n) = some (Alphabet.mapCode M.names ws)) :
    M.treeFunctor.map (arrow [.call n]) = M.treeFunctor.map (arrow ws) := by
  funext r
  cases r with
  | error _ _ => rfl
  | ok s =>
    change code M.target.rules request [.call (M.names.name n)] s =
      code M.target.rules request (Alphabet.mapCode M.names ws) s
    rw [code_call, entry]
    exact (code_append M.target.rules request (Alphabet.mapCode M.names ws) [] s).symm.trans
      (congrArg (fun xs => code M.target.rules request xs s) (List.append_nil _))

end Silmaril.Calculi.Forth.Institution.Proofs

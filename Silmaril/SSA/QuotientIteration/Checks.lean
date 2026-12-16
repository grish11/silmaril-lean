module

import Silmaril.SSA.QuotientIteration.Transport.Thms
import Silmaril.SSA.QuotientIteration.Fork.Thms
import Silmaril.SSA.QuotientIteration.Positive.Thms
import Silmaril.SSA.QuotientIteration.NameLoss.Thms

/-! # Safe pool operations on Krishnaswami's actual tree and pool quotients -/

namespace Silmaril.SSA.QuotientIteration.Fork

open _root_.SSA Nom PoolBisim PoolBisimCounter
open scoped PoolBisimCounter

-- These different trees really do give one admissible continuation.
example : inc ≠ stay := by
  intro h
  have diff := Tree.node_act_inj (congrArg Subtype.val h)
  cases congrArg ActSig.Act.kind diff

example :
    Arrow.ofTree (fun _ : Unit => inc) (FsTree.adm_const inc) (fun _ => inc_safe) =
      Arrow.ofTree (fun _ : Unit => stay) (FsTree.adm_const stay) (fun _ => stay_safe) :=
  Arrow.ext fun _ => parents_eq

-- A loop with no visible actions still diverges if every round goes right.
private def spin : Arrow M sem Unit (Unit ⊕ Unit) := Arrow.pure Sum.inr FsFun.inr

example : (Arrow.dagger hyp spin).run () = toPool M sem (Tree.fs ℤ (⊥ : Thread)) :=
  Arrow.dagger_pure_right hyp _ FsFun.id ()

-- Even the first exit is an actual return in the old quotient.
private def done : Arrow M sem Unit (Unit ⊕ Unit) := Arrow.pure Sum.inl FsFun.inl

example : (Arrow.dagger hyp done).run () = toPool M sem (FsTree.ret ()) :=
  Arrow.dagger_pure_left hyp _ FsFun.id ()

-- The loop preserves positivity starting from a single unit of resource.
example : M.SafeD sem (Positive.pos Unit) (fun _ => ∅) ∅
    (Positive.body.dagger.tree Positive.first.input).val Positive.first.part :=
  (Positive.safe_iff _ _).2 (Nat.zero_lt_succ 0)

example : Positive.loop = Typed.seq hyp (Typed.round_mono (Positive.pos_mono Unit) (Positive.pos_mono PC))
    Positive.body.proj (Typed.resume Positive.loop) :=
  Typed.dagger_fix hyp (Positive.pos_mono PC) (Positive.pos_mono Unit) Positive.body.proj

-- Arbitrary loop bodies may merge their two discrete states. Only the
-- quotient square is required, even when the representatives differ.
private def collapse : PC → Unit := fun _ => ()
private theorem supportedCollapse : FsFun ℤ collapse := FsFun.const ()

example (f : Arrow M sem Unit (Unit ⊕ Unit)) (g : Arrow M sem PC (Unit ⊕ PC))
    (sq : ∀ z, f.run () = (Arrow.seq hyp g (Arrow.rename collapse supportedCollapse)).run z) (z : PC) :
    (Arrow.dagger hyp f).run () = (Arrow.dagger hyp g).run z :=
  Arrow.dagger_discrete hyp (t := collapse) (by rintro π (⟨⟩ | ⟨⟩) <;> rfl) sq z

end Silmaril.SSA.QuotientIteration.Fork

namespace Silmaril.SSA.QuotientIteration.NameLoss

open _root_.SSA Pool.PoolTraces.Uniformity
open scoped Pool.PoolTraces.Uniformity

example (s : Finset ℤ) : ¬ Pool.KeepsNames (W := World) (Fml := ℤ) s Set.univ forgetKey :=
  fun names => separates (Arrow.dagger_keepsNames hyp names commutes (0, 0))

end Silmaril.SSA.QuotientIteration.NameLoss

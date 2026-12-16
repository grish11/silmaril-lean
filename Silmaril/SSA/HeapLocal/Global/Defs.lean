module

public import Silmaril.SSA.HeapLocal.Comm.Thms

/-! # Global computations and state passing, Neel Krishnaswami's heap note §5.1 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom

/-- A finitely supported partial global computation, with returned names under restriction. -/
abbrev Global (A U : Type) [DecidableEq A] [Infinite A] (H : Type := Heap A) [Nominal A H] [Nominal A U] :=
  {f : H → Out A (H × U) // FsFun A f}

/-- A finitely supported continuation in uncurried form. -/
abbrev StateK (A U V : Type) [DecidableEq A] [Infinite A] (H : Type := Heap A) [Nominal A H] [Nominal A U] [Nominal A V] :=
  {f : H × U → Out A (H × V) // FsFun A f}

variable {A H U V W Z : Type} [DecidableEq A] [Infinite A] [Nominal A H]
  [Nominal A U] [Nominal A V] [Nominal A W] [Nominal A Z]

theorem Out.fs_bind {f : U → Out A V} {k : V → Out A W} (hf : FsFun A f) (hk : FsFun A k) :
    FsFun A (fun x => Out.bind (f x) k) :=
  ⟨_, Out.supports_bind hf.choose_spec hk.choose_spec⟩

def StateK.ret (A U : Type) [DecidableEq A] [Infinite A] (H : Type := Heap A) [Nominal A H] [Nominal A U] :
    StateK A U U H :=
  ⟨Out.ok ∅, FsFun.of_equivariant (by simp)⟩

noncomputable def StateK.comp (f : StateK A U V H) (k : StateK A V W H) : StateK A U W H :=
  ⟨fun p => Out.bind (f.val p) k.val, Out.fs_bind f.property k.property⟩

noncomputable def Global.bind (c : Global A U H) (k : StateK A U V H) : Global A V H :=
  ⟨fun h => Out.bind (c.val h) k.val, Out.fs_bind c.property k.property⟩

theorem StateK.ret_comp (k : StateK A U V H) : (StateK.ret A U H).comp k = k :=
  Subtype.ext (funext (Out.pure_bind k.property))

theorem StateK.comp_ret (k : StateK A U V H) : k.comp (StateK.ret A V H) = k :=
  Subtype.ext (funext fun p => Out.bind_pure (k.val p))

theorem StateK.comp_assoc (f : StateK A U V H) (k : StateK A V W H) (g : StateK A W Z H) :
    (f.comp k).comp g = f.comp (k.comp g) :=
  Subtype.ext (funext fun p => Out.bind_assoc k.property g.property (f.val p))

theorem Global.bind_ret (c : Global A U H) : c.bind (StateK.ret A U H) = c :=
  Subtype.ext (funext fun h => Out.bind_pure (c.val h))

theorem Global.bind_assoc (c : Global A U H) (k : StateK A U V H) (g : StateK A V W H) :
    (c.bind k).bind g = c.bind (k.comp g) :=
  Subtype.ext (funext fun h => Out.bind_assoc k.property g.property (c.val h))

/-- Specialization gives a global computation, supported by the function and its argument. -/
noncomputable def StateK.at (k : StateK A U V H) (x : U) : Global A V H :=
  ⟨fun h => k.val (h, x), ⟨k.property.choose ∪ supp x, fun π h w => by
    rw [k.property.choose_spec π (fun a ha => h a (Finset.mem_union_left _ ha))]
    exact congrArg (fun y => k.val (π • w, y)) (supp_supports x π fun a ha => h a (Finset.mem_union_right _ ha))⟩⟩

noncomputable def Global.pure (x : U) : Global A U H := (StateK.ret A U H).at x

theorem Global.pure_bind (x : U) (k : StateK A U V H) : (Global.pure x).bind k = k.at x :=
  Subtype.ext (funext fun h => Out.pure_bind k.property (h, x))

end Silmaril.SSA.HeapLocal

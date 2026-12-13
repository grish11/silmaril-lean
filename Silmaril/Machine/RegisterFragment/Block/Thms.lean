module

public import Silmaril.Machine.Block
public import Silmaril.Machine.RegisterFragment.Defs

/-! # Straight-line execution along an arrow of total register fragments -/

public section

namespace Silmaril.Machine.RegisterFragment.Frag.Hom

/-- Run the reindexed source block inside the frame with a single final writeback. -/
theorem run_eq {X Y : Frag Id} (f : Hom X Y) (code : List Y.Inst) (s : Y.State) :
    Block.run Y.sem code s = f.frame.lift (Block.run X.sem (code.map f.reindex)) s := by
  induction code generalizing s <;>
    simp only [List.map_nil, List.map_cons, Block.run_nil, Block.run_cons, *, f.sem_eq,
      RegisterFrame.liftM_eq_lift, RegisterFrame.lift, f.frame.put_get, f.frame.get_put, f.frame.put_put]

end Silmaril.Machine.RegisterFragment.Frag.Hom

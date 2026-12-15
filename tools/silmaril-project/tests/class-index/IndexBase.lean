module

public section
namespace IndexTest

class Mark (α : Type u) where
  value : Nat

class Child (α : Type u) extends Mark α

instance (priority := 812) listMark [Mark α] : Mark (List α) := ⟨1⟩

instance : Mark Bool := ⟨2⟩

@[instance_reducible] def extra : Mark Nat := ⟨3⟩
@[instance_reducible] def helper : Mark Nat := ⟨4⟩

scoped instance scopedMark : Mark String := ⟨5⟩
local instance localMark : Mark Unit := ⟨6⟩
@[instance_reducible, default_instance 70] def fallback : Mark Int := ⟨7⟩

end IndexTest

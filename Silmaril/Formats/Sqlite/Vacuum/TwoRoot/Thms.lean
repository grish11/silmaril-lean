module

public import Silmaril.Formats.Sqlite.Vacuum.TwoRoot.Defs

public section
namespace Silmaril.Formats.Sqlite.Vacuum.TwoRoot

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {side : Side}

theorem Certificate.keys (v : Certificate file limits side) :
    Schema.Clustered.OrderedKeys v.rows ∧ Schema.Clustered.UniqueKeys v.rows := v.primary

theorem Certificate.roots (v : Certificate file limits side) :
    v.binding.owner.primary.root.toInt = side.primary ∧
    v.binding.secondary.root.toInt = side.primary + 1 := by
  have p := v.binding.owner.primary.rooted
  have q := v.binding.secondary.rooted
  obtain ⟨_, _, _, _, _, _, a, b⟩ := v.profile; omega

end Silmaril.Formats.Sqlite.Vacuum.TwoRoot

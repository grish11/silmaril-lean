module

import Silmaril.Machine.MemInterface.V2.Sail.While.Thms

namespace Silmaril.Machine.MemInterface.V2.Sail.While

open V2.X86 Silmaril.X86.MemoryModel.Tso

variable {I : Interface.{0, 0}}

-- A loop step is private. A true guard starts the body with the loop
-- still pending. A false guard exits without visiting the body.
example (b : Bool) (p : Code I) :
    next (.whileDo (.ret (some b)) p) [] =
      .silent (.ite (.ret (some b)) (.seq p (.whileDo (.ret (some b)) p)) .skip) := rfl

example (p : Code I) : next (.ite (.ret (some false)) p .skip) [] = .silent .skip := rfl

private def fence : Code x86Interface :=
  .atom (.request (.barrier .mfence) (fun _ => .ret (some ())))

-- A parent cannot join early. Nested paths select just one continuation.
example : next (.par fence .skip) [] = .blocked := rfl
example : next (.par .skip .skip : Code I) [] = .silent .skip := rfl
example : next (.par (.par fence fence) fence) [false, true] =
    .request (.barrier .mfence) (fun _ => .par (.par fence (.atom (.ret (some ())))) fence) :=
  rfl

-- Completeness goes back to the original no-fence syntax even when
-- execution is checked using the full x86 machine and the translated tree.
example (p : Code noFenceInterface) (s s' : XState Thread)
    (zs : List (Control.Tick Thread (XEvent Thread))) :
    ((program noFenceInterface).run (Control.restrict noFenceToX86 Control.tso) XFlush).MTr
      (p, s) zs (.skip, s') ↔
    (program x86Interface).schedule.MTr (translate noFenceToX86 p) zs .skip ∧
      (Control.memory XWeakStep XFlush).MTr s zs s' :=
  (complete_translate noFenceToX86 Control.tso XFlush p s zs s').symm.trans
    ((Control.tso_factors (program x86Interface)).finite ..)

end Silmaril.Machine.MemInterface.V2.Sail.While

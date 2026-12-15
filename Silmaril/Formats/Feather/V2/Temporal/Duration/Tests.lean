module

import Silmaril.Formats.Feather.V2.Temporal.Duration.Reader.Defs

/-! The unit never affects storage width or the admissible signed range. -/

namespace Silmaril.Formats.Feather.V2.Temporal.Duration

example : normalize none = .ok .millisecond := rfl
example : normalize (some 1) = .ok .millisecond := rfl
example : normalize (some 0) = .ok .second := rfl
example : normalize (some 2) = .ok .microsecond := rfl
example : normalize (some 3) = .ok .nanosecond := rfl
example : normalize (some 4) = .error (.malformed .flatbuffer) := rfl

private def tick (word : Nat) := readSlot (.leaf 1 1) (.leaf 8 word) 0

example : tick (2 ^ 63) = .ok (some (-9223372036854775808)) := rfl
example : tick (2 ^ 63 - 1) = .ok (some 9223372036854775807) := rfl
example : tick (2 ^ 64 - 1) = .ok (some (-1)) := rfl
example : readSlot (.leaf 1 0) (.leaf 8 (2 ^ 63)) 0 = .ok none := rfl
example : readSlot (.leaf 1 0) (.leaf 7 0) 0 = .error (.malformed .bodyValues) := rfl

end Silmaril.Formats.Feather.V2.Temporal.Duration

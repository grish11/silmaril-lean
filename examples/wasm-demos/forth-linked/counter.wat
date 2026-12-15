(module
  (global $n (export "calls") (mut i32) (i32.const 0))
  (func (export "word") (param $x i32) (result i32)
    (global.set $n (i32.add (global.get $n) (i32.const 1)))
    (if (i32.eqz (local.get $x)) (then unreachable))
    (i32.add (local.get $x) (global.get $n))))

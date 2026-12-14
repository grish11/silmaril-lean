(module
  (import "dict" "word" (func $word (param i32) (result i32)))
  (func (export "eval") (param $code i32) (param $input i32) (result i64)
    (call $worker (local.get $code) (local.get $input) (i32.const 0) (i32.const 1)))

  ;; Each recursive call shifts out one digit. Unused cells are zero.
  (func $worker (param $code i32) (param $top i32) (param $second i32) (param $depth i32)
    (result i64)
    (if (result i64) (i32.eq (local.get $code) (i32.const 0))
      (then
        (if (result i64) (i32.eq (local.get $depth) (i32.const 1))
          (then
            (i64.extend_i32_u (local.get $top)))
          (else
            (i64.const -4))))
      (else
        (if (result i64) (i32.eq (i32.and (local.get $code) (i32.const 15)) (i32.const 0))
          (then
            (call $worker (i32.shr_u (local.get $code) (i32.const 4)) (local.get $top) (local.get $second) (local.get $depth)))
          (else
            (if (result i64) (i32.eq (i32.and (local.get $code) (i32.const 15)) (i32.const 1))
              (then
                (if (result i64) (i32.eq (local.get $depth) (i32.const 0))
                  (then
                    (i64.const -2))
                  (else
                    (if (result i64) (i32.eq (local.get $depth) (i32.const 1))
                      (then
                        (call $worker (i32.shr_u (local.get $code) (i32.const 4)) (local.get $top) (local.get $top) (i32.const 2)))
                      (else
                        (i64.const -3))))))
              (else
                (if (result i64) (i32.eq (i32.and (local.get $code) (i32.const 15)) (i32.const 2))
                  (then
                    (if (result i64) (i32.eq (local.get $depth) (i32.const 0))
                      (then
                        (i64.const -2))
                      (else
                        (if (result i64) (i32.eq (local.get $depth) (i32.const 1))
                          (then
                            (call $worker (i32.shr_u (local.get $code) (i32.const 4)) (i32.const 0) (i32.const 0) (i32.const 0)))
                          (else
                            (call $worker (i32.shr_u (local.get $code) (i32.const 4)) (local.get $second) (i32.const 0) (i32.const 1)))))))
                  (else
                    (if (result i64) (i32.eq (i32.and (local.get $code) (i32.const 15)) (i32.const 3))
                      (then
                        (if (result i64) (i32.eq (local.get $depth) (i32.const 2))
                          (then
                            (call $worker (i32.shr_u (local.get $code) (i32.const 4)) (local.get $second) (local.get $top) (i32.const 2)))
                          (else
                            (i64.const -2))))
                      (else
                        (if (result i64) (i32.eq (i32.and (local.get $code) (i32.const 15)) (i32.const 4))
                          (then
                            (if (result i64) (i32.eq (local.get $depth) (i32.const 2))
                              (then
                                (call $worker (i32.shr_u (local.get $code) (i32.const 4)) (i32.add (local.get $second) (local.get $top)) (i32.const 0) (i32.const 1)))
                              (else
                                (i64.const -2))))
                          (else
                            (if (result i64) (i32.eq (i32.and (local.get $code) (i32.const 15)) (i32.const 5))
                              (then
                                (if (result i64) (i32.eq (local.get $depth) (i32.const 2))
                                  (then
                                    (call $worker (i32.shr_u (local.get $code) (i32.const 4)) (i32.sub (local.get $second) (local.get $top)) (i32.const 0) (i32.const 1)))
                                  (else
                                    (i64.const -2))))
                              (else
                                (if (result i64) (i32.eq (i32.and (local.get $code) (i32.const 15)) (i32.const 6))
                                  (then
                                    (if (result i64) (i32.eq (local.get $depth) (i32.const 2))
                                      (then
                                        (call $worker (i32.shr_u (local.get $code) (i32.const 4)) (i32.mul (local.get $second) (local.get $top)) (i32.const 0) (i32.const 1)))
                                      (else
                                        (i64.const -2))))
                                  (else
                                    (if (result i64) (i32.eq (i32.and (local.get $code) (i32.const 15)) (i32.const 7))
                                      (then
                                        (if (result i64) (local.get $depth)
                                          (then
                                            (call $worker
                                              (i32.shr_u (local.get $code) (i32.const 4))
                                              (call $word (local.get $top))
                                              (local.get $second) (local.get $depth)))
                                          (else (i64.const -2))))
                                      (else
                                        (if (result i64) (i32.eq (local.get $depth) (i32.const 2))
                                          (then
                                            (i64.const -3))
                                          (else
                                            (if (result i64) (i32.eq (local.get $depth) (i32.const 0))
                                              (then
                                                (call $worker (i32.shr_u (local.get $code) (i32.const 4)) (i32.sub (i32.and (local.get $code) (i32.const 15)) (i32.const 8)) (i32.const 0) (i32.const 1)))
                                              (else
                                                (call $worker (i32.shr_u (local.get $code) (i32.const 4)) (i32.sub (i32.and (local.get $code) (i32.const 15)) (i32.const 8)) (local.get $top) (i32.const 2))))))))))))))))))))))))))

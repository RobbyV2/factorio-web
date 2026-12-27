(module
  (import "" "from" (memory $from i64 0 262144 shared))
  (import "" "to" (memory $to i64 0 262144 shared))
  (func (export "copy") (param $at i64) (param $end i64) (param $reuse i32)
    (local $a v128) (local $b v128) (local $c v128) (local $d v128)
    (loop $line
      (local.set $a (v128.load $from (local.get $at)))
      (local.set $b (v128.load $from offset=16 (local.get $at)))
      (local.set $c (v128.load $from offset=32 (local.get $at)))
      (local.set $d (v128.load $from offset=48 (local.get $at)))
      (if (v128.any_true
        (if (result v128) (local.get $reuse)
          (then
            (v128.or
              (v128.or
                (v128.xor (local.get $a) (v128.load $to (local.get $at)))
                (v128.xor (local.get $b) (v128.load $to offset=16 (local.get $at))))
              (v128.or
                (v128.xor (local.get $c) (v128.load $to offset=32 (local.get $at)))
                (v128.xor (local.get $d) (v128.load $to offset=48 (local.get $at))))))
          (else (v128.or (v128.or (local.get $a) (local.get $b)) (v128.or (local.get $c) (local.get $d))))))
        (then
          (v128.store $to (local.get $at) (local.get $a))
          (v128.store $to offset=16 (local.get $at) (local.get $b))
          (v128.store $to offset=32 (local.get $at) (local.get $c))
          (v128.store $to offset=48 (local.get $at) (local.get $d))))
      (br_if $line (i64.lt_u (local.tee $at (i64.add (local.get $at) (i64.const 64))) (local.get $end))))))

@[noinline] def bumpAll (xs : Array Nat) (k : Nat) : Array Nat := Id.run do
  let mut ys := xs
  for _ in [0:k] do
    for i in [0:ys.size] do
      ys := ys.set! i (ys[i]! + 1)
  return ys

structure Counter where
  buf : Array Nat
  n : Nat

@[noinline] def pushMany (c : Counter) (k : Nat) : Counter := Id.run do
  let mut c := c
  for i in [0:k] do
    c := { c with buf := c.buf.push i, n := c.n + 1 }
  return c

def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 1000
  let t0 ← IO.monoNanosNow
  let ys := bumpAll (Array.replicate 1024 0) n
  let t1 ← IO.monoNanosNow
  let mut total := 0
  for _ in [0:n] do
    let c := pushMany { buf := Array.mkEmpty (1024 + total % 2), n := total % 3 } 1024
    total := total + c.n + c.buf.size
  let t2 ← IO.monoNanosNow
  IO.println s!"bumpAll {(t1 - t0) / n} ns/round  ({ys[0]!})"
  IO.println s!"pushMany {(t2 - t1) / n} ns/round  ({total})"

import UniqueTest.Structures
import UniqueTest.Elements

/-!
# Analogues of Rust soundness bugs from late 2026

Rust's borrow checker had two holes reported in this period that let safe code reach freed
memory. Each has a shape that could exist here too, so each is written out and must be rejected.
These are static checks only; each was also run once and its marker fired.

* **A move inside an index expression** (`&mut arr[0][{ let [row] = arr; drop(row); 0 }]`): the
  expression that computes where to look consumes the thing being looked into. The checker here
  reads compiled code, where the order of evaluation is explicit, so there is no place expression
  to get wrong; but the cases are cheap to pin.
* **Assigning a weaker value into a stronger field** (rust-lang/rust#164250, a non-`'static`
  reference stored through a generic struct with a `'static` bound): here, a value that is not
  unique stored where the type says `@*`, directly or through a generic wrapper.
-/

set_option compiler.check true

/-! ## The index computation consumes what is indexed -/

@[noinline] def eat (xss : @* Array (@* Array Nat)) : Nat := (bumpAll xss).size - 2

/--
error: `eat` needs `xss` to be unique, but `xss` is used again afterwards, so a second reference to it is kept
---
error: `bumpCall` needs `xs` to be unique, but it is an element of `xss`, and a read with `[i]!` returns a shared default value when the index is out of range
---
error: `idxMove` promises a unique result, but it comes from `bumpCall`, whose result is only unique when its argument is
-/
#guard_msgs in
def idxMove (xss : @* Array (@* Array Nat)) : @* Array Nat := bumpCall xss[eat xss]! 0

-- A part is moved out and dropped, then the whole is used.
/--
error: `Counter.steal` needs `c` to be unique, but `buf` still refers to field `buf` of `c`
---
error: `bumpCall` needs `xs` to be unique, but it comes from `Counter.steal`, whose result is only unique when its argument is
---
error: `bumpCall` needs `xs` to be unique, but it is still held as field `buf` of `c`
-/
#guard_msgs in
def partMove (c : @* Counter) : @* Array Nat :=
  let n := (bumpCall (Counter.steal c) 0).size
  (bumpCall c.buf 0).push n

-- A row is taken out by pattern, then the original is indexed.
/--
error: `bumpCall` needs `xs` to be unique, but it is still held as an element of `xss`
-/
#guard_msgs in
def patMove (xss : @* Array (@* Array Nat)) : Array Nat × Array Nat :=
  match xss with
  | #[row, _] => (bumpCall row 0, bumpCall xss[0]! 0)
  | _ => (#[], #[])

/-! ## A value that is not unique, stored where the type says it is -/

structure Q (α : Type) where
  val : α

-- Through a generic wrapper instantiated at a `@*` type.
/--
error: `bumpCall` needs `xs` to be unique, and here that depends on `l`, which is not marked `@*`
-/
#guard_msgs in
def qAssign (l : Array Nat) : @* Array Nat :=
  let q : Q (@* Array Nat) := { val := l }
  bumpCall q.val 0

-- By assigning to a `@*` field.
/--
error: `Counter.steal` needs `c` to be unique, and here that depends on `l`, which is not marked `@*`
-/
#guard_msgs in
def fieldAssign (c : @* Counter) (l : Array Nat) : @* Array Nat :=
  let c := { c with buf := l }
  bumpCall (Counter.steal c) 0

-- Through `Option`.
/--
error: `bumpCall` needs `xs` to be unique, and here that depends on `l`, which is not marked `@*`
-/
#guard_msgs in
def optAssign (l : Array Nat) : @* Array Nat :=
  let o : Option (@* Array Nat) := some l
  match o with
  | some x => bumpCall x 0
  | none => Array.mkEmpty 1

-- Through a function type that claims more than the function gives.
/--
error: `bumpCall` needs `xs` to be unique, but it is the result of calling a function value
---
error: `callIt` promises a unique result, but it comes from `bumpCall`, whose result is only unique when its argument is
-/
#guard_msgs in
@[noinline] def callIt (f : Nat → @* Array Nat) : @* Array Nat := bumpCall (f 0) 0

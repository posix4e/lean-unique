module

public import Unique.Summary

/-!
# Trusted summaries for operations implemented outside Lean

These functions are written in C, so the checker cannot infer what they do. Each entry is a claim
about the runtime, and the claims are the trusted part of the checker. Keep the table small.

Two kinds of entry:

* **fresh**: the result is always held by the caller alone. `Array.push` and friends update in
  place when their argument is unique and copy it when it is not, so either way the caller gets
  the only reference. Borrowed arguments are not kept.
* **same**: the result is held by the caller alone *if the argument was*. These update in place
  or copy like the fresh ones, except on one path where they hand their argument straight back:
  `Array.setIfInBounds` and `ByteArray.set!` when the index is out of range, `Array.set!` after
  its panic (Lean's runtime prints and carries on), `ByteArray.copySlice` when the source offset is
  past the end. On that path a shared argument comes back shared. `ByteArray.extract` and `++` are
  `copySlice` underneath, so `b.extract i j` with `i` past the end is the shared empty array.
* **reads**: nothing passed by reference is kept, and the result carries no promise.

Each claim was read off `<lean/lean.h>` and `src/runtime/object.cpp` of Lean 4.36.0, and again off
the runtime silo-os ships in their place (`Mini/Array.lean` there).
-/

public meta section

namespace Unique
open Lean

private def fresh : Summary := { result := .tracked #[] #[] none }

/-- Unique if argument `param` was (counting erased type arguments, as the compiled call does). -/
private def same (param : Nat) : Summary := { result := .tracked #[{ param }] #[] none }

private def reads : Summary := { result := .shared }

def primTable : Std.HashMap Name Summary := Std.HashMap.ofList [
  (``Array.mkEmpty, fresh),
  (``Array.emptyWithCapacity, fresh),
  (``Array.replicate, fresh),
  -- `lean_array_mk` and `lean_byte_array_mk` build a new array from a list on every call.
  (``Array.mk, fresh),
  (``ByteArray.mk, fresh),
  (``Array.push, fresh),
  (``Array.pop, fresh),
  (``Array.set!, same 1),
  (``Array.setIfInBounds, same 1),
  (``Array.set, fresh),
  (``Array.uset, fresh),
  (``Array.swap, fresh),
  (``Array.swapIfInBounds, same 1),
  (``Array.size, reads),
  (``Array.usize, reads),
  (``Array.get!Internal, reads),
  (`Array.get!InternalBorrowed, reads),
  (``Array.getInternal, reads),
  (`Array.getInternalBorrowed, reads),
  (``ByteArray.emptyWithCapacity, fresh),
  (``ByteArray.push, fresh),
  (``ByteArray.set!, same 0),
  (``ByteArray.mk, fresh),
  (``ByteArray.data, fresh),
  (``ByteArray.copySlice, same 2),
  (``ByteArray.set, fresh),
  (``ByteArray.uset, fresh),
  (``ByteArray.size, reads),
  (``ByteArray.usize, reads),
  (``ByteArray.get!, reads),
  (``ByteArray.get, reads),
  (``ByteArray.uget, reads),
  (``ByteArray.hash, reads)
]

/-!
## Operations on array elements

These need more than a summary, because what they do depends on a slot. The checker follows them
directly (`elemOp` in `Check.lean`); this table says which argument is the array, the index and
the value.

* **read**: the element at a slot. The array still holds it. `owned` reads return a reference of
  their own; borrowed reads do not.
* **store**: overwrite a slot. On a unique array this happens in place and releases what the slot
  held, which is how an element taken out becomes the caller's alone.
* **push**: add an element.
* **keep**: the same array back with the same elements (`reorders`: possibly in other slots).
-/

inductive ElemOp where
  | read (owned : Bool)
  | store
  | push
  | keep (reorders : Bool)
  deriving Inhabited, BEq

structure ElemPrim where
  op : ElemOp
  arr : Nat
  idx : Nat := 0
  val : Nat := 0
  /-- Has a path that returns the array as it came, without making it the caller's own: out of
  range, or after a panic. The result is then only as unique as the argument was. -/
  handsBack : Bool := false
  /-- A read that, out of range, panics and returns the type's default value instead: a constant
  everyone shares. What it returns is then never known to be the element. -/
  orDefault : Bool := false
  deriving Inhabited

def elemPrims : Std.HashMap Name ElemPrim := Std.HashMap.ofList [
  (``Array.getInternal, { op := .read true, arr := 1, idx := 2 }),
  (``Array.get!Internal, { op := .read true, arr := 2, idx := 3, orDefault := true }),
  (``Array.uget, { op := .read true, arr := 1, idx := 2 }),
  (`Array.getInternalBorrowed, { op := .read false, arr := 1, idx := 2 }),
  (`Array.get!InternalBorrowed, { op := .read false, arr := 2, idx := 3, orDefault := true }),
  (`Array.ugetBorrowed, { op := .read false, arr := 1, idx := 2 }),
  (``Array.set, { op := .store, arr := 1, idx := 2, val := 3 }),
  (``Array.set!, { op := .store, arr := 1, idx := 2, val := 3, handsBack := true }),
  (``Array.setIfInBounds, { op := .store, arr := 1, idx := 2, val := 3, handsBack := true }),
  (``Array.uset, { op := .store, arr := 1, idx := 2, val := 3 }),
  (``Array.push, { op := .push, arr := 1, val := 2 }),
  (``Array.pop, { op := .keep false, arr := 1 }),
  (``Array.swap, { op := .keep true, arr := 1 }),
  (``Array.swapIfInBounds, { op := .keep true, arr := 1, handsBack := true })
]

/-- Fresh arrays with no elements: trivially, every element is held by the array alone. -/
def emptyArrays : List Name := [``Array.mkEmpty, ``Array.emptyWithCapacity]

end Unique

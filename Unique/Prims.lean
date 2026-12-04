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
* **reads**: nothing passed by reference is kept, and the result carries no promise.
-/

public meta section

namespace Unique
open Lean

private def fresh : Summary := { result := .tracked #[] #[] none }

private def reads : Summary := { result := .shared }

def primTable : Std.HashMap Name Summary := Std.HashMap.ofList [
  (``Array.mkEmpty, fresh),
  (``Array.emptyWithCapacity, fresh),
  (``Array.replicate, fresh),
  (``Array.push, fresh),
  (``Array.pop, fresh),
  (``Array.set!, fresh),
  (``Array.setIfInBounds, fresh),
  (``Array.set, fresh),
  (``Array.uset, fresh),
  (``Array.swap, fresh),
  (``Array.swapIfInBounds, fresh),
  (``Array.size, reads),
  (``Array.usize, reads),
  (``Array.get!Internal, reads),
  (`Array.get!InternalBorrowed, reads),
  (``Array.getInternal, reads),
  (`Array.getInternalBorrowed, reads),
  (``ByteArray.emptyWithCapacity, fresh),
  (``ByteArray.push, fresh),
  (``ByteArray.set!, fresh),
  (``ByteArray.set, fresh),
  (``ByteArray.uset, fresh),
  (``ByteArray.size, reads),
  (``ByteArray.usize, reads),
  (``ByteArray.get!, reads),
  (``ByteArray.get, reads),
  (``ByteArray.uget, reads)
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
  deriving Inhabited

def elemPrims : Std.HashMap Name ElemPrim := Std.HashMap.ofList [
  (``Array.getInternal, { op := .read true, arr := 1, idx := 2 }),
  (``Array.get!Internal, { op := .read true, arr := 2, idx := 3 }),
  (``Array.uget, { op := .read true, arr := 1, idx := 2 }),
  (`Array.getInternalBorrowed, { op := .read false, arr := 1, idx := 2 }),
  (`Array.get!InternalBorrowed, { op := .read false, arr := 2, idx := 3 }),
  (`Array.ugetBorrowed, { op := .read false, arr := 1, idx := 2 }),
  (``Array.set, { op := .store, arr := 1, idx := 2, val := 3 }),
  (``Array.set!, { op := .store, arr := 1, idx := 2, val := 3 }),
  (``Array.setIfInBounds, { op := .store, arr := 1, idx := 2, val := 3 }),
  (``Array.uset, { op := .store, arr := 1, idx := 2, val := 3 }),
  (``Array.push, { op := .push, arr := 1, val := 2 }),
  (``Array.pop, { op := .keep false, arr := 1 }),
  (``Array.swap, { op := .keep true, arr := 1 }),
  (``Array.swapIfInBounds, { op := .keep true, arr := 1 })
]

/-- Fresh arrays with no elements: trivially, every element is held by the array alone. -/
def emptyArrays : List Name := [``Array.mkEmpty, ``Array.emptyWithCapacity]

end Unique

import UniqueTest.Common

/-!
# Recursive types

A condition on a parameter can reach into it: its field, that field's field. A list has no
deepest field, and neither has a tree. Without a bound on how far conditions reach, each round of
the checker's fixed point rests on one more step into the tail, and it never settles. These are
here so that it has to: before the bound, checking `keepSome` did not finish.
-/

set_option compiler.check true

namespace Recursive

def keepSome (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | x :: xs => if p x then x :: keepSome p xs else keepSome p xs

def append : List (Array Nat) → List (Array Nat) → List (Array Nat)
  | [], ys => ys
  | x :: xs, ys => x :: append xs ys

def rev (xs : List (Array Nat)) : List (Array Nat) := xs.foldl (fun acc x => x :: acc) []

inductive Tree where
  | leaf
  | node (l : Tree) (v : Array Nat) (r : Tree)

def Tree.ins (t : Tree) (x : Array Nat) : Tree :=
  match t with
  | .leaf => .node .leaf x .leaf
  | .node l v r => if x.size < v.size then .node (l.ins x) v r else .node l v (r.ins x)

def Tree.sum : Tree → Nat
  | .leaf => 0
  | .node l v r => l.sum + v.size + r.sum

/-- A unique array at the head of a list, taken out and updated: one step in, well within reach. -/
def bumpHead (n : Nat) : List (Array Nat) → Array Nat
  | [] => mk n
  | x :: _ => x.push 1

@[noinline] def runRecursive (n : Nat) : Nat :=
  let xs := rev (append [mk n, mk (n + 1)] [mk (n + 2)])
  let t := (Tree.leaf.ins (mk n)).ins (mk (n + 1))
  (keepSome (· > 1) [1, 2, 3]).length + xs.length + t.sum + (bumpCall (bumpHead n xs) 0).size

/-- info: 18 -/
#guard_msgs in
#eval runRecursive 3

end Recursive

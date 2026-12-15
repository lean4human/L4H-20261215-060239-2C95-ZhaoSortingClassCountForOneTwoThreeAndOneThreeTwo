import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Card

/-- The last two positions in the increasing triple 1-23 are adjacent. -/
def ZhaoTableFour.containsOneTwoThree (word : List Nat) : Prop :=
  ∃ i : Fin word.length, ∃ j : Fin word.length,
    i.val < j.val ∧ j.val + 1 < word.length ∧
      word[i.val]! < word[j.val]! ∧ word[j.val]! < word[j.val + 1]!

/-- The first two positions in the triple 13-2 are adjacent. -/
def ZhaoTableFour.containsOneThreeTwo (word : List Nat) : Prop :=
  ∃ i : Fin word.length, ∃ k : Fin word.length,
    i.val + 1 < k.val ∧
      word[i.val]! < word[k.val]! ∧ word[k.val]! < word[i.val + 1]!

def ZhaoTableFour.forbidden (word : List Nat) : Prop :=
  ZhaoTableFour.containsOneTwoThree word ∨ ZhaoTableFour.containsOneThreeTwo word

instance (word : List Nat) : Decidable (ZhaoTableFour.forbidden word) := by
  unfold ZhaoTableFour.forbidden ZhaoTableFour.containsOneTwoThree
    ZhaoTableFour.containsOneThreeTwo
  infer_instance

/-- Read the stack from top to bottom. Return the letters popped before the
next input letter can be pushed, followed by the new stack in the second component. -/
def ZhaoTableFour.push (x : Nat) : List Nat → List Nat × List Nat
  | [] => ([], [x])
  | top :: rest =>
    if ZhaoTableFour.forbidden (x :: top :: rest) then
      let pushed := ZhaoTableFour.push x rest
      (top :: pushed.1, pushed.2)
    else ([], x :: top :: rest)

/-- Process the input in order, then drain the stack from top to bottom. -/
def ZhaoTableFour.process : List Nat → List Nat → List Nat
  | [], stack => stack
  | x :: input, stack =>
    let pushed := ZhaoTableFour.push x stack
    pushed.1 ++ ZhaoTableFour.process input pushed.2

/-- A classical 231 occurrence, with no adjacency requirement. -/
def ZhaoTableFour.containsClassical231 (word : List Nat) : Prop :=
  ∃ i : Fin word.length, ∃ j : Fin word.length, ∃ k : Fin word.length,
    i.val < j.val ∧ j.val < k.val ∧
      word[k.val]! < word[i.val]! ∧ word[i.val]! < word[j.val]!

instance (word : List Nat) : Decidable (ZhaoTableFour.containsClassical231 word) := by
  unfold ZhaoTableFour.containsClassical231
  infer_instance

def ZhaoTableFour.sortingClassSize (n : Nat) : Nat :=
  (((List.range' 1 n).permutations').filter fun input =>
    decide (¬ ZhaoTableFour.containsClassical231 (ZhaoTableFour.process input []))).toFinset.card

/-- William Zhao, arXiv:2410.17057v1, Section 5, Table 4, A005183 row.
At n = 1 the factor n - 1 vanishes, so the natural-number expression gives 1. -/
def wishpool_target_prop : Prop :=
  ∀ n : Nat, 1 ≤ n → ZhaoTableFour.sortingClassSize n = (n - 1) * 2 ^ (n - 2) + 1

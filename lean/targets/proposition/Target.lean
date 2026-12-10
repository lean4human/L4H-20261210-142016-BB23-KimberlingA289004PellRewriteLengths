import Mathlib

/-- A greedy pass over the input word. A lone symbol is copied. -/
private def a289004Rewrite : List Bool → List Bool
  | false :: false :: xs => false :: false :: true :: false :: a289004Rewrite xs
  | false :: true :: xs => false :: false :: true :: a289004Rewrite xs
  | true :: false :: xs => false :: true :: false :: a289004Rewrite xs
  | true :: true :: xs => true :: a289004Rewrite (true :: xs)
  | [x] => [x]
  | [] => []

private def a289004Word : Nat → List Bool
  | 0 => [false, false]
  | n+1 => a289004Rewrite (a289004Word n)

private def a289004Length (n : Nat) : Int := (a289004Word n).length

/-- The independent integer sequence from OEIS A289004, indexed from zero. -/
private def a289004Sequence : Nat → Int
  | 0 => 2
  | 1 => 4
  | 2 => 7
  | 3 => 11
  | 4 => 18
  | 5 => 31
  | 6 => 52
  | 7 => 89
  | 8 => 151
  | 9 => 257
  | n+10 => 2*a289004Sequence (n+9) - a289004Sequence (n+8) +
      2*a289004Sequence (n+6) - a289004Sequence (n+5) +
      a289004Sequence (n+3) - a289004Sequence (n+2) - a289004Sequence n
termination_by n => n

def wishpool_target_prop : Prop :=
  ∀ n : Nat, a289004Length n = a289004Sequence n

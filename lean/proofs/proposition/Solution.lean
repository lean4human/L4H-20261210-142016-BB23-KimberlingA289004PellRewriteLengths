-- trureturing-ref: 73b0d3f96f1c8961f0fb72258d149883db712fa6
import Target
import D5.S1.Words.KimberlingA289004Refutation

open private a289004Rewrite a289004Word a289004Length a289004Sequence from Target
open D5.S1.Words.KimberlingA289004Refutation

private theorem Kimberling.rewrite_eq (w : List Bool) : a289004Rewrite w = rewrite w := by
  induction w using List.twoStepInduction with
  | nil => simp only [a289004Rewrite, rewrite]
  | singleton x => simp only [a289004Rewrite, rewrite]
  | cons_cons x y xs ihPair ihTail =>
      cases x <;> cases y <;> simp only [a289004Rewrite, rewrite, ihPair, ihTail]

private theorem Kimberling.word_eq (n : Nat) : a289004Word n = word n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [a289004Word, word, Kimberling.rewrite_eq, ih]

private theorem Kimberling.sequence_eq (n : Nat) : a289004Sequence n = a n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 10
    · interval_cases n <;> simp only [a289004Sequence, a]
    · obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 10 := ⟨n - 10, by omega⟩
      rw [a289004Sequence, a]
      rw [ih (k + 9) (by omega), ih (k + 8) (by omega),
        ih (k + 6) (by omega), ih (k + 5) (by omega),
        ih (k + 3) (by omega), ih (k + 2) (by omega), ih k (by omega)]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply result
  intro n
  have hn := h n
  change ((a289004Word n).length : Int) = a289004Sequence n at hn
  rw [Kimberling.word_eq, Kimberling.sequence_eq] at hn
  exact hn

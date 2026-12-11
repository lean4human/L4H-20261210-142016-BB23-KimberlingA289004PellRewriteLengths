-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target
import D5.S1.Words.KimberlingA289004Refutation

section

-- Give the imported private definitions names in this proof scope.
run_cmd
  Lean.Elab.Command.modifyScope fun scope =>
    let names := [`a289004Rewrite, `a289004Word, `a289004Length, `a289004Sequence]
    let declarations := names.map fun name =>
      Lean.OpenDecl.explicit name (Lean.mkPrivateNameCore `Target name)
    { scope with openDecls := declarations ++ scope.openDecls }

open D5.S1.Words.KimberlingA289004Refutation (rewrite word a)

private theorem rewrite_eq (input : List Bool) :
    a289004Rewrite input = rewrite input := by
  match input with
  | [] => simp only [a289004Rewrite, rewrite]
  | [x] => cases x <;> simp only [a289004Rewrite, rewrite]
  | x :: y :: xs =>
    cases x <;> cases y
    · simp only [a289004Rewrite, rewrite, rewrite_eq xs]
    · simp only [a289004Rewrite, rewrite, rewrite_eq xs]
    · simp only [a289004Rewrite, rewrite, rewrite_eq xs]
    · simp only [a289004Rewrite, rewrite, rewrite_eq (true :: xs)]
termination_by input.length
decreasing_by all_goals simp_wf <;> omega

private theorem word_eq (n : Nat) : a289004Word n = word n := by
  induction n with
  | zero => simp only [a289004Word, word]
  | succ n ih => simp only [a289004Word, word, rewrite_eq, ih]

private theorem sequence_eq (n : Nat) : a289004Sequence n = a n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases initial : n < 10
    · interval_cases n <;> simp only [a289004Sequence, a]
    · obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 10 := ⟨n - 10, by omega⟩
      rw [a289004Sequence, a, ih (k + 9) (by omega), ih (k + 8) (by omega),
        ih (k + 6) (by omega), ih (k + 5) (by omega), ih (k + 3) (by omega),
        ih (k + 2) (by omega), ih k (by omega)]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro agreement
  apply D5.S1.Words.KimberlingA289004Refutation.result
  intro n
  have hn : a289004Length n = a289004Sequence n := agreement n
  change Int.ofNat (a289004Word n).length = a289004Sequence n at hn
  change Int.ofNat (word n).length = a n
  simpa only [word_eq, sequence_eq] using hn

end

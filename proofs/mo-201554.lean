import OMAStatements.S_mo_201554

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Polynomial OMA.S_mo_201554

private lemma Z_eq_0 : Z 0 = 1 := by
  simp [Z]

private lemma Z_eq_1 : Z 1 = X + 1 := by
  simp [Z, Finset.sum_range_succ, Nat.descFactorial]

private lemma Z_eq_2 : Z 2 = X ^ 2 + 2 * X + 2 := by
  simp [Z, Finset.sum_range_succ, Nat.descFactorial]

private lemma Z_eq_3 : Z 3 = X ^ 3 + 3 * X ^ 2 + 6 * X + 6 := by
  simp [Z, Finset.sum_range_succ, Nat.descFactorial]

private lemma Z_eq_4 : Z 4 = X ^ 4 + 4 * X ^ 3 + 12 * X ^ 2 + 24 * X + 24 := by
  simp [Z, Finset.sum_range_succ, Nat.descFactorial]

private lemma Z_eq_5 : Z 5 = X ^ 5 + 5 * X ^ 4 + 20 * X ^ 3 + 60 * X ^ 2 + 120 * X + 120 := by
  simp [Z, Finset.sum_range_succ, Nat.descFactorial]

private lemma Z_eq_6 : Z 6 = X ^ 6 + 6 * X ^ 5 + 30 * X ^ 4 + 120 * X ^ 3 + 360 * X ^ 2 + 720 * X + 720 := by
  simp [Z, Finset.sum_range_succ, Nat.descFactorial]

theorem OMA.solution : type_of% @OMA.S_mo_201554.main := by
  intro n hn
  rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
  interval_cases n
  · simp only [D, R, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul,
      Finset.sum_range_succ, Finset.sum_range_zero, Z_eq_0, Z_eq_1, Z_eq_2]
    norm_num [Nat.factorial, Nat.choose]
    ring
  · simp only [D, R, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul,
      Finset.sum_range_succ, Finset.sum_range_zero, Z_eq_1, Z_eq_2, Z_eq_3]
    norm_num [Nat.factorial, Nat.choose]
    ring
  · simp only [D, R, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul,
      Finset.sum_range_succ, Finset.sum_range_zero, Z_eq_2, Z_eq_3, Z_eq_4]
    norm_num [Nat.factorial, Nat.choose]
    ring
  · simp only [D, R, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul,
      Finset.sum_range_succ, Finset.sum_range_zero, Z_eq_3, Z_eq_4, Z_eq_5]
    norm_num [Nat.factorial, Nat.choose]
    ring
  · simp only [D, R, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul,
      Finset.sum_range_succ, Finset.sum_range_zero, Z_eq_4, Z_eq_5, Z_eq_6]
    norm_num [Nat.factorial, Nat.choose]
    ring

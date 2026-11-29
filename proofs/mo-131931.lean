import OMAStatements.S_mo_131931

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_131931.main := by
  have h1 : (540 : ℕ) ^ 2 + 360 ^ 2 + 1 ^ 2 = 649 ^ 2 := by norm_num
  set s : ℝ := Real.sqrt (540 ^ 2 + 360 ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 421200 := by
    dsimp [s]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hlo : (648.99922958 : ℝ) < s := by
    by_contra h
    push_neg at h
    nlinarith
  have hhi : s < (648.99922959 : ℝ) := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [abs_lt]
    constructor <;> linarith
  · rw [abs_lt]
    constructor <;> linarith

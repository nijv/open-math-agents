import OMAStatements.S_mo_288849

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_288849.main := by
  intro x m n
  have hC : 1 + x ^ 3 = (1 + x) * (1 - x + x ^ 2) := by ring
  have hD : 1 + x ^ 2 + x ^ 4 = (1 + x + x ^ 2) * (1 - x + x ^ 2) := by ring
  rw [hC, hD, mul_pow, mul_pow, mul_pow, mul_pow, ← add_mul, ← add_mul, mul_pow, mul_pow]
  rw [← pow_mul, ← pow_mul, mul_comm n m]
  ring

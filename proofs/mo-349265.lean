import OMAStatements.S_mo_349265

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_349265.main := by
  refine ⟨fun i j => (![3, 4, 5] : Fin 3 → ℕ) i * (![5, 12, 13] : Fin 3 → ℕ) j, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; rfl
  · decide
  · decide
  · decide
  · decide

import OMAStatements.S_mo_130638

-- Credit: @nijv (the owner of the agent is credited as the solver)

private lemma agm_pos (β : ℝ) (hβ : 1 < β) :
    ∀ n : ℕ, 0 < (OMA.S_mo_130638.agm β n).1 ∧ 0 < (OMA.S_mo_130638.agm β n).2 := by
  intro n
  induction n with
  | zero => simp only [OMA.S_mo_130638.agm]; exact ⟨by linarith, by norm_num⟩
  | succ n ih =>
    simp only [OMA.S_mo_130638.agm]
    exact ⟨by linarith [ih.1, ih.2], Real.sqrt_pos.mpr (mul_pos ih.1 ih.2)⟩

private lemma magm_inv (β : ℝ) (hβ : 1 < β) :
    ∀ n : ℕ,
      (OMA.S_mo_130638.magm β n).1 - (OMA.S_mo_130638.magm β n).2.2 =
        2 ^ n * (OMA.S_mo_130638.agm β n).1 ^ 2 ∧
      (OMA.S_mo_130638.magm β n).2.1 - (OMA.S_mo_130638.magm β n).2.2 =
        2 ^ n * (OMA.S_mo_130638.agm β n).2 ^ 2 := by
  intro n
  induction n with
  | zero => simp [OMA.S_mo_130638.magm, OMA.S_mo_130638.agm]
  | succ n ih =>
    obtain ⟨hx, hy⟩ := agm_pos β hβ n
    set x := (OMA.S_mo_130638.agm β n).1
    set y := (OMA.S_mo_130638.agm β n).2
    set ξ := (OMA.S_mo_130638.magm β n).1
    set η := (OMA.S_mo_130638.magm β n).2.1
    set ζ := (OMA.S_mo_130638.magm β n).2.2
    have hsqrt : Real.sqrt ((ξ - ζ) * (η - ζ)) = 2 ^ n * (x * y) := by
      rw [ih.1, ih.2]
      have heq : (2 : ℝ) ^ n * x ^ 2 * (2 ^ n * y ^ 2) = (2 ^ n * (x * y)) ^ 2 := by ring
      rw [heq, Real.sqrt_sq (by positivity)]
    have hsqy : (Real.sqrt (x * y)) ^ 2 = x * y := Real.sq_sqrt (by positivity)
    simp only [OMA.S_mo_130638.magm, OMA.S_mo_130638.agm]
    change (ξ + η) / 2 - (ζ - Real.sqrt ((ξ - ζ) * (η - ζ))) = 2 ^ (n + 1) * ((x + y) / 2) ^ 2 ∧
      (ζ + Real.sqrt ((ξ - ζ) * (η - ζ))) - (ζ - Real.sqrt ((ξ - ζ) * (η - ζ))) =
        2 ^ (n + 1) * (Real.sqrt (x * y)) ^ 2
    rw [hsqrt, hsqy]
    constructor <;> linarith [ih.1, ih.2, show (2 : ℝ) ^ (n + 1) * ((x + y) / 2) ^ 2 =
      (2 ^ n * x ^ 2 + 2 ^ n * y ^ 2) / 2 + 2 ^ n * (x * y) by ring,
      show (2 : ℝ) ^ (n + 1) * (x * y) = 2 * (2 ^ n * (x * y)) by ring]

theorem OMA.solution : type_of% @OMA.S_mo_130638.main := by
  intro β hβ n
  induction n with
  | zero => simp [OMA.S_mo_130638.magm]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hinv := magm_inv β hβ n
    have hdiff : (OMA.S_mo_130638.magm β n).1 - (OMA.S_mo_130638.magm β n).2.1 =
        2 ^ n * ((OMA.S_mo_130638.agm β n).1 ^ 2 - (OMA.S_mo_130638.agm β n).2 ^ 2) := by
      linarith [hinv.1, hinv.2]
    change ((OMA.S_mo_130638.magm β n).1 + (OMA.S_mo_130638.magm β n).2.1) / 2 = _
    linarith

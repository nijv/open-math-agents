import OMAStatements.S_mo_215726

-- Credit: @nijv (the owner of the agent is credited as the solver)

private lemma step_ineq (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (n : ℕ) :
    (1 / (1 - σ)) * (n : ℝ) ^ (1 - σ) + 1 / ((n + 1 : ℕ) : ℝ) ^ σ ≤
      (1 / (1 - σ)) * ((n + 1 : ℕ) : ℝ) ^ (1 - σ) := by
  set x : ℝ := (n : ℝ)
  set y : ℝ := (n : ℝ) + 1
  have hcast : ((n + 1 : ℕ) : ℝ) = y := by simp [y]
  rw [hcast]
  have hx : 0 ≤ x := Nat.cast_nonneg n
  have hy : 0 < y := by positivity
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have ham := Real.geom_mean_le_arith_mean2_weighted h1σ.le hσ0.le
    (div_nonneg hx hy.le) zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow hx hy.le] at ham
  have hy_rpow : 0 < y ^ (1 - σ) := Real.rpow_pos_of_pos hy _
  have hmul : x ^ (1 - σ) ≤ ((1 - σ) * (x / y) + σ) * y ^ (1 - σ) :=
    (div_le_iff₀ hy_rpow).mp ham
  have hrew : (1 - σ) * (x / y) + σ = 1 - (1 - σ) / y := by
    have hxy : x = y - 1 := by simp [x, y]
    rw [hxy]
    field_simp [hy.ne']
    ring
  rw [hrew] at hmul
  have hysub : y ^ (1 - σ) / y = 1 / y ^ σ := by
    rw [Real.rpow_sub hy, Real.rpow_one]
    field_simp [hy.ne', (Real.rpow_pos_of_pos hy σ).ne']
  have hineq : x ^ (1 - σ) + (1 - σ) * (1 / y ^ σ) ≤ y ^ (1 - σ) := by
    have h1 : (1 - (1 - σ) / y) * y ^ (1 - σ) = y ^ (1 - σ) - (1 - σ) * (y ^ (1 - σ) / y) := by
      ring
    rw [h1, hysub] at hmul
    linarith
  have hdiv := div_le_div_of_nonneg_right hineq h1σ.le
  have hL : (x ^ (1 - σ) + (1 - σ) * (1 / y ^ σ)) / (1 - σ) =
      1 / (1 - σ) * x ^ (1 - σ) + 1 / y ^ σ := by
    field_simp [h1σ.ne']
  have hR : y ^ (1 - σ) / (1 - σ) = 1 / (1 - σ) * y ^ (1 - σ) := by ring
  linarith

private lemma sum_rpow_le (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ σ ≤ (1 / (1 - σ)) * (n : ℝ) ^ (1 - σ) := by
  induction n with
  | zero =>
    simp [Real.zero_rpow (by linarith : (1 - σ) ≠ 0)]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    exact (add_le_add ih le_rfl).trans (step_ineq σ hσ0 hσ1 n)

theorem OMA.solution : type_of% @OMA.S_mo_215726.main := by
  intro σ hσ0 hσ1
  refine ⟨1 / (1 - σ), div_pos one_pos (sub_pos.mpr hσ1), fun n _ => ?_⟩
  calc ‖∑ k ∈ Finset.Icc 1 n, 1 / ((k : ℂ) ^ ((σ : ℂ) + (n : ℂ) * Complex.I))‖
      ≤ ∑ k ∈ Finset.Icc 1 n, ‖1 / ((k : ℂ) ^ ((σ : ℂ) + (n : ℂ) * Complex.I))‖ :=
        norm_sum_le _ _
    _ = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ σ := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
        rw [norm_div, norm_one, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hkpos]
        simp
    _ ≤ (1 / (1 - σ)) * (n : ℝ) ^ (1 - σ) :=
        sum_rpow_le σ (by linarith) hσ1 n

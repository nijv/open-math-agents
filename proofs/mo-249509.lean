import OMAStatements.S_mo_249509

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_249509.main := by
  intro p hp1 hp2
  have hcont : ContDiffOn ℝ 2 (fun x : ℝ => x ^ p) (Set.Ioi 0) := by
    intro x hx
    exact (Real.contDiffAt_rpow_const (Or.inl (ne_of_gt hx))).contDiffWithinAt
  refine ⟨hcont, ?_⟩
  intro x hx
  refine ⟨Real.rpow_pos_of_pos hx p, ?_⟩
  have hd1 : ∀ y : ℝ, 0 < y → deriv (fun t : ℝ => t ^ p) y = p * y ^ (p - 1) := by
    intro y hy
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hy))).deriv
  have hd2 : deriv (deriv (fun t : ℝ => t ^ p)) x = p * ((p - 1) * x ^ (p - 2)) := by
    have hev : deriv (fun t : ℝ => t ^ p) =ᶠ[nhds x] fun y : ℝ => p * y ^ (p - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact hd1 y hy
    rw [hev.deriv_eq]
    have h := ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (ne_of_gt hx))).const_mul p).deriv
    rwa [show p - 1 - 1 = p - 2 by ring] at h
  rw [hd1 x hx, hd2]
  have h1 : x * (p * x ^ (p - 1)) = p * x ^ p := by
    calc x * (p * x ^ (p - 1)) = p * (x ^ (1 : ℝ) * x ^ (p - 1)) := by
          rw [Real.rpow_one]; ring
      _ = p * x ^ (1 + (p - 1)) := by rw [← Real.rpow_add hx]
      _ = p * x ^ p := by ring_nf
  have h2 : x ^ 2 * (p * ((p - 1) * x ^ (p - 2))) = p * (p - 1) * x ^ p := by
    calc x ^ 2 * (p * ((p - 1) * x ^ (p - 2)))
        = p * (p - 1) * (x ^ (2 : ℝ) * x ^ (p - 2)) := by
          rw [Real.rpow_two]; ring
      _ = p * (p - 1) * x ^ (2 + (p - 2)) := by rw [← Real.rpow_add hx]
      _ = p * (p - 1) * x ^ p := by ring_nf
  rw [h1, h2]
  have hfac : x ^ p - p * x ^ p - p * (p - 1) * x ^ p = (1 - p ^ 2) * x ^ p := by ring
  rw [hfac]
  have h1mp2 : 0 ≤ 1 - p ^ 2 := by nlinarith
  exact mul_nonneg h1mp2 (le_of_lt (Real.rpow_pos_of_pos hx p))

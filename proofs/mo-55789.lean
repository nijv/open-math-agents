import OMAStatements.S_mo_55789

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_55789.main := by
  intro h g hh_bd hh_int hg_bd hg_int μ₁ μ₂ hμ₁0 hμ₁1 hμ₂4 hμ₂3
  have hz0p : (0 : ZMod 5) + 1 = 1 := by decide
  have hz0m : (0 : ZMod 5) - 1 = 4 := by decide
  have hz1p : (1 : ZMod 5) + 1 = 2 := by decide
  have hz1m : (1 : ZMod 5) - 1 = 0 := by decide
  have hz2p : (2 : ZMod 5) + 1 = 3 := by decide
  have hz2m : (2 : ZMod 5) - 1 = 1 := by decide
  have hz3p : (3 : ZMod 5) + 1 = 4 := by decide
  have hz3m : (3 : ZMod 5) - 1 = 2 := by decide
  have hz4p : (4 : ZMod 5) + 1 = 0 := by decide
  have hz4m : (4 : ZMod 5) - 1 = 3 := by decide
  constructor
  · intro y hy
    rw [Finset.sum_pair (by decide : (0 : ZMod 5) ≠ 1)]
    have h0 := hh_int y 0 (by decide)
    have h1 := hh_int y 1 (by decide)
    have h2 := hh_int y 2 (by decide)
    have h3 := hh_bd y 3 (by decide)
    have h4 := hh_bd y 4 (by decide)
    rw [hz0p, hz0m] at h0
    rw [hz1p, hz1m] at h1
    rw [hz2p, hz2m] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · simp only [↓reduceIte, show (4 : ZMod 5) ≠ 3 by decide] at h3 h4
      rw [hμ₁0, hμ₁1, hμ₂3]
      linarith
    · simp only [↓reduceIte, show (3 : ZMod 5) ≠ 4 by decide] at h3 h4
      rw [hμ₁0, hμ₁1, hμ₂4]
      linarith
  · intro y hy
    rw [Finset.sum_pair (by decide : (3 : ZMod 5) ≠ 4)]
    have g0 := hg_bd y 0 (by decide)
    have g1 := hg_bd y 1 (by decide)
    have g2 := hg_int y 2 (by decide)
    have g3 := hg_int y 3 (by decide)
    have g4 := hg_int y 4 (by decide)
    rw [hz2p, hz2m] at g2
    rw [hz3p, hz3m] at g3
    rw [hz4p, hz4m] at g4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · simp only [↓reduceIte, show (1 : ZMod 5) ≠ 0 by decide] at g0 g1
      rw [hμ₂3, hμ₂4, hμ₁0]
      linarith
    · simp only [↓reduceIte, show (0 : ZMod 5) ≠ 1 by decide] at g0 g1
      rw [hμ₂3, hμ₂4, hμ₁1]
      linarith

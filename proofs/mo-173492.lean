import OMAStatements.S_mo_173492

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped Topology
open Filter Set OMA.S_mo_173492

namespace Mo173492Proof

private lemma summable_inv_succ_sq : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have h := hasSum_zeta_two.summable.comp_injective Nat.succ_injective
  simpa [Function.comp_def, Nat.cast_succ] using h

private lemma li2_one : Li2 1 = Real.pi ^ 2 / 6 := by
  have h1 := hasSum_zeta_two.summable.tsum_eq_zero_add
  have h2 : ∑' n : ℕ, 1 / (n : ℝ) ^ 2 = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  rw [h2] at h1
  simp only [Li2, one_pow, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h1 ⊢
  linarith [show (1 : ℝ) / (0 : ℝ) ^ 2 = 0 by norm_num]

private lemma li2_zero : Li2 0 = 0 := by
  simp [Li2]

private lemma continuousOn_li2 : ContinuousOn Li2 (Icc 0 1) := by
  refine continuousOn_tsum (u := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2)
    (fun n => ((continuous_pow (n + 1)).div_const _).continuousOn)
    summable_inv_succ_sq ?_
  intro n x hx
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hx.1, abs_of_nonneg (sq_nonneg _)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ hx.1 hx.2) (sq_nonneg _)

private lemma hasDerivAt_li2 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt Li2 (-Real.log (1 - x) / x) x := by
  set r : ℝ := (x + 1) / 2 with hr
  have hr_pos : 0 < r := by linarith [hx.1, hr]
  have hr_lt : r < 1 := by linarith [hx.2, hr]
  have hxr : x < r := by linarith [hx.2, hr]
  have hx_mem : x ∈ Ioo (-r) r := ⟨by linarith [hx.1], hxr⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr_pos⟩
  have hderiv_tsum : HasDerivAt Li2 (∑' n : ℕ, x ^ n / ((n : ℝ) + 1)) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n (y : ℝ) => y ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
      (g' := fun n (y : ℝ) => y ^ n / ((n : ℝ) + 1))
      (u := fun n : ℕ => r ^ n)
      (t := Ioo (-r) r)
      (summable_geometric_of_lt_one hr_pos.le hr_lt)
      isOpen_Ioo isPreconnected_Ioo ?_ ?_ h0_mem ?_ hx_mem
    · intro n y _
      have hd : HasDerivAt (fun z : ℝ => z ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
          (((n + 1 : ℕ) : ℝ) * y ^ n / ((n : ℝ) + 1) ^ 2) y :=
        (hasDerivAt_pow (n + 1) y).div_const (((n : ℝ) + 1) ^ 2)
      have heq : ((n + 1 : ℕ) : ℝ) * y ^ n / ((n : ℝ) + 1) ^ 2 = y ^ n / ((n : ℝ) + 1) := by
        have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hne]
      rwa [heq] at hd
    · intro n y hy
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      have hyr : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      have h1 : |y| ^ n / ((n : ℝ) + 1) ≤ |y| ^ n :=
        div_le_self (pow_nonneg (abs_nonneg y) n) (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
      exact h1.trans (pow_le_pow_left₀ (abs_nonneg y) hyr n)
    · simp
  have hlog : HasSum (fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1)) (-Real.log (1 - x)) := by
    have habs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
    simpa [Nat.cast_add, Nat.cast_one] using Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hsum : ∑' n : ℕ, x ^ n / ((n : ℝ) + 1) = -Real.log (1 - x) / x := by
    have hx0 : x ≠ 0 := hx.1.ne'
    have hdiv := hlog.div_const x
    rw [← hdiv.tsum_eq]
    congr 1
    ext n
    rw [pow_succ]
    field_simp [hx0]
  rwa [hsum] at hderiv_tsum

private noncomputable def eulerF (x : ℝ) : ℝ :=
  Li2 x + Li2 (1 - x) + Real.log x * Real.log (1 - x)

private lemma hasDerivAt_eulerF {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt eulerF 0 x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x : 1 - x ∈ Ioo 0 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1x0 : 1 - x ≠ 0 := h1x.1.ne'
  have hd1 : HasDerivAt (fun t : ℝ => Li2 t) (-Real.log (1 - x) / x) x := hasDerivAt_li2 hx
  have hd_sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    have h : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    rwa [zero_sub] at h
  have hd2 : HasDerivAt (fun t : ℝ => Li2 (1 - t)) ((-Real.log (1 - (1 - x)) / (1 - x)) * (-1)) x :=
    (hasDerivAt_li2 h1x).comp x hd_sub
  have hd_log1 : HasDerivAt (fun t : ℝ => Real.log t) x⁻¹ x := Real.hasDerivAt_log hx0
  have hd_log2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log h1x0).comp x hd_sub
  have hd3 : HasDerivAt (fun t : ℝ => Real.log t * Real.log (1 - t))
      (x⁻¹ * Real.log (1 - x) + Real.log x * ((1 - x)⁻¹ * (-1))) x :=
    hd_log1.mul hd_log2
  have htot : HasDerivAt eulerF
      (-Real.log (1 - x) / x + (-Real.log (1 - (1 - x)) / (1 - x)) * (-1) +
        (x⁻¹ * Real.log (1 - x) + Real.log x * ((1 - x)⁻¹ * (-1)))) x :=
    (hd1.add hd2).add hd3
  have hzero : -Real.log (1 - x) / x + (-Real.log (1 - (1 - x)) / (1 - x)) * (-1) +
      (x⁻¹ * Real.log (1 - x) + Real.log x * ((1 - x)⁻¹ * (-1))) = 0 := by
    have h11 : 1 - (1 - x) = x := by ring
    rw [h11]
    field_simp [hx0, h1x0]
    ring
  rwa [hzero] at htot

private lemma eulerF_eq_of_lt {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) (hab : a < b) :
    eulerF a = eulerF b := by
  have hsub : Icc a b ⊆ Ioo 0 1 := fun t ht => ⟨lt_of_lt_of_le ha.1 ht.1, lt_of_le_of_lt ht.2 hb.2⟩
  have hcont : ContinuousOn eulerF (Icc a b) :=
    fun t ht => (hasDerivAt_eulerF (hsub ht)).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt eulerF 0 t :=
    fun t ht => hasDerivAt_eulerF (hsub (Ioo_subset_Icc_self ht))
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope eulerF (fun _ => 0) hab hcont hderiv
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hdiff : eulerF b - eulerF a = 0 := by
    have := (div_eq_zero_iff.mp hc.symm).resolve_right hne
    exact this
  linarith

private lemma eulerF_const {x : ℝ} (hx : x ∈ Ioo 0 1) :
    eulerF x = eulerF (1 / 2) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  rcases lt_trichotomy x (1 / 2) with hlt | heq | hgt
  · exact eulerF_eq_of_lt hx hhalf hlt
  · rw [heq]
  · exact (eulerF_eq_of_lt hhalf hx hgt).symm

private lemma tendsto_log_mul_log_sub :
    Tendsto (fun x : ℝ => Real.log x * Real.log (1 - x)) (𝓝[Ioo 0 1] 0) (𝓝 0) := by
  have hmul : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[Ioo 0 1] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => x * Real.log x) (𝓝 0) (𝓝 (0 * Real.log 0)) :=
      Real.continuous_mul_log.tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun x : ℝ => Real.log (1 - x) / x) (𝓝[Ioo 0 1] 0) (𝓝 (-1)) := by
    have hd : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
        have h : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) 0 :=
          (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
        rwa [zero_sub] at h
      have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - (0 : ℝ))⁻¹ * (-1)) 0 :=
        (Real.hasDerivAt_log (by norm_num : (1 - (0 : ℝ)) ≠ 0)).comp (0 : ℝ) h1
      have hval : (1 - (0 : ℝ))⁻¹ * (-1) = -1 := by norm_num
      rwa [hval] at h2
    have hslope := hd.tendsto_slope_zero
    have hsub : Ioo (0 : ℝ) 1 ⊆ ({0}ᶜ : Set ℝ) := fun x hx h0 => by
      rw [Set.mem_singleton_iff] at h0; linarith [hx.1]
    have hmono := hslope.mono_left (nhdsWithin_mono 0 hsub)
    refine hmono.congr ?_
    intro x
    simp [smul_eq_mul, div_eq_inv_mul]
  have hprod : Tendsto (fun x : ℝ => (x * Real.log x) * (Real.log (1 - x) / x))
      (𝓝[Ioo 0 1] 0) (𝓝 (0 * (-1))) := hmul.mul hdiv
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx.1.ne'
  field_simp [hx0]

private lemma tendsto_eulerF :
    Tendsto eulerF (𝓝[Ioo 0 1] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
  have h1 : Tendsto Li2 (𝓝[Ioo 0 1] 0) (𝓝 0) := by
    have h := (continuousOn_li2 0 (by norm_num)).tendsto.mono_left
      (nhdsWithin_mono (0 : ℝ) Ioo_subset_Icc_self)
    rwa [li2_zero] at h
  have h2 : Tendsto (fun x : ℝ => Li2 (1 - x)) (𝓝[Ioo 0 1] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
    have hmap : Tendsto (fun x : ℝ => 1 - x) (𝓝[Ioo 0 1] 0) (𝓝[Icc 0 1] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Tendsto (fun x : ℝ => 1 - x) (𝓝 0) (𝓝 (1 - 0)) :=
          (continuous_const.sub continuous_id).tendsto 0
        simpa using hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h := (continuousOn_li2 1 (by norm_num)).tendsto.comp hmap
    rwa [li2_one] at h
  have h3 := tendsto_log_mul_log_sub
  have h : Tendsto eulerF (𝓝[Ioo 0 1] 0) (𝓝 (0 + Real.pi ^ 2 / 6 + 0)) := (h1.add h2).add h3
  have hv : (0 : ℝ) + Real.pi ^ 2 / 6 + 0 = Real.pi ^ 2 / 6 := by ring
  rwa [hv] at h

end Mo173492Proof

theorem OMA.solution : type_of% @OMA.S_mo_173492.main := by
  have hne : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num
  have hconst : Tendsto Mo173492Proof.eulerF (𝓝[Ioo 0 1] 0) (𝓝 (Mo173492Proof.eulerF (1 / 2))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (Mo173492Proof.eulerF_const hx).symm
  have heq : Mo173492Proof.eulerF (1 / 2) = Real.pi ^ 2 / 6 :=
    tendsto_nhds_unique hconst Mo173492Proof.tendsto_eulerF
  simp only [Mo173492Proof.eulerF] at heq
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, one_div, Real.log_inv] at heq
  have hsq : -Real.log 2 * -Real.log 2 = Real.log 2 ^ 2 := by ring
  linarith

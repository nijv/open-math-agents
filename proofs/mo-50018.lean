import OMAStatements.S_mo_50018

-- Credit: @nijv (the owner of the agent is credited as the solver)

section Helpers

open Pointwise

private lemma mem_rcoset {M : Type} [Group M] (A : Subgroup M) (x g : M) :
    g ∈ (A : Set M) * {x} ↔ ∃ a ∈ A, a * x = g := by
  rw [Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at hb
    exact ⟨a, ha, by rw [hb]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, x, Set.mem_singleton x, rfl⟩

private lemma not_strict_order
    {G : Type} [Group G] (G₁ G₂ G₃ : Subgroup G)
    [G₁.FiniteIndex] [G₂.FiniteIndex] [G₃.FiniteIndex]
    (x₁ x₂ x₃ : G)
    (h12 : Disjoint ((G₁ : Set G) * {x₁}) ((G₂ : Set G) * {x₂}))
    (h23 : Disjoint ((G₂ : Set G) * {x₂}) ((G₃ : Set G) * {x₃}))
    (h13 : Disjoint ((G₁ : Set G) * {x₁}) ((G₃ : Set G) * {x₃}))
    (hu1 : (G₁ : Set G) * ((G₂ : Set G) * {x₂}) ∪ (G₁ : Set G) * ((G₃ : Set G) * {x₃}) =
      (G₂ : Set G) * {x₂} ∪ (G₃ : Set G) * {x₃})
    (hu2 : (G₂ : Set G) * ((G₁ : Set G) * {x₁}) ∪ (G₂ : Set G) * ((G₃ : Set G) * {x₃}) =
      (G₁ : Set G) * {x₁} ∪ (G₃ : Set G) * {x₃})
    (hd12 : G₁.index < G₂.index)
    (hd23 : G₂.index < G₃.index) : False := by
  let K : Subgroup G := G₁.normalCore ⊓ G₂.normalCore ⊓ G₃.normalCore
  have hK1 : K ≤ G₁ := (inf_le_left.trans inf_le_left).trans G₁.normalCore_le
  have hK2 : K ≤ G₂ := (inf_le_left.trans inf_le_right).trans G₂.normalCore_le
  have hK3 : K ≤ G₃ := inf_le_right.trans G₃.normalCore_le
  have : K.Normal := inferInstance
  have : G₁.normalCore.FiniteIndex := Subgroup.finiteIndex_normalCore G₁
  have : G₂.normalCore.FiniteIndex := Subgroup.finiteIndex_normalCore G₂
  have : G₃.normalCore.FiniteIndex := Subgroup.finiteIndex_normalCore G₃
  have : K.FiniteIndex := inferInstance
  let H := G ⧸ K
  have : Finite H := Subgroup.finite_quotient_of_finiteIndex
  let π : G →* H := QuotientGroup.mk' K
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective K
  have hπ_ker : π.ker = K := QuotientGroup.ker_mk' K
  let H₁ : Subgroup H := G₁.map π
  let H₂ : Subgroup H := G₂.map π
  let H₃ : Subgroup H := G₃.map π
  let y₁ : H := π x₁
  let y₂ : H := π x₂
  let y₃ : H := π x₃
  let S₁ : Set H := (H₁ : Set H) * {y₁}
  let S₂ : Set H := (H₂ : Set H) * {y₂}
  let S₃ : Set H := (H₃ : Set H) * {y₃}
  have mem_coset_iff : ∀ {A : Subgroup G}, K ≤ A → ∀ (x g : G),
      g ∈ (A : Set G) * {x} ↔ π g ∈ (A.map π : Set H) * {π x} := by
    intro A hKA x g
    rw [mem_rcoset, mem_rcoset]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨π a, ⟨a, ha, rfl⟩, (map_mul π a x).symm⟩
    · rintro ⟨b, ⟨a, ha, rfl⟩, hmul⟩
      have hker : g * (a * x)⁻¹ ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, hmul, mul_inv_cancel]
      have hkA : g * (a * x)⁻¹ ∈ A := hKA (hπ_ker ▸ hker)
      refine ⟨g * (a * x)⁻¹ * a, A.mul_mem hkA ha, ?_⟩
      group
  have idx_eq : ∀ {A : Subgroup G}, K ≤ A → (A.map π).index = A.index := by
    intro A hKA
    have hcomap : (A.map π).comap π = A := by
      rw [Subgroup.comap_map_eq_self (hπ_ker.symm ▸ hKA)]
    rw [← Subgroup.index_comap_of_surjective _ hπ_surj, hcomap]
  have hS_ncard : ∀ (A : Subgroup H) (y : H), ((A : Set H) * {y}).ncard = (A : Set H).ncard := by
    intro A y
    rw [Set.mul_singleton, Set.ncard_image_of_injective _ (mul_left_injective y)]
  have hA_mul : ∀ {A : Subgroup G} (hKA : K ≤ A) (x : G),
      ((A.map π : Set H) * {π x}).ncard * A.index = Nat.card H := by
    intro A hKA x
    have hcard : ((A.map π : Set H)).ncard = Nat.card (A.map π) :=
      (Nat.card_coe_set_eq (A.map π : Set H)).symm
    rw [hS_ncard, hcard, ← idx_eq hKA, mul_comm, Subgroup.index_mul_card]
  have hS1_mul : S₁.ncard * G₁.index = Nat.card H := hA_mul hK1 x₁
  have hS2_mul : S₂.ncard * G₂.index = Nat.card H := hA_mul hK2 x₂
  have hS3_mul : S₃.ncard * G₃.index = Nat.card H := hA_mul hK3 x₃
  have hH_pos : 0 < Nat.card H := Nat.card_pos
  have hS1_pos : 0 < S₁.ncard := by
    by_contra h
    push Not at h
    have h0 : S₁.ncard = 0 := Nat.eq_zero_of_le_zero h
    rw [h0, zero_mul] at hS1_mul
    omega
  have hS2_pos : 0 < S₂.ncard := by
    by_contra h
    push Not at h
    have h0 : S₂.ncard = 0 := Nat.eq_zero_of_le_zero h
    rw [h0, zero_mul] at hS2_mul
    omega
  have hS2_lt_S1 : S₂.ncard < S₁.ncard := by
    have : S₂.ncard * G₂.index < S₁.ncard * G₂.index := by
      rw [hS2_mul, ← hS1_mul]
      exact Nat.mul_lt_mul_of_pos_left hd12 hS1_pos
    exact Nat.lt_of_mul_lt_mul_right this
  have hS3_lt_S2 : S₃.ncard < S₂.ncard := by
    have : S₃.ncard * G₃.index < S₂.ncard * G₃.index := by
      rw [hS3_mul, ← hS2_mul]
      exact Nat.mul_lt_mul_of_pos_left hd23 hS2_pos
    exact Nat.lt_of_mul_lt_mul_right this
  have hS3_lt_S1 : S₃.ncard < S₁.ncard := hS3_lt_S2.trans hS2_lt_S1
  have hS_disj23 : Disjoint S₂ S₃ := by
    refine Set.disjoint_left.2 fun z hz2 hz3 => ?_
    obtain ⟨g, rfl⟩ := hπ_surj z
    exact Set.disjoint_left.1 h23 ((mem_coset_iff hK2 x₂ g).2 hz2) ((mem_coset_iff hK3 x₃ g).2 hz3)
  have hS_disj13 : Disjoint S₁ S₃ := by
    refine Set.disjoint_left.2 fun z hz1 hz3 => ?_
    obtain ⟨g, rfl⟩ := hπ_surj z
    exact Set.disjoint_left.1 h13 ((mem_coset_iff hK1 x₁ g).2 hz1) ((mem_coset_iff hK3 x₃ g).2 hz3)
  have hU_mul : ∀ h ∈ H₁, ∀ z ∈ S₂ ∪ S₃, h * z ∈ S₂ ∪ S₃ := by
    rintro h ⟨a, ha, rfl⟩ z hz
    obtain ⟨g, rfl⟩ := hπ_surj z
    have hg : g ∈ (G₂ : Set G) * {x₂} ∪ (G₃ : Set G) * {x₃} := by
      rcases hz with hz | hz
      · exact Or.inl ((mem_coset_iff hK2 x₂ g).2 hz)
      · exact Or.inr ((mem_coset_iff hK3 x₃ g).2 hz)
    have hag : a * g ∈ (G₂ : Set G) * {x₂} ∪ (G₃ : Set G) * {x₃} := by
      rw [← hu1]
      rcases hg with hg | hg
      · exact Or.inl ⟨a, ha, g, hg, rfl⟩
      · exact Or.inr ⟨a, ha, g, hg, rfl⟩
    rw [← map_mul]
    rcases hag with hag | hag
    · exact Or.inl ((mem_coset_iff hK2 x₂ (a * g)).1 hag)
    · exact Or.inr ((mem_coset_iff hK3 x₃ (a * g)).1 hag)
  have hy2_mem : y₂ ∈ S₂ := (mem_rcoset H₂ y₂ y₂).2 ⟨1, H₂.one_mem, one_mul y₂⟩
  have hy3_mem : y₃ ∈ S₃ := (mem_rcoset H₃ y₃ y₃).2 ⟨1, H₃.one_mem, one_mul y₃⟩
  have hU_sub : S₂ ∪ S₃ ⊆ (H₁ : Set H) * {y₂} := by
    intro z hz
    by_contra hz_not
    let T₁ : Set H := (H₁ : Set H) * {y₂}
    let T₂ : Set H := (H₁ : Set H) * {z}
    have hT1_sub : T₁ ⊆ S₂ ∪ S₃ := by
      intro w hw
      rcases (mem_rcoset H₁ y₂ w).1 hw with ⟨h, hh, rfl⟩
      exact hU_mul h hh y₂ (Or.inl hy2_mem)
    have hT2_sub : T₂ ⊆ S₂ ∪ S₃ := by
      intro w hw
      rcases (mem_rcoset H₁ z w).1 hw with ⟨h, hh, rfl⟩
      exact hU_mul h hh z hz
    have hT_disj : Disjoint T₁ T₂ := by
      refine Set.disjoint_left.2 fun w hw1 hw2 => ?_
      rcases (mem_rcoset H₁ y₂ w).1 hw1 with ⟨h₁, hh₁, hEq1⟩
      rcases (mem_rcoset H₁ z w).1 hw2 with ⟨h₂, hh₂, hEq2⟩
      apply hz_not
      refine (mem_rcoset H₁ y₂ z).2 ⟨h₂⁻¹ * h₁, H₁.mul_mem (H₁.inv_mem hh₂) hh₁, ?_⟩
      calc (h₂⁻¹ * h₁) * y₂ = h₂⁻¹ * (h₁ * y₂) := by group
        _ = h₂⁻¹ * (h₂ * z) := by rw [hEq1, ← hEq2]
        _ = z := by group
    have hT1_card : T₁.ncard = S₁.ncard := by rw [hS_ncard, hS_ncard]
    have hT2_card : T₂.ncard = S₁.ncard := by rw [hS_ncard, hS_ncard]
    have hcard_le : (T₁ ∪ T₂).ncard ≤ (S₂ ∪ S₃).ncard :=
      Set.ncard_le_ncard (Set.union_subset hT1_sub hT2_sub) (Set.toFinite _)
    rw [Set.ncard_union_eq hT_disj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hS_disj23 (Set.toFinite _) (Set.toFinite _),
      hT1_card, hT2_card] at hcard_le
    omega
  have hH2_le_H1 : H₂ ≤ H₁ := by
    intro h hh
    have hm : h * y₂ ∈ (H₁ : Set H) * {y₂} :=
      hU_sub (Or.inl ((mem_rcoset H₂ y₂ (h * y₂)).2 ⟨h, hh, rfl⟩))
    rcases (mem_rcoset H₁ y₂ (h * y₂)).1 hm with ⟨h₁, hh₁, hEq⟩
    exact mul_right_cancel hEq ▸ hh₁
  have hH2_le_H3 : H₂ ≤ H₃ := by
    rintro h ⟨a, ha, rfl⟩
    have hax3 : a * x₃ ∈ (G₁ : Set G) * {x₁} ∪ (G₃ : Set G) * {x₃} := by
      rw [← hu2]
      exact Or.inr ⟨a, ha, x₃, (mem_rcoset G₃ x₃ x₃).2 ⟨1, G₃.one_mem, one_mul x₃⟩, rfl⟩
    have hmem : π a * y₃ ∈ S₁ ∪ S₃ := by
      rw [← map_mul]
      rcases hax3 with hax3 | hax3
      · exact Or.inl ((mem_coset_iff hK1 x₁ (a * x₃)).1 hax3)
      · exact Or.inr ((mem_coset_iff hK3 x₃ (a * x₃)).1 hax3)
    rcases hmem with h1 | h3
    · exfalso
      rcases (mem_rcoset H₁ y₁ (π a * y₃)).1 h1 with ⟨h₁, hh₁, hEq⟩
      have hpa1 : π a ∈ H₁ := hH2_le_H1 ⟨a, ha, rfl⟩
      have hy3_in_S1 : y₃ ∈ S₁ := by
        refine (mem_rcoset H₁ y₁ y₃).2 ⟨(π a)⁻¹ * h₁, H₁.mul_mem (H₁.inv_mem hpa1) hh₁, ?_⟩
        calc ((π a)⁻¹ * h₁) * y₁ = (π a)⁻¹ * (h₁ * y₁) := by group
          _ = (π a)⁻¹ * (π a * y₃) := by rw [hEq]
          _ = y₃ := by group
      exact Set.disjoint_left.1 hS_disj13 hy3_in_S1 hy3_mem
    · rcases (mem_rcoset H₃ y₃ (π a * y₃)).1 h3 with ⟨h₃, hh₃, hEq⟩
      exact mul_right_cancel hEq ▸ hh₃
  have hcard23 : S₂.ncard ≤ S₃.ncard := by
    rw [hS_ncard, hS_ncard]
    exact Set.ncard_le_ncard hH2_le_H3 (Set.toFinite _)
  omega

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_50018.main := by
  intro G _ G₁ G₂ G₃ _ _ _ x₁ x₂ x₃ h12 h23 h13 hu1 hu2 hu3
  by_contra h
  push Not at h
  rcases h with ⟨hne12, hne23, hne13⟩
  rcases lt_or_gt_of_ne hne12 with hlt12 | hlt21 <;>
  rcases lt_or_gt_of_ne hne23 with hlt23 | hlt32 <;>
  rcases lt_or_gt_of_ne hne13 with hlt13 | hlt31
  · exact not_strict_order G₁ G₂ G₃ x₁ x₂ x₃ h12 h23 h13 hu1 hu2 hlt12 hlt23
  · omega
  · exact not_strict_order G₁ G₃ G₂ x₁ x₃ x₂ h13 h23.symm h12
      (by simpa only [Set.union_comm] using hu1) hu3 hlt13 hlt32
  · exact not_strict_order G₃ G₁ G₂ x₃ x₁ x₂ h13.symm h12 h23.symm hu3
      (by simpa only [Set.union_comm] using hu1) hlt31 hlt12
  · exact not_strict_order G₂ G₁ G₃ x₂ x₁ x₃ h12.symm h13 h23 hu2 hu1 hlt21 hlt13
  · exact not_strict_order G₂ G₃ G₁ x₂ x₃ x₁ h23 h13.symm h12.symm
      (by simpa only [Set.union_comm] using hu2)
      (by simpa only [Set.union_comm] using hu3) hlt23 hlt31
  · omega
  · exact not_strict_order G₃ G₂ G₁ x₃ x₂ x₁ h23.symm h12.symm h13.symm
      (by simpa only [Set.union_comm] using hu3)
      (by simpa only [Set.union_comm] using hu2) hlt32 hlt21

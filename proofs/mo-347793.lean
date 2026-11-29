import OMAStatements.S_mo_347793

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Finset OMA.S_mo_347793

namespace OMA_mo_347793_Aux

private lemma sup_id_eq_biUnion {V : Type} [DecidableEq V] (S : Finset (Finset V)) :
    S.sup id = S.biUnion id := by
  ext x
  simp

private lemma isPM_eq_pair_compl {r : ℕ} (hr : 1 ≤ r)
    {H S : Finset (Finset (Fin (2 * r)))}
    (hH : ∀ e ∈ H, e.card = r) (hS : IsPM H S) {e : Finset (Fin (2 * r))} (he : e ∈ S) :
    S = {e, eᶜ} := by
  rcases hS with ⟨hSH, hdisj, hsup⟩
  have hcard_biUnion : (S.biUnion id).card = S.card * r := by
    rw [Finset.card_biUnion (fun a ha b hb hab => hdisj ha hb hab)]
    calc ∑ f ∈ S, (id f).card = ∑ _f ∈ S, r :=
          Finset.sum_congr rfl (fun f hf => hH f (hSH hf))
      _ = S.card * r := by simp
  have hcard_univ : (S.biUnion id).card = 2 * r := by
    rw [← sup_id_eq_biUnion, hsup]
    simp
  have hScard : S.card = 2 := by
    have hmul : S.card * r = 2 * r := hcard_biUnion.symm.trans hcard_univ
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  have herase : (S.erase e).card = 1 := by
    rw [Finset.card_erase_of_mem he, hScard]
  rcases Finset.card_eq_one.mp herase with ⟨f, hf⟩
  have hf_mem_erase : f ∈ S.erase e := by rw [hf]; simp
  have hf_ne : f ≠ e := (Finset.mem_erase.mp hf_mem_erase).1
  have hf_mem : f ∈ S := (Finset.mem_erase.mp hf_mem_erase).2
  have hS_eq : S = {e, f} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxe : x = e
      · exact Or.inl hxe
      · right
        have : x ∈ S.erase e := Finset.mem_erase.mpr ⟨hxe, hx⟩
        rw [hf] at this
        exact Finset.mem_singleton.mp this
    · rintro (rfl | rfl)
      · exact he
      · exact hf_mem
  have hdisj_ef : Disjoint e f := hdisj he hf_mem hf_ne.symm
  have hunion_ef : e ∪ f = Finset.univ := by
    rw [← hsup, hS_eq]
    simp
  have hf_compl : f = eᶜ := by
    ext x
    simp only [Finset.mem_compl]
    constructor
    · intro hxf hxe
      exact Finset.disjoint_left.mp hdisj_ef hxe hxf
    · intro hxe
      have hxu : x ∈ e ∪ f := by rw [hunion_ef]; exact Finset.mem_univ x
      rcases Finset.mem_union.mp hxu with h | h
      · exact absurd h hxe
      · exact h
  rw [hS_eq, hf_compl]

private lemma card_half_subsets (r : ℕ) (hr : 1 ≤ r) :
    (((Finset.univ : Finset (Fin (2 * r))).powersetCard r).filter
      (fun e => (⟨0, by omega⟩ : Fin (2 * r)) ∈ e)).card = Nat.choose (2 * r) r / 2 := by
  set v0 : Fin (2 * r) := ⟨0, by omega⟩
  set P := (Finset.univ : Finset (Fin (2 * r))).powersetCard r
  have hPcard : P.card = Nat.choose (2 * r) r := by
    simp [P]
  have hsum : (P.filter (fun e => v0 ∈ e)).card + (P.filter (fun e => v0 ∉ e)).card = P.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro e he1 he2
      exact (Finset.mem_filter.mp he2).2 (Finset.mem_filter.mp he1).2
  have hbij : (P.filter (fun e => v0 ∈ e)).card = (P.filter (fun e => v0 ∉ e)).card := by
    refine Finset.card_bij (fun e _ => eᶜ) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, P] at he ⊢
      refine ⟨?_, ?_⟩
      · rw [Finset.card_compl, Fintype.card_fin, he.1]
        omega
      · simp [he.2]
    · intro e₁ _ e₂ _ h
      exact compl_injective h
    · intro f hf
      refine ⟨fᶜ, ?_, compl_compl f⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, P] at hf ⊢
      refine ⟨?_, ?_⟩
      · rw [Finset.card_compl, Fintype.card_fin, hf.1]
        omega
      · simp [hf.2]
  omega

private lemma pm_subset_image {r : ℕ} (hr : 1 ≤ r)
    {H : Finset (Finset (Fin (2 * r)))} [DecidablePred (fun S => IsPM H S)]
    (hH : ∀ e ∈ H, e.card = r) :
    (H.powerset).filter (fun S => IsPM H S) ⊆
      (((Finset.univ : Finset (Fin (2 * r))).powersetCard r).filter
        (fun e => (⟨0, by omega⟩ : Fin (2 * r)) ∈ e)).image
        (fun e => ({e, eᶜ} : Finset (Finset (Fin (2 * r))))) := by
  intro S hS
  have hpm : IsPM H S := (Finset.mem_filter.mp hS).2
  have hv0 : (⟨0, by omega⟩ : Fin (2 * r)) ∈ S.sup id := by
    rw [hpm.2.2]
    exact Finset.mem_univ _
  rcases Finset.mem_sup.mp hv0 with ⟨e, heS, hv0e⟩
  refine Finset.mem_image.mpr ⟨e, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨hH e (hpm.1 heS), hv0e⟩
  · exact (isPM_eq_pair_compl hr hH hpm heS).symm

end OMA_mo_347793_Aux

open Classical OMA_mo_347793_Aux in
theorem OMA.solution : type_of% @OMA.S_mo_347793.main := by
  intro r hr
  set v0 : Fin (2 * r) := ⟨0, by omega⟩
  set P := (Finset.univ : Finset (Fin (2 * r))).powersetCard r
  set A := P.filter (fun e => v0 ∈ e)
  set Φ : Finset (Fin (2 * r)) → Finset (Finset (Fin (2 * r))) := fun e => {e, eᶜ}
  have hAcard : A.card = Nat.choose (2 * r) r / 2 := card_half_subsets r hr
  have hP_unif : ∀ e ∈ P, e.card = r := fun e he => (Finset.mem_powersetCard.mp he).2
  constructor
  · refine ⟨P, ?_, ?_⟩
    · refine ⟨hP_unif, ?_⟩
      intro S T hS hT hne
      rw [Finset.disjoint_left]
      intro e heS heT
      have h1 := isPM_eq_pair_compl hr hP_unif hS heS
      have h2 := isPM_eq_pair_compl hr hP_unif hT heT
      exact hne (h1.trans h2.symm)
    · unfold pmCount
      have heq : (P.powerset).filter (fun S => IsPM P S) = A.image Φ := by
        apply Finset.Subset.antisymm
        · exact pm_subset_image hr hP_unif
        · intro S hS
          rcases Finset.mem_image.mp hS with ⟨e, heA, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
            A, P] at heA
          have hec_card : eᶜ.card = r := by
            rw [Finset.card_compl, Fintype.card_fin, heA.1]
            omega
          have hsub : Φ e ⊆ P := by
            intro x hx
            simp only [Φ, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, heA.1⟩
            · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hec_card⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hsub, ?_, ?_⟩
          · intro x hx y hy hxy
            simp only [Finset.mem_coe, Φ, Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact absurd rfl hxy
            · exact disjoint_compl_right
            · exact disjoint_compl_left
            · exact absurd rfl hxy
          · simp [Φ]
      rw [heq, Finset.card_image_of_injOn]
      · exact hAcard
      · intro e₁ he₁ e₂ he₂ hΦ
        have hv1 : v0 ∈ e₁ := (Finset.mem_filter.mp he₁).2
        have hv2 : v0 ∈ e₂ := (Finset.mem_filter.mp he₂).2
        have hmem : e₁ ∈ Φ e₂ := by
          rw [← hΦ]
          simp [Φ]
        simp only [Φ, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · rfl
        · exfalso
          exact (Finset.mem_compl.mp hv1) hv2
  · rintro m ⟨H, ⟨hH, _⟩, rfl⟩
    unfold pmCount
    calc ((H.powerset).filter (fun S => IsPM H S)).card
        ≤ (A.image Φ).card := Finset.card_le_card (pm_subset_image hr hH)
      _ ≤ A.card := Finset.card_image_le
      _ = Nat.choose (2 * r) r / 2 := hAcard

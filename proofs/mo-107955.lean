import OMAStatements.S_mo_107955

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_mo_107955_proof

open Finset

private def preDeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (π : Equiv.Perm (Fin n)) (v : Fin n) : ℕ :=
  ((G.neighborFinset v).filter (fun u => π u < π v)).card

private lemma preDeg_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (π : Equiv.Perm (Fin n)) (v : Fin n) :
    preDeg G π v < G.degree v + 1 := by
  unfold preDeg
  have hle : ((G.neighborFinset v).filter (fun u => π u < π v)).card ≤ (G.neighborFinset v).card :=
    card_filter_le _ _
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
  omega

private lemma closedNbr_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (insert v (G.neighborFinset v)).card = G.degree v + 1 := by
  rw [card_insert_of_notMem (G.notMem_neighborFinset_self v),
    SimpleGraph.card_neighborFinset_eq_degree]

private lemma image_closedNbr_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (π : Equiv.Perm (Fin n)) (v : Fin n) :
    ((insert v (G.neighborFinset v)).image π).card = G.degree v + 1 := by
  rw [card_image_of_injective _ π.injective, closedNbr_card]

private noncomputable def rankEmb {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (π : Equiv.Perm (Fin n)) (v : Fin n) : Fin (G.degree v + 1) ↪o Fin n :=
  ((insert v (G.neighborFinset v)).image π).orderEmbOfFin (image_closedNbr_card G π v)

private lemma rankEmb_mem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (π : Equiv.Perm (Fin n)) (v : Fin n) (j : Fin (G.degree v + 1)) :
    rankEmb G π v j ∈ (insert v (G.neighborFinset v)).image π :=
  orderEmbOfFin_mem _ (image_closedNbr_card G π v) j

private lemma preDeg_eq_iff_apply_eq_rankEmb {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (π : Equiv.Perm (Fin n)) (v : Fin n) (j : Fin (G.degree v + 1)) :
    preDeg G π v = j.val ↔ π v = rankEmb G π v j := by
  set S := insert v (G.neighborFinset v)
  set T := S.image π
  have hvT : π v ∈ T := mem_image_of_mem π (mem_insert_self v _)
  have hrange : Set.range (rankEmb G π v) = (T : Set (Fin n)) :=
    range_orderEmbOfFin T (image_closedNbr_card G π v)
  obtain ⟨i, hi⟩ : ∃ i : Fin (G.degree v + 1), rankEmb G π v i = π v := by
    have : π v ∈ Set.range (rankEmb G π v) := by rw [hrange]; exact hvT
    exact this
  have hpre : preDeg G π v = i.val := by
    unfold preDeg
    have h1 : ((G.neighborFinset v).filter (fun u => π u < π v)).card =
        (T.filter (fun y => y < π v)).card := by
      refine card_nbij π ?_ ?_ ?_
      · intro u hu
        simp only [mem_coe, mem_filter] at hu ⊢
        exact ⟨mem_image_of_mem π (mem_insert_of_mem hu.1), hu.2⟩
      · intro u₁ _ u₂ _ h
        exact π.injective h
      · intro y hy
        simp only [mem_coe, mem_filter] at hy
        obtain ⟨u, huS, rfl⟩ := mem_image.mp hy.1
        refine ⟨u, ?_, rfl⟩
        simp only [mem_coe, mem_filter]
        refine ⟨?_, hy.2⟩
        rcases mem_insert.mp huS with rfl | huN
        · exact (lt_irrefl _ hy.2).elim
        · exact huN
    have h2 : (T.filter (fun y => y < π v)).card = (Finset.Iio i).card := by
      symm
      refine card_nbij (rankEmb G π v) ?_ ?_ ?_
      · intro m hm
        simp only [mem_coe, mem_Iio] at hm
        simp only [mem_coe, mem_filter]
        exact ⟨rankEmb_mem G π v m, hi ▸ (rankEmb G π v).strictMono hm⟩
      · intro m₁ _ m₂ _ h
        exact (rankEmb G π v).injective h
      · intro y hy
        simp only [mem_coe, mem_filter] at hy
        have hyr : y ∈ Set.range (rankEmb G π v) := by rw [hrange]; exact hy.1
        obtain ⟨m, rfl⟩ := hyr
        refine ⟨m, ?_, rfl⟩
        simp only [mem_coe, mem_Iio]
        have hlt : rankEmb G π v m < rankEmb G π v i := by rw [hi]; exact hy.2
        exact (rankEmb G π v).lt_iff_lt.mp hlt
    rw [h1, h2, Fin.card_Iio]
  rw [hpre, ← hi]
  constructor
  · intro h
    have hij : i = j := Fin.ext h
    rw [hij]
  · intro h
    have hij : i = j := (rankEmb G π v).injective h
    exact congrArg Fin.val hij

private noncomputable def swapTo {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (j : Fin (G.degree v + 1)) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Equiv.swap (π v) (rankEmb G π v j) * π

private lemma image_swapTo {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (j : Fin (G.degree v + 1)) (π : Equiv.Perm (Fin n)) :
    (insert v (G.neighborFinset v)).image (swapTo G v j π) =
      (insert v (G.neighborFinset v)).image π := by
  set S := insert v (G.neighborFinset v)
  set T := S.image π
  set s := Equiv.swap (π v) (rankEmb G π v j)
  have h1 : π v ∈ T := mem_image_of_mem π (mem_insert_self v _)
  have h2 : rankEmb G π v j ∈ T := rankEmb_mem G π v j
  have hsT : ∀ y ∈ T, s y ∈ T := by
    intro y hy
    by_cases hy1 : y = π v
    · rw [hy1]; simp [s, h2]
    · by_cases hy2 : y = rankEmb G π v j
      · rw [hy2]; simp [s, h1]
      · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2]; exact hy
  ext y
  simp only [swapTo, Equiv.Perm.coe_mul, Function.comp_apply, mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hsT (π u) (mem_image_of_mem π hu)
  · intro hy
    have hsy : s y ∈ T := hsT y hy
    obtain ⟨u, hu, hsu⟩ := mem_image.mp hsy
    refine ⟨u, hu, ?_⟩
    rw [hsu]
    exact Equiv.swap_apply_self _ _ _

private lemma rankEmb_swapTo {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (j : Fin (G.degree v + 1)) (π : Equiv.Perm (Fin n)) :
    rankEmb G (swapTo G v j π) v = rankEmb G π v := by
  unfold rankEmb
  congr 1
  exact image_swapTo G v j π

private lemma preDeg_swapTo {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (j : Fin (G.degree v + 1)) (π : Equiv.Perm (Fin n)) :
    preDeg G (swapTo G v j π) v = j.val := by
  rw [preDeg_eq_iff_apply_eq_rankEmb, rankEmb_swapTo]
  simp [swapTo]

private lemma swapTo_swapTo {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (j₁ j₂ : Fin (G.degree v + 1)) (π : Equiv.Perm (Fin n))
    (hπ : preDeg G π v = j₁.val) :
    swapTo G v j₁ (swapTo G v j₂ π) = π := by
  have h1 : π v = rankEmb G π v j₁ := (preDeg_eq_iff_apply_eq_rankEmb G π v j₁).mp hπ
  have h2 : swapTo G v j₂ π v = rankEmb G π v j₂ := by simp [swapTo]
  have h3 : rankEmb G (swapTo G v j₂ π) v = rankEmb G π v := rankEmb_swapTo G v j₂ π
  change Equiv.swap (swapTo G v j₂ π v) (rankEmb G (swapTo G v j₂ π) v j₁) *
    (Equiv.swap (π v) (rankEmb G π v j₂) * π) = π
  rw [h2, h3, h1, ← mul_assoc, Equiv.swap_comm (rankEmb G π v j₂) (rankEmb G π v j₁),
    Equiv.swap_mul_self, one_mul]

private lemma fiber_card_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (j₁ j₂ : Fin (G.degree v + 1)) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => preDeg G π v = j₁.val)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => preDeg G π v = j₂.val)).card := by
  refine card_nbij' (swapTo G v j₂) (swapTo G v j₁) ?_ ?_ ?_ ?_
  · intro π _
    simp [preDeg_swapTo]
  · intro π _
    simp [preDeg_swapTo]
  · intro π hπ
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hπ
    exact swapTo_swapTo G v j₁ j₂ π hπ
  · intro π hπ
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hπ
    exact swapTo_swapTo G v j₂ j₁ π hπ

private lemma fiber_card_mul_eq_factorial {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (j : ℕ) (hj : j ∈ Finset.range (G.degree v + 1)) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => preDeg G π v = j)).card *
      (G.degree v + 1) = n.factorial := by
  have hjlt : j < G.degree v + 1 := mem_range.mp hj
  have hsum : ∑ i ∈ Finset.range (G.degree v + 1),
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => preDeg G π v = i)).card =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    symm
    exact card_eq_sum_card_fiberwise (fun π _ => mem_range.mpr (preDeg_lt G π v))
  have hconst : ∀ i ∈ Finset.range (G.degree v + 1),
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => preDeg G π v = i)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => preDeg G π v = j)).card := by
    intro i hi
    exact fiber_card_eq G v ⟨i, mem_range.mp hi⟩ ⟨j, hjlt⟩
  rw [sum_congr rfl hconst, sum_const, card_range, smul_eq_mul, mul_comm] at hsum
  rw [hsum, card_univ, Fintype.card_perm, Fintype.card_fin]

private lemma sum_val_eq {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ π : Equiv.Perm (Fin n), ∑ v : Fin n, (min k (preDeg G π v) : ℚ) =
      (n.factorial : ℚ) * ∑ v : Fin n, OMA.S_mo_107955.gain k (G.degree v) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro v _
  have hfib : ∑ π : Equiv.Perm (Fin n), (min k (preDeg G π v) : ℚ) =
      ∑ j ∈ Finset.range (G.degree v + 1),
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => preDeg G π v = j),
          (min k (preDeg G π v) : ℚ) := by
    symm
    exact sum_fiberwise_of_maps_to (fun π _ => mem_range.mpr (preDeg_lt G π v)) _
  rw [hfib]
  have hd_ne : ((G.degree v + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hterm : ∀ j ∈ Finset.range (G.degree v + 1),
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => preDeg G π v = j),
        (min k (preDeg G π v) : ℚ) =
      ((n.factorial : ℚ) / ((G.degree v + 1 : ℕ) : ℚ)) * (min k j : ℚ) := by
    intro j hj
    have hinner : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => preDeg G π v = j),
        (min k (preDeg G π v) : ℚ) = (min k j : ℚ) := by
      intro π hπ
      rw [(mem_filter.mp hπ).2]
    rw [sum_congr rfl hinner, sum_const, nsmul_eq_mul]
    congr 1
    have hcard := fiber_card_mul_eq_factorial G v j hj
    have hcardQ : ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => preDeg G π v = j)).card : ℚ) *
        ((G.degree v + 1 : ℕ) : ℚ) = (n.factorial : ℚ) := by
      exact_mod_cast hcard
    exact eq_div_of_mul_eq hd_ne hcardQ
  rw [sum_congr rfl hterm, ← Finset.mul_sum]
  unfold OMA.S_mo_107955.gain
  push_cast
  ring

end OMA.S_mo_107955_proof

theorem OMA.solution : type_of% @OMA.S_mo_107955.main := by
  intro n k G _
  classical
  let f : Equiv.Perm (Fin n) → ℚ := fun π =>
    ∑ v : Fin n, (min k (OMA.S_mo_107955_proof.preDeg G π v) : ℚ)
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨1, Finset.mem_univ 1⟩
  obtain ⟨π₀, _, hmax⟩ := Finset.exists_max_image Finset.univ f hne
  have havg : ∑ v : Fin n, OMA.S_mo_107955.gain k (G.degree v) ≤ f π₀ := by
    have hsum_le : ∑ π : Equiv.Perm (Fin n), f π ≤
        ∑ _π : Equiv.Perm (Fin n), f π₀ :=
      Finset.sum_le_sum (fun π _ => hmax π (Finset.mem_univ π))
    rw [OMA.S_mo_107955_proof.sum_val_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    have hpos : (0 : ℚ) < (n.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    exact le_of_mul_le_mul_left hsum_le hpos
  have hex : ∀ v : Fin n, ∃ s : Finset (Fin n),
      s ⊆ (G.neighborFinset v).filter (fun u => π₀ u < π₀ v) ∧
      s.card = min k (OMA.S_mo_107955_proof.preDeg G π₀ v) := by
    intro v
    exact Finset.exists_subset_card_eq (Nat.min_le_right k _)
  refine ⟨fun v => (π₀ v).val, fun v => Classical.choose (hex v), ?_, ?_⟩
  · intro v
    obtain ⟨hsub, hcard⟩ := Classical.choose_spec (hex v)
    refine ⟨?_, ?_⟩
    · rw [hcard]
      exact Nat.min_le_left _ _
    · intro u hu
      have hmem := Finset.mem_filter.mp (hsub hu)
      exact ⟨(G.mem_neighborFinset v u).mp hmem.1, hmem.2⟩
  · refine le_trans havg (le_of_eq ?_)
    refine Finset.sum_congr rfl ?_
    intro v _
    have hcard := (Classical.choose_spec (hex v)).2
    rw [hcard]
    push_cast
    rfl

import OMAStatements.S_mo_336103

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Pointwise

private def S3_swaps : Finset (Equiv.Perm (Fin 3)) :=
  {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2}

private lemma S3_swaps_card : S3_swaps.card = 3 := by
  decide

private lemma S3_swaps_sign {x : Equiv.Perm (Fin 3)} (hx : x ∈ S3_swaps) :
    Equiv.Perm.sign x = -1 := by
  simp only [S3_swaps, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;>
    exact Equiv.Perm.sign_swap (by decide)

private lemma S3_swaps_union_mul : S3_swaps ∪ S3_swaps * S3_swaps = Finset.univ := by
  decide

private lemma S3_swaps_closure :
    Subgroup.closure (S3_swaps : Set (Equiv.Perm (Fin 3))) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hg : g ∈ S3_swaps ∪ S3_swaps * S3_swaps := by
    rw [S3_swaps_union_mul]
    exact Finset.mem_univ g
  rcases Finset.mem_union.mp hg with h | h
  · exact Subgroup.subset_closure h
  · rcases Finset.mem_mul.mp h with ⟨a, ha, b, hb, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ha) (Subgroup.subset_closure hb)

private lemma S3_swaps_triple_ne_univ : S3_swaps * S3_swaps * S3_swaps ≠ Finset.univ := by
  intro h
  have h1 : (1 : Equiv.Perm (Fin 3)) ∈ S3_swaps * S3_swaps * S3_swaps := by
    rw [h]; exact Finset.mem_univ 1
  rcases Finset.mem_mul.mp h1 with ⟨ab, hab, c, hc, habc⟩
  rcases Finset.mem_mul.mp hab with ⟨a, ha, b, hb, rfl⟩
  have hsign := congrArg Equiv.Perm.sign habc
  simp only [map_mul, map_one, S3_swaps_sign ha, S3_swaps_sign hb, S3_swaps_sign hc] at hsign
  exact absurd hsign (by decide)

private lemma S3_card_gt_three_triple (X : Finset (Equiv.Perm (Fin 3))) (hX : 3 < X.card) :
    X * X * X = Finset.univ := by
  ext g
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  let A : Finset (Equiv.Perm (Fin 3)) := X.image (fun b => a * b)
  let B : Finset (Equiv.Perm (Fin 3)) := X.image (fun c => g * c⁻¹)
  have hA : A.card = X.card :=
    Finset.card_image_of_injective X (mul_right_injective a)
  have hB : B.card = X.card :=
    Finset.card_image_of_injective X (fun x y hxy => inv_injective (mul_left_cancel hxy))
  have hunion : (A ∪ B).card ≤ 6 := by
    calc (A ∪ B).card ≤ (Finset.univ : Finset (Equiv.Perm (Fin 3))).card :=
          Finset.card_le_univ _
      _ = 6 := by decide
  have hinter : 0 < (A ∩ B).card := by
    have h := Finset.card_union_add_card_inter A B
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hinter
  rcases Finset.mem_inter.mp hy with ⟨hyA, hyB⟩
  rcases Finset.mem_image.mp hyA with ⟨b, hb, rfl⟩
  rcases Finset.mem_image.mp hyB with ⟨c, hc, hgc⟩
  have hmul : a * b * c = g := by
    calc a * b * c = g * c⁻¹ * c := by rw [← hgc]
      _ = g := inv_mul_cancel_right g c
  rw [← hmul]
  exact Finset.mul_mem_mul (Finset.mul_mem_mul ha hb) hc

theorem OMA.solution : type_of% @OMA.S_mo_336103.main := by
  refine ⟨?_, ?_⟩
  · intro X hX _
    exact S3_card_gt_three_triple X hX
  · intro t ht
    by_contra hlt
    have ht_lt : t < S3_swaps.card := by
      rw [S3_swaps_card]
      omega
    exact S3_swaps_triple_ne_univ (ht S3_swaps ht_lt S3_swaps_closure)

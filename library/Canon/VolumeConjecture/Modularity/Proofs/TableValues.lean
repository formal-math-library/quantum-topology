/-
Modularity from the sums of the nine knots of the table.
-/
import Canon.VolumeConjecture.Modularity.Proofs.FiveTwoData
import Canon.VolumeConjecture.Modularity.Proofs.KnotCases
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SevenFive
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SevenFour
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SevenSeven
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SevenSix
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SevenThree
import Canon.VolumeConjecture.Modularity.Proofs.NonVanishing
import Canon.VolumeConjecture.Modularity.Proofs.SixCrossingValues

/-!
# Modularity from the sums of the table

At every rational number the values of each knot of the table are a monomial times the sum of one
of nine data, or its conjugate.  So expansions of these sums at every cusp, and no zero at any root
of unity, give the values of all knots of the table.

## Main results

* `VolumeConjecture.ModularityAux.hasModularValues_of_mem_modularTable`
-/

noncomputable section

open scoped Manifold Real

open Complex Metric

namespace VolumeConjecture.ModularityAux

open Expansion Expansion.SignedWord

variable {n : ℕ} {D : DilogData n}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Values that are a monomial times the sum. -/
theorem HasNonvanishingExpansion.hasModularValues (h : HasNonvanishingExpansion D) {p : ℤ}
    (hval : ∀ x : ℚ, jonesValue K x =
      exp (2 * π * I * x) ^ p * sumAt D x.den (exp (-(2 * π * I * x)))) :
    HasModularValues K :=
  let ⟨_, hr, hne⟩ := h
  hasModularValues_of_sumAt hval hr hne

/-- Values that are a monomial times the sum at the conjugate root. -/
theorem HasNonvanishingExpansion.hasModularValues_conj (h : HasNonvanishingExpansion D) {p : ℤ}
    (hval : ∀ x : ℚ, jonesValue K x =
      exp (2 * π * I * x) ^ p * sumAt D x.den (exp (2 * π * I * x))) :
    HasModularValues K :=
  let ⟨_, hr, hne⟩ := h
  hasModularValues_of_conj_sumAt hval hr hne

/-- The values of a knot `5_2`. -/
theorem hasModularValues_fiveTwo (h : HasNonvanishingExpansion fiveTwoData)
    (hK : Knot.IsFiveTwo K) : HasModularValues K := by
  obtain ⟨K₀, P, hiso, rfl | rfl, hP⟩ := Expansion.FiveTwo.exists_representative hK
  · exact h.hasModularValues (p := 1) fun x => by
      rw [jonesValue, value_fiveTwo hiso hP, zpow_one]
  · exact h.hasModularValues_conj (p := -1) fun x => by
      rw [jonesValue, value_fiveTwo_mirror hiso hP, zpow_neg_one, exp_neg]

/-- **The knots of the table**: their values have no zero and expansions at every cusp, if the
nine sums have. -/
theorem hasModularValues_of_mem_modularTable
    (h52 : HasNonvanishingExpansion fiveTwoData) (h61 : HasNonvanishingExpansion sixOneData)
    (h62 : HasNonvanishingExpansion Expansion.SixTwo.sumData)
    (h63 : HasNonvanishingExpansion Expansion.SixThree.sumData)
    (h73 : HasNonvanishingExpansion Expansion.SevenThree.sumData)
    (h74 : HasNonvanishingExpansion Expansion.SevenFour.sumData)
    (h75 : HasNonvanishingExpansion Expansion.SevenFive.sumData)
    (h76 : HasNonvanishingExpansion Expansion.SevenSix.sumData)
    (h77 : HasNonvanishingExpansion Expansion.SevenSeven.sumData)
    {x : Σ m : ℕ, List (Fin (m - 1) × Bool)} (hx : x ∈ modularTable) (hK : IsClosureKnot x K) :
    HasModularValues K := by
  have w61 : ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk Canon.SixOne.word)) L₀ →
        HasModularValues L₀.toSphere := fun L₀ hw =>
    h61.hasModularValues_conj (p := 0) fun x => by rw [jonesValue, value_sixOne hw]; simp
  have w62 : ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk Expansion.SixTwo.word)) L₀ →
        HasModularValues L₀.toSphere := fun L₀ hw =>
    h62.hasModularValues_conj (p := -1) fun x => by
      rw [jonesValue, value_sixTwo hw, exp_neg, zpow_neg_one]
  have w63 : ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk Expansion.SixThree.braidWord)) L₀ →
        HasModularValues L₀.toSphere := fun L₀ hw =>
    h63.hasModularValues (p := 0) fun x => by rw [jonesValue, value_sixThree hw]; simp
  have w73 : ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk Expansion.SevenThree.braidWord)) L₀ →
        HasModularValues L₀.toSphere := fun L₀ hw =>
    h73.hasModularValues (p := 2) fun x => by
      rw [jonesValue, SevenThree.value_at hw, exp_neg, inv_zpow', neg_neg]
  have w74 : ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk Expansion.SevenFour.word)) L₀ →
        HasModularValues L₀.toSphere := fun L₀ hw =>
    h74.hasModularValues (p := 0) fun x => by rw [jonesValue, SevenFour.value_at hw]; simp
  have w75 : ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk Expansion.SevenFive.word)) L₀ →
        HasModularValues L₀.toSphere := fun L₀ hw =>
    h75.hasModularValues_conj fun x => by rw [jonesValue, SevenFive.value_at hw]
  have w76 : ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk Expansion.SevenSix.tableWord)) L₀ →
        HasModularValues L₀.toSphere := fun L₀ hw =>
    h76.hasModularValues (p := -1) fun x => by
      rw [jonesValue, SevenSix.value_at hw, zpow_neg_one, ← exp_neg]
  have w77 : ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk Expansion.SevenSeven.word)) L₀ →
        HasModularValues L₀.toSphere := fun L₀ hw =>
    h77.hasModularValues_conj (p := 0) fun x => by rw [jonesValue, SevenSeven.value_at hw]; simp
  rcases List.mem_append.1 hx with hx | hx
  on_goal 1 => rcases List.mem_append.1 hx with hx | hx
  on_goal 1 => exact hasModularValues_fiveTwo h52 (isFiveTwo_of_isClosureKnot hx hK)
  all_goals simp only [tableBraidsSix, tableBraidsSeven, List.drop_succ_cons, List.drop_zero,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  on_goal 1 => rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 7 => rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasModularValues_of_isClosureKnot w61 (V := tableTargetsSix[0]) (ms := [])
      (tableTargetsSix_isClosureTarget.get (i := 0) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSix_proved.get (i := 0) (by decide) (by decide)) hK
  · exact hasModularValues_of_isClosureKnot w61 (V := tableTargetsSix[1]) (ms := [])
      (tableTargetsSix_isClosureTarget.get (i := 1) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSix_proved.get (i := 1) (by decide) (by decide)) hK
  · exact hasModularValues_of_isClosureKnot w62 (V := tableTargetsSix[2]) (ms := [])
      (tableTargetsSix_isClosureTarget.get (i := 2) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSix_proved.get (i := 2) (by decide) (by decide)) hK
  · exact hasModularValues_of_isClosureKnot w62 (V := tableTargetsSix[3]) (ms := [])
      (tableTargetsSix_isClosureTarget.get (i := 3) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSix_proved.get (i := 3) (by decide) (by decide)) hK
  · exact hasModularValues_of_isClosureKnot w63 (V := tableTargetsSix[4]) (ms := [])
      (tableTargetsSix_isClosureTarget.get (i := 4) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSix_proved.get (i := 4) (by decide) (by decide)) hK
  · exact hasModularValues_of_isClosureKnot w63 (V := tableTargetsSix[5]) (ms := [])
      (tableTargetsSix_isClosureTarget.get (i := 5) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSix_proved.get (i := 5) (by decide) (by decide)) hK
  · exact hasModularValues_of_isClosureKnot w73 (V := tableTargetsSeven[2]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 2) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSeven_proved.get (i := 0) (by decide) (by decide)) hK
  · exact hasModularValues_of_isClosureKnot w73 (V := tableTargetsSeven[3]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 3) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSeven_proved.get (i := 1) (by decide) (by decide)) hK
  · exact hasModularValues_of_isClosureKnot w74 (V := tableTargetsSeven[4]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 4) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSeven_proved.get (i := 2) (by decide) (by decide)) hK
  · exact hasModularValues_of_isClosureKnot w74 (V := tableTargetsSeven[5]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 5) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSeven_proved.get (i := 3) (by decide) (by decide)) hK
  · exact hasModularValues_of_isClosureKnot w75 (V := tableTargetsSeven[6]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 6) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSeven_proved.get (i := 4) (by decide) (by decide)) hK
  · exact hasModularValues_of_isClosureKnot w75 (V := tableTargetsSeven[7]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 7) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSeven_proved.get (i := 5) (by decide) (by decide)) hK
  · exact hasModularValues_of_isClosureKnot w76 (V := tableTargetsSeven[8]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 8) (by decide) (by decide)) (.inl rfl)
      (isClosureTarget_or_mirror
        (tableTargetsSeven_proved.get (i := 6) (by decide) (by decide)) (by decide)) hK
  · exact hasModularValues_of_isClosureKnot w76 (V := tableTargetsSeven[9]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 9) (by decide) (by decide)) (.inl rfl)
      (isClosureTarget_or_mirror
        (tableTargetsSeven_proved.get (i := 7) (by decide) (by decide)) (by decide)) hK
  · exact hasModularValues_of_isClosureKnot w77 (V := tableTargetsSeven[10]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 10) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSeven_proved.get (i := 8) (by decide) (by decide)) hK
  · exact hasModularValues_of_isClosureKnot w77 (V := tableTargetsSeven[11]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 11) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSeven_proved.get (i := 9) (by decide) (by decide)) hK

end VolumeConjecture.ModularityAux

end

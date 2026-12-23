/-
Tests for the elements that a Drinfeld associator assigns to crossings.
-/
import Canon.Associator.Drinfeld.Sanity
import Canon.Lemmas.Links2.AssociatorBraid.Relations
import Canon.Published2.AssociatorBraid.Crossing

/-!
# Tests for `Published2.AssociatorBraid.crossing`

* A permutation of the strands moves the ends of a chord, alone and in its exponential.
* The element of the crossing of the first two strands is `exp(t / 2)` with the transposition.
* The element of the full twist of two strands is `exp t`.
* The elements of the crossings satisfy the relations of the braid group.
* For the crossing of the last two of three strands, the terms with at most two chords.
-/

namespace Published2.AssociatorBraidSanity

open AssociatorBraid ChordDiagram ChordDiagram.HorizontalAlgebra Braid.BraidGroup PowerSeries

section Strands

variable {k : Type*} [CommRing k] {n : ℕ}

/-- A permutation `π` of the strands sends the chord between `i` and `j` to the chord between `π i`
and `π j`. -/
theorem relabel_chord (π : Equiv.Perm (Fin n)) (i j : Fin n) (h : i ≠ j) :
    relabel k π (GradedCompletion.ofHomogeneous (gradedPart k n) 1
        ⟨chord k i j h, chord_mem_gradedPart_one i j h⟩) =
      GradedCompletion.ofHomogeneous (gradedPart k n) 1
        ⟨chord k (π i) (π j) (π.injective.ne h), chord_mem_gradedPart_one _ _ _⟩ := by
  refine GradedCompletion.ext fun d => ?_
  rw [relabel, GradedCompletion.component_map, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous]
  split_ifs
  · exact permute_chord k π i j h
  · exact map_zero _

end Strands

section Crossing

variable {k : Type*} [CommRing k] [Algebra ℚ k] {n : ℕ}
  {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}

/-- A permutation `π` of the strands sends the exponential of the chord between `i` and `j` to that
of the chord between `π i` and `π j`. -/
theorem relabelUnits_exp_chord (π : Equiv.Perm (Fin n)) (i j : Fin n) (h : i ≠ j)
    (u : (GradedCompletion (gradedPart k n))ˣ)
    (hu : u.val = GradedCompletion.exp (GradedCompletion.ofHomogeneous (gradedPart k n) 1
      ⟨chord k i j h, chord_mem_gradedPart_one i j h⟩)) :
    (relabelUnits k n π u).val =
      GradedCompletion.exp (GradedCompletion.ofHomogeneous (gradedPart k n) 1
        ⟨chord k (π i) (π j) (π.injective.ne h), chord_mem_gradedPart_one _ _ _⟩) := by
  change relabel k π u.val = _
  rw [hu, relabel, GradedCompletion.map_exp, ← relabel_chord]
  rfl

/-- The element of the crossing of the first two strands is `exp(t / 2)` for the chord `t` between
them, with their transposition. -/
theorem crossing_zero (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) (n : ℕ) :
    (crossing hΦ (n + 2) ⟨0, by omega⟩).left.val =
        GradedCompletion.exp (algebraMap ℚ k 2⁻¹ •
          GradedCompletion.ofHomogeneous (gradedPart k (n + 2)) 1
            ⟨chord k 0 1 (by simp), chord_mem_gradedPart_one _ _ _⟩) ∧
      (crossing hΦ (n + 2) ⟨0, by omega⟩).right = Equiv.swap 0 1 := by
  rw [crossing_first, chordSum_singleton (by simp)]
  exact ⟨rfl, rfl⟩

/-- The product of the elements of two equal crossings of two strands, a full twist, is `exp t` with
the identity permutation. -/
theorem crossing_mul_self (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) :
    ((crossing hΦ 2 ⟨0, by omega⟩ * crossing hΦ 2 ⟨0, by omega⟩).left.val =
        GradedCompletion.exp (GradedCompletion.ofHomogeneous (gradedPart k 2) 1
          ⟨chord k 0 1 (by decide), chord_mem_gradedPart_one _ _ _⟩)) ∧
      (crossing hΦ 2 ⟨0, by omega⟩ * crossing hΦ 2 ⟨0, by omega⟩).right = 1 := by
  obtain ⟨h1, h2⟩ := crossing_zero hΦ 0
  have h3 : relabel k (crossing hΦ 2 ⟨0, by omega⟩).right (crossing hΦ 2 ⟨0, by omega⟩).left.val =
      (crossing hΦ 2 ⟨0, by omega⟩).left.val := by
    rw [h1, h2, relabel, GradedCompletion.map_exp, map_smul]
    have := relabel_chord (k := k) (Equiv.swap (0 : Fin 2) 1) 0 1 (by decide)
    rw [relabel] at this
    rw [this]
    congr 4
    exact (chord_comm k 0 1 (by decide)).symm
  refine ⟨?_, ?_⟩
  · change (crossing hΦ 2 ⟨0, by omega⟩).left.val *
      relabel k (crossing hΦ 2 ⟨0, by omega⟩).right (crossing hΦ 2 ⟨0, by omega⟩).left.val = _
    have h0 : GradedCompletion.component (gradedPart k 2) 0 (algebraMap ℚ k 2⁻¹ •
        GradedCompletion.ofHomogeneous (gradedPart k 2) 1
          ⟨chord k 0 1 (by decide), chord_mem_gradedPart_one _ _ _⟩) = 0 := by
      rw [map_smul, GradedCompletion.component_ofHomogeneous, if_neg (by decide), smul_zero]
    rw [h3, h1]
    refine (GradedCompletion.exp_add h0 h0 (Commute.refl _)).symm.trans ?_
    rw [← add_smul, ← map_add, show (2⁻¹ : ℚ) + 2⁻¹ = 1 by norm_num, map_one, one_smul]
  · change (crossing hΦ 2 ⟨0, by omega⟩).right * (crossing hΦ 2 ⟨0, by omega⟩).right = 1
    rw [h2, Equiv.swap_mul_self]

/-- The elements of the crossings satisfy the relations of the braid group. -/
theorem crossing_relations (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) (i j : Fin (n - 1)) :
    (i.val + 1 = j.val → crossing hΦ n i * crossing hΦ n j * crossing hΦ n i =
        crossing hΦ n j * crossing hΦ n i * crossing hΦ n j) ∧
      (i.val + 2 ≤ j.val → crossing hΦ n i * crossing hΦ n j = crossing hΦ n j * crossing hΦ n i) :=
  ⟨crossing_braid hΦ i j, crossing_comm hΦ i j⟩

/-- The terms of degree at most two of the value of an associator. -/
private theorem coeff_value (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ)
    (a b : gradedPart k n 1) :
    coeff 0 ((value hΦ a b).val : PowerSeries (HorizontalAlgebra k n)) = 1 ∧
      coeff 1 ((value hΦ a b).val : PowerSeries (HorizontalAlgebra k n)) = 0 ∧
      coeff 2 ((value hΦ a b).val : PowerSeries (HorizontalAlgebra k n)) =
        algebraMap ℚ k 24⁻¹ • ((a : HorizontalAlgebra k n) * b - b * a) := by
  have h := Associator.DrinfeldSanity.coeff_low_eval hΦ
    (Associator.DrinfeldSanity.component_two_of_isDrinfeldAssociator hΦ)
    (a : HorizontalAlgebra k n) b
  rwa [one_pow, ← Algebra.algebraMap_eq_smul_one] at h

/-- The terms with at most two chords of the element of the crossing of the last two of three
strands: `1 + t₁₂ / 2 + t₁₂² / 8 - (t₀₁ t₁₂ - t₁₂ t₀₁) / 12`. -/
theorem component_crossing_three (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) :
    GradedCompletion.component (gradedPart k 3) 0 (crossing hΦ 3 ⟨1, by omega⟩).left.val = 1 ∧
      GradedCompletion.component (gradedPart k 3) 1 (crossing hΦ 3 ⟨1, by omega⟩).left.val =
        algebraMap ℚ k 2⁻¹ • chord k 1 2 (by decide) ∧
      GradedCompletion.component (gradedPart k 3) 2 (crossing hΦ 3 ⟨1, by omega⟩).left.val =
        algebraMap ℚ k 8⁻¹ • (chord k 1 2 (by decide) * chord k 1 2 (by decide)) -
          algebraMap ℚ k 12⁻¹ • (chord k 0 1 (by decide) * chord k 1 2 (by decide) -
            chord k 1 2 (by decide) * chord k 0 1 (by decide)) := by
  obtain ⟨c, hc⟩ : ∃ c : gradedPart k 3 1,
    c = ⟨chord k 0 1 (by decide), chord_mem_gradedPart_one _ _ _⟩ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : gradedPart k 3 1,
    t = ⟨chord k 1 2 (by decide), chord_mem_gradedPart_one _ _ _⟩ := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : gradedPart k 3 1,
    c' = ⟨chord k 0 2 (by decide), chord_mem_gradedPart_one _ _ _⟩ := ⟨_, rfl⟩
  have hs : relabelUnits k 3 (adjSwap 3 ⟨1, by omega⟩) (value hΦ c t) = value hΦ c' t := by
    rw [hc, ht, hc']
    exact relabelUnits_value hΦ _ (permute_chord k _ _ _ _)
      ((permute_chord k _ _ _ _).trans (chord_comm k 2 1 (by decide)))
  have hv : (crossing hΦ 3 ⟨1, by omega⟩).left = value hΦ t c * expHalf t * value hΦ c' t := by
    have h1 : chordSum k {(0 : Fin 3)} {1} = c := by rw [hc, chordSum_singleton (by decide)]
    have h2 : chordSum k {(1 : Fin 3)} {2} = t := by rw [ht, chordSum_singleton (by decide)]
    have h3 : Finset.Iio (1 : Fin 3) = {0} := by decide
    rw [← hs, ← h1, ← h2, ← h3, crossing, associatorUnit_cab hΦ (by simp) (by simp),
      blockBraiding_pair (by simp) (by simp)]
    rfl
  have he : coeff 0 ((expHalf t).val : PowerSeries (HorizontalAlgebra k 3)) = 1 ∧
      coeff 1 ((expHalf t).val : PowerSeries (HorizontalAlgebra k 3)) =
        algebraMap ℚ k 2⁻¹ • (t : HorizontalAlgebra k 3) ∧
      coeff 2 ((expHalf t).val : PowerSeries (HorizontalAlgebra k 3)) =
        algebraMap ℚ k 8⁻¹ • ((t : HorizontalAlgebra k 3) * t) := by
    rw [coe_expHalf]
    refine ⟨?_, ?_, ?_⟩
    · rw [coeff_halfExp]
      norm_num
    · rw [coeff_halfExp]
      norm_num
    · rw [coeff_halfExp, pow_two (t : HorizontalAlgebra k 3)]
      norm_num [Nat.factorial]
  obtain ⟨h0, h1, h2⟩ := Associator.DrinfeldSanity.coeff_low_mul
    (Associator.DrinfeldSanity.coeff_low_mul (coeff_value hΦ t c) he) (coeff_value hΦ c' t)
  have h4 : (t : HorizontalAlgebra k 3) * (c + c') = (c + c') * t := by
    rw [hc, ht, hc']
    have := chord_mul_add (k := k) (1 : Fin 3) 2 0 (by decide) (by decide) (by decide)
    rwa [chord_comm k 1 0, chord_comm k 2 0] at this
  have h4' : (c' : HorizontalAlgebra k 3) * t - t * c' = t * c - c * t := by
    rw [mul_add, add_mul] at h4
    linear_combination (norm := abel) -h4
  rw [hv]
  refine ⟨h0, h1.trans ?_, h2.trans ?_⟩
  · rw [zero_add, add_zero, ht]
  · rw [h4', zero_mul, add_zero, mul_zero, add_zero, hc, ht,
      show algebraMap ℚ k 12⁻¹ = algebraMap ℚ k 24⁻¹ + algebraMap ℚ k 24⁻¹ by
        rw [← map_add]; norm_num]
    module

end Crossing

end Published2.AssociatorBraidSanity

import Canon.Published3.Hyperbolic.OrientationCharacter

/-!
# Tests for the orientation character of hyperbolic 3-space

The sign of the differential at every point, Möbius transformations and the reflection in a vertical
plane, the kernel, and uniqueness.
-/

namespace Published3.Hyperbolic.OrientationCharacterSanity

open _root_.Hyperbolic UpperHalfSpace Matrix
open scoped MatrixGroups

/-- At every point the value is the sign of the determinant of the differential. -/
theorem orientationCharacter_eq_sign (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) :
    ((orientationCharacter g : ℤˣ) : ℤ) =
      SignType.sign (fderiv ℝ (coordinateMap g) (coords p)).det := by
  change (((if 0 < (fderiv ℝ (coordinateMap g) (0, 1)).det then 1 else -1 : ℤˣ)) : ℤ) = _
  rw [if_congr (det_fderiv_pos_iff g p).symm rfl rfl]
  rcases (det_fderiv_coordinateMap_ne_zero g p).lt_or_gt with h | h
  · rw [if_neg h.not_gt, sign_neg h]
    rfl
  · rw [if_pos h, sign_pos h]
    rfl

/-- Möbius transformations preserve the orientation. -/
theorem orientationCharacter_moebius (A : SL(2, ℂ)) : orientationCharacter (moebius A) = 1 :=
  if_pos (det_fderiv_moebius_pos A (UpperHalfSpace.mk 0 1 one_pos))

/-- The reflection `(z, t) ↦ (conj z, t)` reverses the orientation. -/
theorem orientationCharacter_reflection : orientationCharacter reflection = -1 :=
  if_neg fun h => reflection_notMem_orientationPreserving <|
    (mem_range_moebius_iff_det_fderiv_pos reflection (UpperHalfSpace.mk 0 1 one_pos)).2 h

/-- The kernel, the group of the isometries that preserve the orientation, consists of the Möbius
transformations. -/
theorem ker_orientationCharacter : orientationCharacter.ker = orientationPreserving := by
  ext g
  refine ⟨fun h => ?_, fun ⟨A, hA⟩ => hA ▸ orientationCharacter_moebius A⟩
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g
  · exact ⟨A, rfl⟩
  · rw [MonoidHom.mem_ker, map_mul, orientationCharacter_moebius,
      orientationCharacter_reflection] at h
    exact absurd h (by decide)

/-- Every Möbius transformation is the square of one. -/
theorem exists_sq_eq_moebius (A : SL(2, ℂ)) : ∃ B : SL(2, ℂ), moebius B ^ 2 = moebius A := by
  have key : ∀ A : SL(2, ℂ), A 0 0 + A 1 1 + 2 ≠ 0 → ∃ B : SL(2, ℂ), B * B = A := by
    intro A h
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (A 0 0 + A 1 1 + 2) two_pos
    have hs0 : s ≠ 0 := fun h0 => h (by rw [← hs, h0, zero_pow two_ne_zero])
    have hA := A.det_coe
    rw [Matrix.det_fin_two] at hA
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(A 0 0 + 1) / s, A 0 1 / s; A 1 0 / s, (A 1 1 + 1) / s]
    refine ⟨⟨M, ?_⟩, ?_⟩
    · rw [Matrix.det_fin_two_of]
      field_simp
      linear_combination hA - hs
    · ext i j
      change (M * M) i j = A i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [M] <;> field_simp
      · linear_combination -hA - A 0 0 * hs
      · linear_combination -A 0 1 * hs
      · linear_combination -A 1 0 * hs
      · linear_combination -hA - A 1 1 * hs
  by_cases h : A 0 0 + A 1 1 + 2 = 0
  · obtain ⟨B, hB⟩ := key (-A) (by
      rw [SpecialLinearGroup.coe_neg, Matrix.neg_apply, Matrix.neg_apply]
      intro h'
      have : (4 : ℂ) = 0 := by linear_combination h + h'
      norm_num at this)
    exact ⟨B, by rw [pow_two, ← map_mul, hB, moebius_neg]⟩
  · obtain ⟨B, hB⟩ := key A h
    exact ⟨B, by rw [pow_two, ← map_mul, hB]⟩

/-- It is the only homomorphism from the isometry group to `{1, -1}` that is not constant. -/
theorem eq_orientationCharacter (χ : (UpperHalfSpace ≃ᵢ UpperHalfSpace) →* ℤˣ) (h : χ ≠ 1) :
    χ = orientationCharacter := by
  have hm : ∀ A : SL(2, ℂ), χ (moebius A) = 1 := fun A => by
    obtain ⟨B, hB⟩ := exists_sq_eq_moebius A
    rw [← hB, map_pow, Int.units_sq]
  have hr : χ reflection = -1 := by
    refine (Int.units_eq_one_or _).resolve_left fun h1 => h (MonoidHom.ext fun g => ?_)
    obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g
    · exact hm A
    · rw [map_mul, hm, h1]
      rfl
  refine MonoidHom.ext fun g => ?_
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g
  · rw [hm, orientationCharacter_moebius]
  · rw [map_mul, map_mul, hm, hr, orientationCharacter_moebius, orientationCharacter_reflection]

end Published3.Hyperbolic.OrientationCharacterSanity

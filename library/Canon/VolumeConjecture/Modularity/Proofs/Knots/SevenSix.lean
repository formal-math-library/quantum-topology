/-
The sum of the knot 7₆ at the rational numbers and at a cusp.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.PathSum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Sum
import Canon.VolumeConjecture.Modularity.Proofs.Splitting.Phase

/-!
# The sum of `7₆` at every rational number

The value at the rational number `x` is `exp (-2πix)` times the sum at `exp (-2πix)`.
The data of the sum split at every cusp.

## Main results

* `VolumeConjecture.ModularityAux.SevenSix.isSplittable`, `value_at`.
-/

noncomputable section

open scoped Manifold Real

open Complex Finset LaurentPolynomial VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux.SevenSix

open Expansion.SevenSix (sumData tableWord)

/-- The exponents of a summand. -/
theorem exponents_eq (k : Fin 3 → ℤ) :
    powerExponent sumData k =
        k 0 * (k 0 + 1) / 2 - k 0 * k 1 - k 2 * (k 2 + 1) / 2 ∧
      signExponent sumData k = k 2 - k 0 := by
  obtain ⟨s, hs⟩ := Int.even_mul_succ_self (k 0)
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self (k 2)
  rw [show k 0 * (k 0 + 1) / 2 = s by omega, show k 2 * (k 2 + 1) / 2 = t by omega]
  constructor
  · rw [powerExponent]
    have hs' : (k 0 : ℚ) * ((k 0 : ℚ) + 1) = s + s := mod_cast hs
    have ht' : (k 2 : ℚ) * ((k 2 : ℚ) + 1) = t + t := mod_cast ht
    have h : ∑ i, ∑ j, sumData.quad i j * k i * k j + ∑ i, sumData.lin i * k i =
        ((s - k 0 * k 1 - t : ℤ) : ℚ) := by
      simp [sumData, Fin.sum_univ_three]
      linear_combination (1 / 2 : ℚ) * hs' - (1 / 2 : ℚ) * ht'
    rw [h, Int.floor_intCast]
  · rw [signExponent]
    have h : 2 * ∑ i, sumData.linN i * k i = ((k 2 - k 0 : ℤ) : ℚ) := by
      simp [sumData, Fin.sum_univ_three]
      ring
    rw [h, Int.floor_intCast]

/-- The data of the sum split at every cusp. -/
theorem isSplittable : IsSplittable sumData where
  rootPhase k := by
    obtain ⟨hp, hs⟩ := exponents_eq k
    obtain ⟨s, hs'⟩ := Int.even_mul_succ_self (k 0)
    obtain ⟨t, ht'⟩ := Int.even_mul_succ_self (k 2)
    rw [show k 0 * (k 0 + 1) / 2 = s by omega, show k 2 * (k 2 + 1) / 2 = t by omega] at hp
    have hs'' : (k 0 : ℚ) * ((k 0 : ℚ) + 1) = s + s := mod_cast hs'
    have ht'' : (k 2 : ℚ) * ((k 2 : ℚ) + 1) = t + t := mod_cast ht'
    constructor
    · rw [hp]
      simp [sumData, Fin.sum_univ_three]
      linear_combination (1 / 2 : ℚ) * ht'' - (1 / 2 : ℚ) * hs''
    · rw [hs]
      simp [sumData, Fin.sum_univ_three]
      ring
  offset_eq j := by fin_cases j <;> simp [sumData]
  lin_eq i := by fin_cases i <;> norm_num [sumData]

/-- **The values of a closure of the word of `7₆` at the rational numbers.** -/
theorem value_at {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk tableWord)) L₀) (x : ℚ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (2 * π * I * x / 4)) (exp_ne_zero _))
        (ColoredJones.ofLink L₀.toSphere x.den) =
      exp (-(2 * π * I * x)) * sumAt sumData x.den (exp (-(2 * π * I * x))) := by
  refine eval₂_ofLink_exp_eq (Knot.Link.IsotopicB.refl _)
    (G := fun N z => z * sumAt sumData N z)
    (fun N hN => mul_mem self_mem_rootAlgebra
      (sumAt_mem_rootAlgebra _ hN self_mem_rootAlgebra)) (fun N hN => ?_) x
  have : NeZero N := ⟨by omega⟩
  change kashaevValue L₀.toSphere N = _
  rw [Expansion.SevenSix.kashaevValue_eq_sum hw,
    sumAt_root _ isSplittable.rootPhase (NeZero.ne N)]

end VolumeConjecture.ModularityAux.SevenSix

end

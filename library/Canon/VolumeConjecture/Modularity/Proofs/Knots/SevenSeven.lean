/-
The sum of the knot 7₇ at the rational numbers and at a cusp.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.PathSum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Sum
import Canon.VolumeConjecture.Modularity.Proofs.Splitting.Phase

/-!
# The sum of `7₇` at every rational number

The value at the rational number `x` is the sum at `exp (2πix)`.
The data of the sum split at every cusp.

## Main results

* `VolumeConjecture.ModularityAux.SevenSeven.isSplittable`, `value_at`.
-/

noncomputable section

open scoped Manifold Real ComplexConjugate

open Complex Finset LaurentPolynomial VolumeConjecture.Expansion

open Canon.QuantumDilog (root)

namespace VolumeConjecture.ModularityAux.SevenSeven

open Expansion.SevenSeven (sumData word)

/-- The exponents of a summand. -/
theorem exponents_eq (k : Fin 4 → ℤ) :
    powerExponent sumData k =
        k 3 * (k 3 + 1) / 2 - k 1 * k 2 - k 0 * (k 0 + 1) / 2 ∧
      signExponent sumData k = k 0 - k 3 := by
  obtain ⟨s, hs⟩ := Int.even_mul_succ_self (k 3)
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self (k 0)
  rw [show k 3 * (k 3 + 1) / 2 = s by omega, show k 0 * (k 0 + 1) / 2 = t by omega]
  constructor
  · rw [powerExponent]
    have hs' : (k 3 : ℚ) * ((k 3 : ℚ) + 1) = s + s := mod_cast hs
    have ht' : (k 0 : ℚ) * ((k 0 : ℚ) + 1) = t + t := mod_cast ht
    have h : ∑ i, ∑ j, sumData.quad i j * k i * k j + ∑ i, sumData.lin i * k i =
        ((s - k 1 * k 2 - t : ℤ) : ℚ) := by
      simp [sumData, Fin.sum_univ_four]
      linear_combination (1 / 2 : ℚ) * hs' - (1 / 2 : ℚ) * ht'
    rw [h, Int.floor_intCast]
  · rw [signExponent]
    have h : 2 * ∑ i, sumData.linN i * k i = ((k 0 - k 3 : ℤ) : ℚ) := by
      simp [sumData, Fin.sum_univ_four]
      ring
    rw [h, Int.floor_intCast]

/-- The data of the sum split at every cusp. -/
theorem isSplittable : IsSplittable sumData where
  rootPhase k := by
    obtain ⟨hp, hs⟩ := exponents_eq k
    obtain ⟨s, hs'⟩ := Int.even_mul_succ_self (k 3)
    obtain ⟨t, ht'⟩ := Int.even_mul_succ_self (k 0)
    rw [show k 3 * (k 3 + 1) / 2 = s by omega, show k 0 * (k 0 + 1) / 2 = t by omega] at hp
    have hs'' : (k 3 : ℚ) * ((k 3 : ℚ) + 1) = s + s := mod_cast hs'
    have ht'' : (k 0 : ℚ) * ((k 0 : ℚ) + 1) = t + t := mod_cast ht'
    constructor
    · rw [hp]
      simp [sumData, Fin.sum_univ_four]
      linear_combination (1 / 2 : ℚ) * ht'' - (1 / 2 : ℚ) * hs''
    · rw [hs]
      simp [sumData, Fin.sum_univ_four]
      ring
  offset_eq j := by fin_cases j <;> simp [sumData]
  lin_eq i := by fin_cases i <;> norm_num [sumData]

/-- **The values of a closure of the word of `7₇` at the rational numbers.** -/
theorem value_at {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk word)) L₀) (x : ℚ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (2 * π * I * x / 4)) (exp_ne_zero _))
        (ColoredJones.ofLink L₀.toSphere x.den) =
      sumAt sumData x.den (exp (2 * π * I * x)) := by
  refine (eval₂_ofLink_exp_eq (Knot.Link.IsotopicB.refl _)
    (G := fun N z => sumAt sumData N z⁻¹)
    (fun N hN => sumAt_inv_mem_rootAlgebra _ hN) (fun N hN => ?_) x).trans ?_
  · have : NeZero N := ⟨by omega⟩
    change kashaevValue L₀.toSphere N = _
    rw [Expansion.SevenSeven.kashaevValue_eq_sum hw,
      ← sumAt_root _ isSplittable.rootPhase (NeZero.ne N), conj_sumAt, conj_root]
  · simp [exp_neg]

end VolumeConjecture.ModularityAux.SevenSeven

end

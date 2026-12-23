/-
The sum of the knot 7₅ at the rational numbers and at a cusp.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.PathSum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Sum
import Canon.VolumeConjecture.Modularity.Proofs.Splitting.Phase

/-!
# The sum of `7₅` at every rational number

The value at the rational number `x` is `exp (4πix)` times the sum at `exp (2πix)`.
The data of the sum split at every cusp.

## Main results

* `VolumeConjecture.ModularityAux.SevenFive.isSplittable`, `value_at`.
-/

noncomputable section

open scoped Manifold Real ComplexConjugate

open Complex Finset LaurentPolynomial VolumeConjecture.Expansion

open Canon.QuantumDilog (root)

namespace VolumeConjecture.ModularityAux.SevenFive

open Expansion.SevenFive (sumData word)

/-- The exponents of a summand. -/
theorem exponents_eq (k : Fin 3 → ℤ) :
    powerExponent sumData k = k 0 ^ 2 - k 0 * k 1 - k 1 * k 2 - k 2 ∧
      signExponent sumData k = 2 * k 2 := by
  constructor
  · rw [powerExponent]
    have h : ∑ i, ∑ j, sumData.quad i j * k i * k j + ∑ i, sumData.lin i * k i =
        ((k 0 ^ 2 - k 0 * k 1 - k 1 * k 2 - k 2 : ℤ) : ℚ) := by
      simp [sumData, Fin.sum_univ_three]
      ring
    rw [h, Int.floor_intCast]
  · rw [signExponent]
    have h : 2 * ∑ i, sumData.linN i * k i = ((2 * k 2 : ℤ) : ℚ) := by
      simp [sumData, Fin.sum_univ_three]
    rw [h, Int.floor_intCast]

/-- The data of the sum split at every cusp. -/
theorem isSplittable : IsSplittable sumData where
  rootPhase k := by
    obtain ⟨hp, hs⟩ := exponents_eq k
    constructor
    · rw [hp]
      simp [sumData, Fin.sum_univ_three]
      ring
    · rw [hs]
      simp [sumData, Fin.sum_univ_three]
  offset_eq j := by fin_cases j <;> simp [sumData]
  lin_eq i := by fin_cases i <;> simp [sumData]

/-- **The values of a closure of the word of `7₅` at the rational numbers.** -/
theorem value_at {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk word)) L₀) (x : ℚ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (2 * π * I * x / 4)) (exp_ne_zero _))
        (ColoredJones.ofLink L₀.toSphere x.den) =
      exp (2 * π * I * x) ^ (2 : ℤ) * sumAt sumData x.den (exp (2 * π * I * x)) := by
  refine (eval₂_ofLink_exp_eq (Knot.Link.IsotopicB.refl _)
    (G := fun N z => z ^ (-2 : ℤ) * sumAt sumData N z⁻¹)
    (fun N hN => mul_mem (zpow_mem_rootAlgebra hN self_mem_rootAlgebra _)
      (sumAt_inv_mem_rootAlgebra _ hN))
    (fun N hN => ?_) x).trans ?_
  · have : NeZero N := ⟨by omega⟩
    change kashaevValue L₀.toSphere N = _
    rw [Expansion.SevenFive.kashaevValue_eq_sum hw,
      ← sumAt_root _ isSplittable.rootPhase (NeZero.ne N), conj_sumAt, conj_root]
  · simp [exp_neg]

end VolumeConjecture.ModularityAux.SevenFive

end

/-
The sum of the knot 7₃ at the rational numbers and at a cusp.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.PathSum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Bounds
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Sum
import Canon.VolumeConjecture.Modularity.Proofs.OutOfRangeBounds
import Canon.VolumeConjecture.Modularity.Proofs.Splitting.Phase

/-!
# The sum of `7₃` at every rational number

The value at the rational number `x` is `exp (4πix)` times the sum at `exp (-2πix)`.  The data of
the sum split at every cusp, and the level of the certificate is above the real values out of
range.

## Main results

* `VolumeConjecture.ModularityAux.SevenThree.isSplittable`, `value_at`.
* `VolumeConjecture.ModularityAux.SevenThree.saddleBounds`, `outOfRangeBelow`.
-/

noncomputable section

open scoped Manifold Real ComplexConjugate

open Complex Finset LaurentPolynomial VolumeConjecture.Expansion

open Canon.QuantumDilog (root)

namespace VolumeConjecture.ModularityAux.SevenThree

open Expansion.SevenThree (sumData braidWord saddleData saddleData_check certificate)

/-- The data of the sum split at every cusp. -/
theorem isSplittable : IsSplittable sumData where
  rootPhase k := by
    obtain ⟨s, hs⟩ := Int.even_mul_succ_self (k 0 - 1)
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self (k 2 - 1)
    have hs' : ((k 0 : ℚ) - 1) * (k 0 - 1 + 1) = s + s := mod_cast hs
    have ht' : ((k 2 : ℚ) - 1) * (k 2 - 1 + 1) = t + t := mod_cast ht
    constructor
    · rw [powerExponent]
      have h : ∑ i, ∑ j, sumData.quad i j * k i * k j + ∑ i, sumData.lin i * k i =
          ((s - t - k 0 * k 1 - k 1 * k 1 + 2 * k 1 * k 2 + k 1 * k 3 - k 2 * k 3 - k 1 + k 2 +
            k 3 : ℤ) : ℚ) := by
        simp [sumData, Fin.sum_univ_four]
        linear_combination (1 / 2 : ℚ) * hs' - (1 / 2 : ℚ) * ht'
      rw [h, Int.floor_intCast]
    · rw [signExponent]
      have h : 2 * ∑ i, sumData.linN i * k i =
          ((k 0 + 2 * k 1 - 3 * k 2 - 2 * k 3 : ℤ) : ℚ) := by
        simp [sumData, Fin.sum_univ_four]
        ring
      rw [h, Int.floor_intCast]
  offset_eq j := by fin_cases j <;> simp [sumData]
  lin_eq i := by fin_cases i <;> norm_num [sumData]

/-- **The values of a closure of the word of `7₃` at the rational numbers.** -/
theorem value_at {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk braidWord)) L₀) (x : ℚ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (2 * π * I * x / 4)) (exp_ne_zero _))
        (ColoredJones.ofLink L₀.toSphere x.den) =
      exp (-(2 * π * I * x)) ^ (-2 : ℤ) * sumAt sumData x.den (exp (-(2 * π * I * x))) := by
  refine eval₂_ofLink_exp_eq (Knot.Link.IsotopicB.refl _)
    (G := fun N z => z ^ (-2 : ℤ) * sumAt sumData N z)
    (fun N hN => mul_mem (zpow_mem_rootAlgebra hN self_mem_rootAlgebra _)
      (sumAt_mem_rootAlgebra _ hN self_mem_rootAlgebra))
    (fun N hN => ?_) x
  have : NeZero N := ⟨by omega⟩
  change kashaevValue L₀.toSphere N = _
  rw [sumAt_root _ isSplittable.rootPhase (NeZero.ne N)]
  exact (eval₂_ofLink_eq_stateSum (n := 2) hw (Knot.Link.IsotopicB.refl _) (NeZero.ne N)).trans
    Expansion.SevenThree.stateSum_eq

/-- The bounds at the saddle. -/
theorem saddleBounds {u : ℂ} (hu : Expansion.SevenThree.rootData.IsRoot u) :
    sumData.SaddleBounds (fun k => (saddleData.point u k).re)
      (fun k => (saddleData.point u k).im) (certificate.regionSet sumData)
      (certificate.coreSet sumData) ((certificate.height : ℝ) / 2 ^ 20)
      ((certificate.formLower : ℝ) / (GridTable.unit : ℕ))
      ((certificate.level : ℝ) / (GridTable.unit : ℕ)) :=
  BoxCertificate.saddleBounds_of_outside Expansion.SevenThree.certificate_checkShape
    Expansion.SevenThree.certificate_checkValue Expansion.SevenThree.certificate_checkConcave
    Expansion.SevenThree.certificate_checkLines Expansion.SevenThree.certificate_checkPlane
    (fun _ hbox _ hK => Expansion.SevenThree.realValue_lt hbox hK)
    (BoxCertificate.re_mem_of_holdsSaddle saddleData_check
      Expansion.SevenThree.certificate_holdsSaddle hu)
    (BoxCertificate.im_mem_of_holdsSaddle Expansion.SevenThree.certificate_holdsSaddle hu)
    (SaddleData.gradient_eq_zero (C := saddleData) hu saddleData_check)

/-- The signs of the symbols and the number of indices add up to three. -/
theorem signSum_add : sumData.signSum + 4 = 3 := by
  show ∑ j : Fin 6, _ + _ = _
  simp [sumData, Fin.sum_univ_six]

/-- The real values out of range are below the level of the certificate. -/
theorem outOfRangeBelow :
    OutOfRangeBelow sumData ((certificate.level : ℝ) / (GridTable.unit : ℕ)) :=
  outOfRangeBelow_sevenThree (by norm_num [certificate, GridTable.unit])

end VolumeConjecture.ModularityAux.SevenThree

end

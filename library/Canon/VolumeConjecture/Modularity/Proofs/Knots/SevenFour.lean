/-
The sum of the knot 7₄ at the rational numbers and at a cusp.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Bounds
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Value
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.SevenFour
import Canon.VolumeConjecture.Modularity.Proofs.OutOfRangeBounds
import Canon.VolumeConjecture.Modularity.Proofs.Splitting.Phase

/-!
# The sum of `7₄` at every rational number

The value at the rational number `x` is the sum at `exp (-2πix)`.  The data of the sum split at
every cusp, and the level of the certificate is above the real values out of range.

## Main results

* `VolumeConjecture.ModularityAux.SevenFour.isSplittable`, `value_at`.
* `VolumeConjecture.ModularityAux.SevenFour.saddleBounds`, `outOfRangeBelow`.
-/

noncomputable section

open scoped Manifold Real ComplexConjugate

open Complex Finset LaurentPolynomial VolumeConjecture.Expansion

open Canon.QuantumDilog (root)

namespace VolumeConjecture.ModularityAux.SevenFour

open Expansion.SevenFour (sumData word rootData saddleData saddleData_check certificate
  certificate_check)

/-- The data of the sum split at every cusp. -/
theorem isSplittable : IsSplittable sumData where
  rootPhase k := by
    obtain ⟨hp, hs⟩ := exponents k
    constructor
    · rw [hp]
      simp [sumData, Fin.sum_univ_three]
      ring
    · rw [hs]
      simp [sumData, Fin.sum_univ_three]
      ring
  offset_eq j := by fin_cases j <;> simp [sumData]
  lin_eq i := by fin_cases i <;> norm_num [sumData]

/-- **The values of a closure of the word of `7₄` at the rational numbers.** -/
theorem value_at {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk word)) L₀) (x : ℚ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (2 * π * I * x / 4)) (exp_ne_zero _))
        (ColoredJones.ofLink L₀.toSphere x.den) =
      sumAt sumData x.den (exp (-(2 * π * I * x))) := by
  refine eval₂_ofLink_exp_eq (Knot.Link.IsotopicB.refl _)
    (G := fun N z => sumAt sumData N z)
    (fun N hN => sumAt_mem_rootAlgebra _ hN self_mem_rootAlgebra) (fun N hN => ?_) x
  change kashaevValue L₀.toSphere N = _
  rw [Expansion.SevenFour.kashaevValue_of_isClosure hw hN,
    sumAt_root _ isSplittable.rootPhase (by omega)]

/-- The boxes hold the saddle. -/
theorem certificate_holdsSaddle : certificate.holdsSaddle saddleData = true := by decide +kernel

/-- The bounds at the saddle. -/
theorem saddleBounds {u : ℂ} (hu : rootData.IsRoot u) :
    sumData.SaddleBounds (fun k => (saddleData.point u k).re)
      (fun k => (saddleData.point u k).im) (certificate.regionSet sumData)
      (certificate.coreSet sumData) ((certificate.height : ℝ) / 2 ^ 20)
      ((certificate.formLower : ℝ) / (GridTable.unit : ℕ))
      ((certificate.level : ℝ) / (GridTable.unit : ℕ)) :=
  BoxCertificate.saddleBounds certificate_check
    (BoxCertificate.re_mem_of_holdsSaddle saddleData_check certificate_holdsSaddle hu)
    (BoxCertificate.im_mem_of_holdsSaddle certificate_holdsSaddle hu)
    (SaddleData.gradient_eq_zero hu saddleData_check)

/-- The signs of the symbols and the number of indices add up to three. -/
theorem signSum_add : sumData.signSum + 3 = 3 := by
  show ∑ j : Fin 5, _ + _ = _
  simp [sumData, Fin.sum_univ_five]

/-- The real values out of range are below the level of the certificate. -/
theorem outOfRangeBelow :
    OutOfRangeBelow sumData ((certificate.level : ℝ) / (GridTable.unit : ℕ)) :=
  outOfRangeBelow_sevenFour (by norm_num [certificate, GridTable.unit])

end VolumeConjecture.ModularityAux.SevenFour

end

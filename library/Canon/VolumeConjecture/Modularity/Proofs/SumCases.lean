/-
The expansions at every cusp of the nine sums.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Expansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Expansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Bounds
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.FiveTwo
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.SevenFive
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.SevenFour
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.SevenSeven
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.SevenSix
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.SevenThree
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.SixOne
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.SixThree
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.SixTwo
import Canon.VolumeConjecture.Modularity.Proofs.NonVanishing
import Canon.VolumeConjecture.Modularity.Proofs.OutOfRangeBounds
import Canon.VolumeConjecture.Modularity.Proofs.Twist.SaddleInstances

/-!
# The expansions of the sums of the table

For each of the nine data the sums do not vanish up to a level by checks modulo primes, so the
expansion at every cusp and the absence of zeros follow from the estimates at `exp (2πi/N)` above
that level and from the twists at the saddle.

## Main results

* `VolumeConjecture.ModularityAux.FiveTwo.hasNonvanishingExpansion` and the like for the others.
-/

noncomputable section

open Complex Polynomial VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} {D : DilogData n} {S : SaddleData n} {u : ℂ}

/-- The bounds at the saddle from a checked certificate that holds it. -/
theorem saddleBounds_of_certificate {C : BoxCertificate n} (h : C.check D = true)
    (hS : S.check D = true) (hbox : C.holdsSaddle S = true) (hu : S.root.IsRoot u) :
    D.SaddleBounds (fun k => (S.point u k).re) (fun k => (S.point u k).im) (C.regionSet D)
      (C.coreSet D) ((C.height : ℝ) / 2 ^ 20) ((C.formLower : ℝ) / (GridTable.unit : ℕ))
      ((C.level : ℝ) / (GridTable.unit : ℕ)) :=
  BoxCertificate.saddleBounds h (BoxCertificate.re_mem_of_holdsSaddle hS hbox hu)
    (BoxCertificate.im_mem_of_holdsSaddle hbox hu) (SaddleData.gradient_eq_zero hu hS)

/-- The expansion at every cusp for data whose algebraic saddle is the point of a root. -/
theorem hasNonvanishingExpansion_of_point (hD : IsSplittable D) {K R₀ : Set (Fin n → ℝ)}
    {Y cf r : ℝ}
    (B : D.SaddleBounds (fun k => (S.point u k).re) (fun k => (S.point u k).im) K R₀ Y cf r)
    (hσ : D.signSum + n = 3) (hout : OutOfRangeBelow D r) {f : ℤ[X]} {P Q : Fin n → ℤ[X]}
    (hz : IsAlgebraicSaddle D f P Q (S.point u)) {N₀ c₀ : ℕ}
    (hsum : ∀ {N : ℕ}, 0 < N → N ≤ N₀ → ∀ {z : ℂ}, IsPrimitiveRoot z N → sumAt D N z ≠ 0)
    (hsum' : ∀ N : ℕ, N₀ < N → sumAt D N (Canon.QuantumDilog.root N) ≠ 0)
    (htwist : ∀ (a : ℤ) (c : ℕ), 0 < c → c ≤ c₀ → IsCoprime a c →
      cuspTwist D c (exp (-(2 * π * I * a / c))) (fun i => exp (2 * π * I * S.point u i / c)) ≠ 0)
    (htwist' : ∀ c : ℕ, c₀ < c →
      cuspTwist D c (exp (2 * π * I / c)) (fun i => exp (2 * π * I * S.point u i / c)) ≠ 0) :
    HasNonvanishingExpansion D :=
  hasNonvanishingExpansion_of_saddle hD B hσ hout (by rwa [complexPoint_point]) hsum hsum'
    (by rwa [complexPoint_point]) (by rwa [complexPoint_point])

/-- The sum of `5₂`. -/
theorem FiveTwo.hasNonvanishingExpansion {u : ℂ} (hu : FiveTwo.saddleData.root.IsRoot u) {c₀ : ℕ}
    (hsum : ∀ N : ℕ, 256 < N → sumAt fiveTwoData N (Canon.QuantumDilog.root N) ≠ 0)
    (hlow : ∀ (a : ℤ) (c : ℕ), 0 < c → c ≤ c₀ → IsCoprime a c →
      cuspTwist fiveTwoData c (exp (-(2 * π * I * a / c)))
        (fun i => exp (2 * π * I * FiveTwo.saddleData.point u i / c)) ≠ 0)
    (hhigh : ∀ c : ℕ, c₀ < c → cuspTwist fiveTwoData c (exp (2 * π * I / c))
        (fun i => exp (2 * π * I * FiveTwo.saddleData.point u i / c)) ≠ 0) :
    HasNonvanishingExpansion fiveTwoData :=
  hasNonvanishingExpansion_of_point FiveTwo.isSplittable (FiveTwo.saddleBounds hu)
    FiveTwo.signSum_add FiveTwo.outOfRangeBelow (FiveTwo.isAlgebraicSaddle hu)
      FiveTwo.sumAt_ne_zero hsum hlow hhigh

/-- The sum of `6₁`. -/
theorem SixOne.hasNonvanishingExpansion {u : ℂ} (hu : SixOne.saddleData.root.IsRoot u) {c₀ : ℕ}
    (hsum : ∀ N : ℕ, 256 < N → sumAt sixOneData N (Canon.QuantumDilog.root N) ≠ 0)
    (hlow : ∀ (a : ℤ) (c : ℕ), 0 < c → c ≤ c₀ → IsCoprime a c →
      cuspTwist sixOneData c (exp (-(2 * π * I * a / c)))
        (fun i => exp (2 * π * I * SixOne.saddleData.point u i / c)) ≠ 0)
    (hhigh : ∀ c : ℕ, c₀ < c → cuspTwist sixOneData c (exp (2 * π * I / c))
        (fun i => exp (2 * π * I * SixOne.saddleData.point u i / c)) ≠ 0) :
    HasNonvanishingExpansion sixOneData :=
  hasNonvanishingExpansion_of_point SixOne.isSplittable (SixOne.saddleBounds hu)
    SixOne.signSum_add SixOne.outOfRangeBelow (SixOne.isAlgebraicSaddle hu) SixOne.sumAt_ne_zero
      hsum hlow hhigh

/-- The sum of `6₂`. -/
theorem SixTwo.hasNonvanishingExpansion {u : ℂ} (hu : Expansion.SixTwo.saddleData.root.IsRoot u)
    {c₀ : ℕ}
    (hsum : ∀ N : ℕ, 420 < N → sumAt Expansion.SixTwo.sumData N (Canon.QuantumDilog.root N) ≠ 0)
    (hlow : ∀ (a : ℤ) (c : ℕ), 0 < c → c ≤ c₀ → IsCoprime a c →
      cuspTwist Expansion.SixTwo.sumData c (exp (-(2 * π * I * a / c)))
        (fun i => exp (2 * π * I * Expansion.SixTwo.saddleData.point u i / c)) ≠ 0)
    (hhigh : ∀ c : ℕ, c₀ < c → cuspTwist Expansion.SixTwo.sumData c (exp (2 * π * I / c))
        (fun i => exp (2 * π * I * Expansion.SixTwo.saddleData.point u i / c)) ≠ 0) :
    HasNonvanishingExpansion Expansion.SixTwo.sumData :=
  hasNonvanishingExpansion_of_point SixTwo.isSplittable (SixTwo.saddleBounds hu)
    SixTwo.signSum_add SixTwo.outOfRangeBelow (SixTwo.isAlgebraicSaddle hu) SixTwo.sumAt_ne_zero
      hsum hlow hhigh

/-- The sum of `6₃`. -/
theorem SixThree.hasNonvanishingExpansion {u : ℂ} (hu : Expansion.SixThree.saddleData.root.IsRoot u)
    {c₀ : ℕ}
    (hsum : ∀ N : ℕ, 400 < N → sumAt Expansion.SixThree.sumData N (Canon.QuantumDilog.root N) ≠ 0)
    (hlow : ∀ (a : ℤ) (c : ℕ), 0 < c → c ≤ c₀ → IsCoprime a c →
      cuspTwist Expansion.SixThree.sumData c (exp (-(2 * π * I * a / c)))
        (fun i => exp (2 * π * I * Expansion.SixThree.saddleData.point u i / c)) ≠ 0)
    (hhigh : ∀ c : ℕ, c₀ < c → cuspTwist Expansion.SixThree.sumData c (exp (2 * π * I / c))
        (fun i => exp (2 * π * I * Expansion.SixThree.saddleData.point u i / c)) ≠ 0) :
    HasNonvanishingExpansion Expansion.SixThree.sumData :=
  hasNonvanishingExpansion_of_point SixThree.isSplittable (Expansion.SixThree.saddleBounds hu)
    SixThree.signSum_add SixThree.outOfRangeBelow (SixThree.isAlgebraicSaddle hu)
      SixThree.sumAt_ne_zero hsum hlow hhigh

/-- The sum of `7₃`. -/
theorem SevenThree.hasNonvanishingExpansion {u : ℂ}
    (hu : Expansion.SevenThree.saddleData.root.IsRoot u)
    {c₀ : ℕ}
    (hsum : ∀ N : ℕ, 352 < N → sumAt Expansion.SevenThree.sumData N (Canon.QuantumDilog.root N) ≠ 0)
    (hlow : ∀ (a : ℤ) (c : ℕ), 0 < c → c ≤ c₀ → IsCoprime a c →
      cuspTwist Expansion.SevenThree.sumData c (exp (-(2 * π * I * a / c)))
        (fun i => exp (2 * π * I * Expansion.SevenThree.saddleData.point u i / c)) ≠ 0)
    (hhigh : ∀ c : ℕ, c₀ < c → cuspTwist Expansion.SevenThree.sumData c (exp (2 * π * I / c))
        (fun i => exp (2 * π * I * Expansion.SevenThree.saddleData.point u i / c)) ≠ 0) :
    HasNonvanishingExpansion Expansion.SevenThree.sumData :=
  hasNonvanishingExpansion_of_point SevenThree.isSplittable (SevenThree.saddleBounds hu)
    SevenThree.signSum_add SevenThree.outOfRangeBelow (SevenThree.isAlgebraicSaddle hu)
      SevenThree.sumAt_ne_zero hsum hlow hhigh

/-- The sum of `7₄`. -/
theorem SevenFour.hasNonvanishingExpansion {u : ℂ}
    (hu : Expansion.SevenFour.saddleData.root.IsRoot u)
    {c₀ : ℕ}
    (hsum : ∀ N : ℕ, 256 < N → sumAt Expansion.SevenFour.sumData N (Canon.QuantumDilog.root N) ≠ 0)
    (hlow : ∀ (a : ℤ) (c : ℕ), 0 < c → c ≤ c₀ → IsCoprime a c →
      cuspTwist Expansion.SevenFour.sumData c (exp (-(2 * π * I * a / c)))
        (fun i => exp (2 * π * I * Expansion.SevenFour.saddleData.point u i / c)) ≠ 0)
    (hhigh : ∀ c : ℕ, c₀ < c → cuspTwist Expansion.SevenFour.sumData c (exp (2 * π * I / c))
        (fun i => exp (2 * π * I * Expansion.SevenFour.saddleData.point u i / c)) ≠ 0) :
    HasNonvanishingExpansion Expansion.SevenFour.sumData :=
  hasNonvanishingExpansion_of_point SevenFour.isSplittable (SevenFour.saddleBounds hu)
    SevenFour.signSum_add SevenFour.outOfRangeBelow (SevenFour.isAlgebraicSaddle hu)
      SevenFour.sumAt_ne_zero hsum hlow hhigh

/-- The sum of `7₅`. -/
theorem SevenFive.hasNonvanishingExpansion {u : ℂ}
    (hu : Expansion.SevenFive.saddleData.root.IsRoot u)
    {c₀ : ℕ}
    (hsum : ∀ N : ℕ, 256 < N → sumAt Expansion.SevenFive.sumData N (Canon.QuantumDilog.root N) ≠ 0)
    (hlow : ∀ (a : ℤ) (c : ℕ), 0 < c → c ≤ c₀ → IsCoprime a c →
      cuspTwist Expansion.SevenFive.sumData c (exp (-(2 * π * I * a / c)))
        (fun i => exp (2 * π * I * Expansion.SevenFive.saddleData.point u i / c)) ≠ 0)
    (hhigh : ∀ c : ℕ, c₀ < c → cuspTwist Expansion.SevenFive.sumData c (exp (2 * π * I / c))
        (fun i => exp (2 * π * I * Expansion.SevenFive.saddleData.point u i / c)) ≠ 0) :
    HasNonvanishingExpansion Expansion.SevenFive.sumData :=
  hasNonvanishingExpansion_of_point SevenFive.isSplittable (saddleBounds_of_certificate
    Expansion.SevenFive.certificate_check Expansion.SevenFive.saddleData_check (by decide +kernel)
    hu)
    (by show ∑ j : Fin 5, _ + _ = _; simp [Expansion.SevenFive.sumData, Fin.sum_univ_five])
      (outOfRangeBelow_sevenFive (by norm_num [Expansion.SevenFive.certificate, GridTable.unit]))
      (SevenFive.isAlgebraicSaddle hu) SevenFive.sumAt_ne_zero hsum hlow hhigh

/-- The sum of `7₆`. -/
theorem SevenSix.hasNonvanishingExpansion {u : ℂ} (hu : Expansion.SevenSix.saddleData.root.IsRoot u)
    {c₀ : ℕ}
    (hsum : ∀ N : ℕ, 256 < N → sumAt Expansion.SevenSix.sumData N (Canon.QuantumDilog.root N) ≠ 0)
    (hlow : ∀ (a : ℤ) (c : ℕ), 0 < c → c ≤ c₀ → IsCoprime a c →
      cuspTwist Expansion.SevenSix.sumData c (exp (-(2 * π * I * a / c)))
        (fun i => exp (2 * π * I * Expansion.SevenSix.saddleData.point u i / c)) ≠ 0)
    (hhigh : ∀ c : ℕ, c₀ < c → cuspTwist Expansion.SevenSix.sumData c (exp (2 * π * I / c))
        (fun i => exp (2 * π * I * Expansion.SevenSix.saddleData.point u i / c)) ≠ 0) :
    HasNonvanishingExpansion Expansion.SevenSix.sumData :=
  hasNonvanishingExpansion_of_point SevenSix.isSplittable (saddleBounds_of_certificate
    Expansion.SevenSix.certificate_check Expansion.SevenSix.saddleData_check (by decide +kernel) hu)
    (by show ∑ j : Fin 6, _ + _ = _; simp [Expansion.SevenSix.sumData, Fin.sum_univ_six])
      (outOfRangeBelow_sevenSix (by norm_num [Expansion.SevenSix.certificate, GridTable.unit]))
      (SevenSix.isAlgebraicSaddle hu) SevenSix.sumAt_ne_zero hsum hlow hhigh

/-- The sum of `7₇`. -/
theorem SevenSeven.hasNonvanishingExpansion {u : ℂ}
    (hu : Expansion.SevenSeven.saddleData.root.IsRoot u)
    {c₀ : ℕ}
    (hsum : ∀ N : ℕ, 320 < N → sumAt Expansion.SevenSeven.sumData N (Canon.QuantumDilog.root N) ≠ 0)
    (hlow : ∀ (a : ℤ) (c : ℕ), 0 < c → c ≤ c₀ → IsCoprime a c →
      cuspTwist Expansion.SevenSeven.sumData c (exp (-(2 * π * I * a / c)))
        (fun i => exp (2 * π * I * Expansion.SevenSeven.saddleData.point u i / c)) ≠ 0)
    (hhigh : ∀ c : ℕ, c₀ < c → cuspTwist Expansion.SevenSeven.sumData c (exp (2 * π * I / c))
        (fun i => exp (2 * π * I * Expansion.SevenSeven.saddleData.point u i / c)) ≠ 0) :
    HasNonvanishingExpansion Expansion.SevenSeven.sumData :=
  hasNonvanishingExpansion_of_point SevenSeven.isSplittable (saddleBounds_of_certificate
    Expansion.SevenSeven.certificate_check Expansion.SevenSeven.saddleData_check
    (by decide +kernel) hu)
    (by show ∑ j : Fin 7, _ + _ = _; simp [Expansion.SevenSeven.sumData, Fin.sum_univ_seven])
      (outOfRangeBelow_sevenSeven (by norm_num [Expansion.SevenSeven.certificate, GridTable.unit]))
      (SevenSeven.isAlgebraicSaddle hu) SevenSeven.sumAt_ne_zero hsum hlow hhigh

end VolumeConjecture.ModularityAux

end

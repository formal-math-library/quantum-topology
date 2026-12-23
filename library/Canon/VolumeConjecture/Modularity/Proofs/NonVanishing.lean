/-
From non-vanishing at one root to non-vanishing at all of them.
-/
import Canon.VolumeConjecture.Modularity.Proofs.CuspAssembly
import Canon.VolumeConjecture.Modularity.Proofs.RootValues
import Canon.VolumeConjecture.Modularity.Proofs.Twist.Saddle

/-!
# No zero at any root of unity and at any cusp

The sum at a primitive root is in the algebra of functions of that root, so it is zero at all of
them or at none.  The twist at the saddle has the same property by the irreducibility of the
cyclotomic polynomials over the field of the saddle.  So checks up to a bound and an estimate at
one root beyond it give the non-vanishing everywhere, and with it the expansion at every cusp.

## Main definitions

* `VolumeConjecture.ModularityAux.HasNonvanishingExpansion`

## Main results

* `VolumeConjecture.ModularityAux.forall_sumAt_ne_zero`
* `VolumeConjecture.ModularityAux.forall_cuspTwist_ne_zero`
* `VolumeConjecture.ModularityAux.hasNonvanishingExpansion_of_saddle`
-/

noncomputable section

open scoped Real

open Complex Polynomial VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} {D : DilogData n}

/-- The sum of the data has an expansion at every cusp and no zero at a root of unity. -/
def HasNonvanishingExpansion (D : DilogData n) : Prop :=
  ∃ r, HasCuspExpansion (fun x : ℚ => sumAt D x.den (exp (-(2 * π * I * x)))) r ∧
    ∀ q, 1 ≤ q → ∀ z : ℂ, IsPrimitiveRoot z q → sumAt D q z ≠ 0

/-- A sum that is not zero at one primitive root is not zero at another. -/
theorem sumAt_ne_zero_of_isPrimitiveRoot {N : ℕ} (hN : 0 < N) {w z : ℂ} (hw : IsPrimitiveRoot w N)
    (hz : IsPrimitiveRoot z N) (h : sumAt D N w ≠ 0) : sumAt D N z ≠ 0 := fun h0 => h <| congrFun
  (eq_of_mem_rootAlgebra hN (sumAt_mem_rootAlgebra D hN self_mem_rootAlgebra) (zero_mem _)
    (z₀ := ⟨z, hz⟩) h0) ⟨w, hw⟩

/-- **No zero at any root of unity**, from the roots up to a bound and `exp (2πi/N)` beyond. -/
theorem forall_sumAt_ne_zero {N₀ : ℕ}
    (hlow : ∀ {N : ℕ}, 0 < N → N ≤ N₀ → ∀ {z : ℂ}, IsPrimitiveRoot z N → sumAt D N z ≠ 0)
    (hhigh : ∀ N : ℕ, N₀ < N → sumAt D N (Canon.QuantumDilog.root N) ≠ 0) :
    ∀ N, 1 ≤ N → ∀ z : ℂ, IsPrimitiveRoot z N → sumAt D N z ≠ 0 := fun N hN z hz =>
  (le_or_gt N N₀).elim (fun h => hlow hN h hz) fun h =>
    sumAt_ne_zero_of_isPrimitiveRoot hN (Canon.QuantumDilog.isPrimitiveRoot_root (by omega)) hz
      (hhigh N h)

variable {f : ℤ[X]} {P Q : Fin n → ℤ[X]} {z : Fin n → ℂ}

/-- **No zero at any cusp**, from all cusps up to a bound and the cusps `-1/c` beyond. -/
theorem forall_cuspTwist_ne_zero (hz : IsAlgebraicSaddle D f P Q z) {N₀ : ℕ}
    (hlow : ∀ (a : ℤ) (c : ℕ), 0 < c → c ≤ N₀ → IsCoprime a c →
      cuspTwist D c (exp (-(2 * π * I * a / c))) (fun i => exp (2 * π * I * z i / c)) ≠ 0)
    (hhigh : ∀ c : ℕ, N₀ < c →
      cuspTwist D c (exp (2 * π * I / c)) (fun i => exp (2 * π * I * z i / c)) ≠ 0) :
    ∀ (a : ℤ) (c : ℕ), 0 < c → IsCoprime a c →
      cuspTwist D c (exp (-(2 * π * I * a / c))) (fun i => exp (2 * π * I * z i / c)) ≠ 0 :=
  fun a c hc hac => (le_or_gt c N₀).elim (fun h => hlow a c hc h hac) fun h =>
    cuspTwist_saddle_ne_zero hz hc hac (isPrimitiveRoot_exp c hc.ne')
      (fun i => by rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hc.ne')]) (hhigh c h)

/-- **Expansion at every cusp and no zero**, for data with bounds at an algebraic saddle, from
finite checks up to two bounds and estimates at `exp (2πi/N)` and at the cusps `-1/c` beyond. -/
theorem hasNonvanishingExpansion_of_saddle (hD : IsSplittable D) {x₀ v : Fin n → ℝ}
    {K R₀ : Set (Fin n → ℝ)} {Y cf r : ℝ} (B : D.SaddleBounds x₀ v K R₀ Y cf r)
    (hσ : D.signSum + n = 3) (hout : OutOfRangeBelow D r)
    (hz : IsAlgebraicSaddle D f P Q (complexPoint x₀ v)) {N₀ c₀ : ℕ}
    (hsum : ∀ {N : ℕ}, 0 < N → N ≤ N₀ → ∀ {z : ℂ}, IsPrimitiveRoot z N → sumAt D N z ≠ 0)
    (hsum' : ∀ N : ℕ, N₀ < N → sumAt D N (Canon.QuantumDilog.root N) ≠ 0)
    (htwist : ∀ (a : ℤ) (c : ℕ), 0 < c → c ≤ c₀ → IsCoprime a c →
      cuspTwist D c (exp (-(2 * π * I * a / c)))
        (fun i => exp (2 * π * I * complexPoint x₀ v i / c)) ≠ 0)
    (htwist' : ∀ c : ℕ, c₀ < c → cuspTwist D c (exp (2 * π * I / c))
        (fun i => exp (2 * π * I * complexPoint x₀ v i / c)) ≠ 0) :
    HasNonvanishingExpansion D :=
  ⟨_, hasCuspExpansion_sumAt hD B hσ hout (forall_sumAt_ne_zero hsum hsum')
    (forall_cuspTwist_ne_zero hz htwist htwist'), forall_sumAt_ne_zero hsum hsum'⟩

end VolumeConjecture.ModularityAux

end

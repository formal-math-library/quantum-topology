import Canon.Published3.HabiroRing.PoincareSphere
import Canon.WRT.Unified.Sanity

/-!
# Tests for the series of the Poincaré homology sphere

* `exists_interpolates_series`: the link with the Witten–Reshetikhin–Turaev invariant of the
  Poincaré homology sphere, at the levels `1`, `2` and `5`.
* `one_sub_mul_proj_series`: the partial sums of the series, times `1 - q`.
* `one_add_mul_proj_series`: `1 + q (1 - q) J = ∑ₙ qⁿ (1 - qⁿ) ⋯ (1 - q²ⁿ⁻¹)`.
* `eval_neg_one_series`, `eval_five_series`: values at roots of unity.
* `coeff_taylor_series`: the first coefficients at `q = 1`, which are `1` and six times the Casson
  invariant `-1`.
-/

namespace Published3.PoincareSphereSanity

open HabiroRingB Polynomial
open scoped ContDiff Manifold

/-- Modulo `(q)_N` the element times `1 - q` is the sum of the first `N` products. -/
theorem one_sub_mul_proj_series (N : ℕ) :
    Ideal.Quotient.mk _ (1 - X) * proj N poincareSphereSeries =
      Ideal.Quotient.mk _ (∑ n ∈ Finset.range N,
        X ^ n * ∏ j ∈ Finset.range (n + 1), (1 - X ^ (n + j + 1))) := by
  rw [poincareSphereSeries, proj_poincareSphereSeries, ← map_mul, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun n _ => one_sub_X_mul_poincareSphereTerm n)

/-- The series `∑ₙ qⁿ (1 - qⁿ)(1 - qⁿ⁺¹) ⋯ (1 - q²ⁿ⁻¹)` of Lawrence and Zagier is
`1 + q (1 - q) J`. -/
theorem one_add_mul_proj_series (N : ℕ) :
    1 + Ideal.Quotient.mk _ (X * (1 - X)) * proj N poincareSphereSeries =
      Ideal.Quotient.mk _ (∑ n ∈ Finset.range (N + 1),
        X ^ n * ∏ j ∈ Finset.range n, (1 - X ^ (n + j))) := by
  rw [map_mul, mul_assoc, one_sub_mul_proj_series, ← map_mul,
    ← map_one (Ideal.Quotient.mk _), ← map_add, Finset.sum_range_succ', Finset.mul_sum]
  refine congrArg _ ?_
  rw [add_comm]
  refine congrArg₂ _ (Finset.sum_congr rfl fun n _ => ?_) (by simp)
  rw [← mul_assoc, ← pow_succ']
  exact congrArg _ (Finset.prod_congr rfl fun j _ => by rw [show n + j + 1 = n + 1 + j by omega])

/-- Surgery on the left-handed trefoil with framing `-1` gives an integral homology sphere, the
Poincaré sphere. The evaluations of the element at the roots of unity of the orders `1`, `2` and `5`
are values of its Witten–Reshetikhin–Turaev invariant. -/
theorem exists_interpolates_series :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
        WRT.IsSurgeryDiagram Diagram.Example.trefoilLeft Diagram.Example.trefoilLeftOrientation
          (fun _ => -1) M o ∧
        WRT.IsUnifiedInvariant.Interpolates
          (fun r A t => r = 1 ∨ r = 2 ∨ r = 5 → WRT.IsValue r A M o t) poincareSphereSeries := by
  obtain ⟨M, i₁, i₂, i₃, o, J, hM, hD, hJ, h⟩ :=
    WRT.exists_isIntegralHomologySphere_interpolates_series
  obtain rfl : J = poincareSphereSeries := HabiroRingB.ext hJ
  exact ⟨M, i₁, i₂, i₃, o, hM, hD, h⟩

/-- The value at `q = -1`. -/
theorem eval_neg_one_series (h : IsOfFinOrder (-1 : ℤ)) :
    eval (-1 : ℤ) h poincareSphereSeries = 1 :=
  eval_neg_one_poincareSphereSeries h

/-- The value at a root of unity of order five. -/
theorem eval_five_series {A : Type*} [CommRing A] [IsDomain A] {ζ : A}
    (hζ : IsOfFinOrder ζ) (h5 : orderOf ζ = 5) :
    eval ζ hζ poincareSphereSeries = 1 + ζ * (1 + ζ) * (1 - ζ ^ 3) :=
  eval_poincareSphereSeries_of_orderOf_eq_five hζ h5

/-- The expansion at `q = 1` begins with `1 - 6 (q - 1)`. -/
theorem coeff_taylor_series :
    PowerSeries.coeff 0 (taylor (1 : ℤ) IsOfFinOrder.one poincareSphereSeries) = 1 ∧
      PowerSeries.coeff 1 (taylor (1 : ℤ) IsOfFinOrder.one poincareSphereSeries) = -6 :=
  ⟨coeff_zero_taylor_poincareSphereSeries, coeff_one_taylor_poincareSphereSeries⟩

end Published3.PoincareSphereSanity

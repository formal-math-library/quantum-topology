/-
Tests of the shifted Ohtsuki coefficients.
-/
import Canon.WRT.ShiftedOhtsuki
import Canon.WRT.UnifiedSurgery.Sanity
import Canon.WRT.OhtsukiSeriesValue.Sanity
import Canon.Lemmas.HabiroRing.Basic

/-!
# Tests of `WRT.IsShiftedOhtsukiCoeff`

* The formula `λ'ₖ = λₖ - binom(λ₁, k)` on power series; the coefficient of degree one is `0`,
  and that of degree zero is the constant coefficient minus one.
* Values on power series: the powers `q ^ n = (1 + ℏ) ^ n`, `n` an integer, have all shifted
  coefficients `0`; the series `1 - 6 ℏ + 45 ℏ² - 464 ℏ³` has `λ'₂ = 24` and `λ'₃ = -408`, and
  `1 + 6 ℏ + 39 ℏ²` has `λ'₂ = 24` as well.
* The shifted series is `q ^ λ₁ (q ^ (-λ₁) x - 1)`: the normalisation by `q ^ (-λ₁)` of Habiro's
  `J̃_M`.
* On manifolds: the formula (12.10) of the source, and its first form, the coefficient of
  `ℏ ^ k` in `ι_1(J - q ^ λ₁)` with the power of the variable `q` of the Habiro ring; the
  coefficient of degree one is `0`; a manifold with a coefficient is an integral homology
  sphere; invariance under orientation-preserving diffeomorphisms; Euclidean space and real
  projective space have no coefficient.
* The 3-sphere has the coefficients `0`.
* The Poincaré homology sphere, surgery on the left-handed trefoil with framing `-1`: the
  expansion of its unified invariant begins with `1 - 6 ℏ + 45 ℏ²`, and `λ'₂ = 24`.
* When the value of the formula has the values of `τ` at the roots of unity, the coefficient is
  read off the Ohtsuki series `WRT.ohtsukiSeries`.
-/

namespace WRT

open scoped Manifold ContDiff
open Polynomial Metric

/-! ### Power series -/

/-- The formula of the source: `λ'ₖ = λₖ - binom(λ₁, k)`, with the generalised binomial
coefficient of the integer `λ₁`. -/
theorem shiftedCoeff_eq (x : PowerSeries ℤ) (k : ℕ) :
    shiftedCoeff x k = PowerSeries.coeff k x - Ring.choose (PowerSeries.coeff 1 x) k := by
  rw [shiftedCoeff, map_sub, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]

/-- The shifted coefficient of degree one is `0`: the series `x` and `(1 + ℏ) ^ λ₁` have the
same linear term. -/
theorem shiftedCoeff_one_right (x : PowerSeries ℤ) : shiftedCoeff x 1 = 0 := by
  rw [shiftedCoeff_eq, Ring.choose_one_right, sub_self]

/-- The shifted coefficient of degree zero is the constant coefficient minus one; it is `0` for
a series that begins with `1`. -/
theorem shiftedCoeff_zero_right (x : PowerSeries ℤ) :
    shiftedCoeff x 0 = PowerSeries.constantCoeff x - 1 := by
  rw [shiftedCoeff_eq, Ring.choose_zero_right, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Value. The power `q ^ n = (1 + ℏ) ^ n` of `q`, for an integer `n` of either sign, has all
its shifted coefficients equal to `0`. -/
theorem shiftedCoeff_binomialSeries (n : ℤ) (k : ℕ) :
    shiftedCoeff (PowerSeries.binomialSeries ℤ n) k = 0 := by
  rw [shiftedCoeff_eq, PowerSeries.binomialSeries_coeff, PowerSeries.binomialSeries_coeff,
    Ring.choose_one_right]
  simp

/-- Value. The series `1` has all its shifted coefficients equal to `0`. -/
theorem shiftedCoeff_one (k : ℕ) : shiftedCoeff 1 k = 0 := by
  rw [← PowerSeries.binomialSeries_zero (R := ℤ) (A := ℤ)]
  exact shiftedCoeff_binomialSeries 0 k

/-- Value. The polynomial `(1 + ℏ) ^ n`, the expansion of `q ^ n`, has all its shifted
coefficients equal to `0`. -/
theorem shiftedCoeff_one_add_X_pow (n k : ℕ) :
    shiftedCoeff ((1 + PowerSeries.X) ^ n) k = 0 := by
  rw [← PowerSeries.binomialSeries_nat (R := ℤ) (A := ℤ)]
  exact shiftedCoeff_binomialSeries n k

/-- The binomial series of `-n` is the inverse of that of `n`. -/
theorem binomialSeries_mul_neg (n : ℤ) :
    PowerSeries.binomialSeries ℤ n * PowerSeries.binomialSeries ℤ (-n) = 1 := by
  rw [← PowerSeries.binomialSeries_add, add_neg_cancel, PowerSeries.binomialSeries_zero]

/-- The shifted coefficients are the coefficients of `q ^ λ₁ (q ^ (-λ₁) x - 1)`: the series `x`
is first normalised by `q ^ (-λ₁)`, as Habiro's `J̃_M = q ^ (-λ₁(M)) J_M` is, and the
normalised series minus one is multiplied back by `q ^ λ₁`. -/
theorem shiftedCoeff_eq_coeff_mul (x : PowerSeries ℤ) (k : ℕ) :
    shiftedCoeff x k =
      PowerSeries.coeff k (PowerSeries.binomialSeries ℤ (PowerSeries.coeff 1 x) *
        (PowerSeries.binomialSeries ℤ (-PowerSeries.coeff 1 x) * x - 1)) := by
  rw [shiftedCoeff, mul_sub, ← mul_assoc, binomialSeries_mul_neg, one_mul, mul_one]

/-- Value. The series `1 - 6 ℏ + 45 ℏ² - 464 ℏ³`, with the negative linear coefficient `-6`: as
`binom(-6, 2) = 21` and `binom(-6, 3) = -56`, its shifted coefficients are `λ'₂ = 45 - 21 = 24`
and `λ'₃ = -464 + 56 = -408`. -/
theorem shiftedCoeff_neg_six :
    shiftedCoeff ((1 - 6 * Polynomial.X + 45 * Polynomial.X ^ 2 - 464 * Polynomial.X ^ 3 :
      Polynomial ℤ) : PowerSeries ℤ) 2 = 24 ∧
    shiftedCoeff ((1 - 6 * Polynomial.X + 45 * Polynomial.X ^ 2 - 464 * Polynomial.X ^ 3 :
      Polynomial ℤ) : PowerSeries ℤ) 3 = -408 := by
  have h1 : PowerSeries.coeff 1 ((1 - 6 * Polynomial.X + 45 * Polynomial.X ^ 2 -
      464 * Polynomial.X ^ 3 : Polynomial ℤ) : PowerSeries ℤ) = -6 := by
    rw [Polynomial.coeff_coe]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have h2 : PowerSeries.coeff 2 ((1 - 6 * Polynomial.X + 45 * Polynomial.X ^ 2 -
      464 * Polynomial.X ^ 3 : Polynomial ℤ) : PowerSeries ℤ) = 45 := by
    rw [Polynomial.coeff_coe]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have h3 : PowerSeries.coeff 3 ((1 - 6 * Polynomial.X + 45 * Polynomial.X ^ 2 -
      464 * Polynomial.X ^ 3 : Polynomial ℤ) : PowerSeries ℤ) = -464 := by
    rw [Polynomial.coeff_coe]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have c2 : Ring.choose (-6 : ℤ) 2 = 21 := by decide
  have c3 : Ring.choose (-6 : ℤ) 3 = -56 := by decide
  constructor
  · rw [shiftedCoeff_eq, h1, h2, c2]; norm_num
  · rw [shiftedCoeff_eq, h1, h3, c3]; norm_num

/-- Value. The series `1 + 6 ℏ + 39 ℏ²`, the beginning of the series above after the change of
`q` into `q⁻¹`, has the same shifted coefficient `λ'₂ = 39 - binom(6, 2) = 24`. -/
theorem shiftedCoeff_six :
    shiftedCoeff ((1 + 6 * Polynomial.X + 39 * Polynomial.X ^ 2 : Polynomial ℤ) :
      PowerSeries ℤ) 2 = 24 := by
  have h1 : PowerSeries.coeff 1 ((1 + 6 * Polynomial.X + 39 * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) = 6 := by
    rw [Polynomial.coeff_coe]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have h2 : PowerSeries.coeff 2 ((1 + 6 * Polynomial.X + 39 * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) = 39 := by
    rw [Polynomial.coeff_coe]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have c2 : Ring.choose (6 : ℤ) 2 = 15 := by decide
  rw [shiftedCoeff_eq, h1, h2, c2]; norm_num

/-- The Taylor expansion at `q = 1` of the power `q ^ n` of the variable of the Habiro ring, for
an integer `n`, is the binomial series `(1 + ℏ) ^ n`. -/
theorem taylor_qUnit_zpow (n : ℤ) :
    HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one
        ((HabiroRingB.isUnit_ofPolynomial_X.unit ^ n : HabiroRingBˣ) : HabiroRingB) =
      PowerSeries.binomialSeries ℤ n := by
  have h1 : HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one
      (HabiroRingB.isUnit_ofPolynomial_X.unit : HabiroRingB) =
        PowerSeries.binomialSeries ℤ (1 : ℤ) := by
    rw [IsUnit.unit_spec, HabiroRingB.taylor_ofPolynomial]
    have := PowerSeries.binomialSeries_nat (R := ℤ) (A := ℤ) 1
    rw [Nat.cast_one, pow_one] at this
    rw [this]
    simp [add_comm]
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, map_mul, ih, h1, ← PowerSeries.binomialSeries_add]
  | pred i ih =>
    have hinv : HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one
        ((HabiroRingB.isUnit_ofPolynomial_X.unit⁻¹ : HabiroRingBˣ) : HabiroRingB) =
          PowerSeries.binomialSeries ℤ (-1 : ℤ) := by
      have hu : HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one
          ((HabiroRingB.isUnit_ofPolynomial_X.unit⁻¹ : HabiroRingBˣ) : HabiroRingB) *
            PowerSeries.binomialSeries ℤ (1 : ℤ) = 1 := by
        rw [← h1, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      calc _ = HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one
            ((HabiroRingB.isUnit_ofPolynomial_X.unit⁻¹ : HabiroRingBˣ) : HabiroRingB) *
              (PowerSeries.binomialSeries ℤ (1 : ℤ) * PowerSeries.binomialSeries ℤ (-1 : ℤ)) := by
            rw [binomialSeries_mul_neg, mul_one]
        _ = PowerSeries.binomialSeries ℤ (-1 : ℤ) := by rw [← mul_assoc, hu, one_mul]
    rw [zpow_sub_one, Units.val_mul, map_mul, ih, hinv, ← PowerSeries.binomialSeries_add]
    rfl

/-! ### The shifted Ohtsuki coefficients of an oriented 3-manifold -/

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The formula (12.10) of the source: a shifted Ohtsuki coefficient is
`λₖ - binom(λ₁, k)`, where `λₙ` is the coefficient of `ℏⁿ` in the expansion `ι_1(J)` of a value
`J` of the formula for the unified invariant. -/
theorem isShiftedOhtsukiCoeff_iff (k : ℕ) (l : ℤ) :
    IsShiftedOhtsukiCoeff k M o l ↔ ∃ J : HabiroRingB, IsUnifiedSurgeryValue M o J ∧
      l = PowerSeries.coeff k (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) -
        Ring.choose (PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J)) k := by
  simp only [IsShiftedOhtsukiCoeff, shiftedCoeff_eq]

/-- The definition of the source: a shifted Ohtsuki coefficient is the coefficient of `ℏ ^ k`
in `ι_1(J - q ^ λ₁)`, where `q` is the variable of the Habiro ring, a unit, and `λ₁` is the
coefficient of `ℏ` in `ι_1(J)`. -/
theorem isShiftedOhtsukiCoeff_iff_coeff_taylor_sub (k : ℕ) (l : ℤ) :
    IsShiftedOhtsukiCoeff k M o l ↔ ∃ J : HabiroRingB, IsUnifiedSurgeryValue M o J ∧
      l = PowerSeries.coeff k (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one
        (J - ((HabiroRingB.isUnit_ofPolynomial_X.unit ^
          PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) : HabiroRingBˣ) :
            HabiroRingB))) := by
  simp only [IsShiftedOhtsukiCoeff, shiftedCoeff, map_sub, taylor_qUnit_zpow]

/-- The coefficient of `ℏ` of `ι_1(J - q ^ λ₁)` vanishes: the only shifted coefficient of
degree one is `0`. -/
theorem IsShiftedOhtsukiCoeff.eq_zero {l : ℤ} (h : IsShiftedOhtsukiCoeff 1 M o l) : l = 0 := by
  obtain ⟨J, -, rfl⟩ := h
  exact shiftedCoeff_one_right _

/-- A manifold with a shifted Ohtsuki coefficient is an integral homology sphere. -/
theorem IsShiftedOhtsukiCoeff.isIntegralHomologySphere {k : ℕ} {l : ℤ}
    (h : IsShiftedOhtsukiCoeff k M o l) : Manifold3.IsIntegralHomologySphere (𝓡 3) M := by
  obtain ⟨J, hJ, -⟩ := h
  exact hJ.isIntegralHomologySphere

/-- The shifted Ohtsuki coefficients of `(M, o)` are those of every oriented manifold related to
`(M, o)` by an orientation-preserving diffeomorphism. -/
theorem IsShiftedOhtsukiCoeff.of_diffeomorphic {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} {k : ℕ} {l : ℤ} (h : IsShiftedOhtsukiCoeff k M o l)
    (hd : o.Diffeomorphic o') : IsShiftedOhtsukiCoeff k M' o' l := by
  obtain ⟨J, hJ, hl⟩ := h
  exact ⟨J, hJ.of_diffeomorphic hd, hl⟩

/-- The link with the Ohtsuki series: on a manifold on which `τ` has at most one value at each
root of unity of odd prime power order, if a value `J` of the formula for the unified invariant
has the values of `τ` at the roots of unity, then the coefficient of `ℏ ^ k` in
`τ^O(M) - q ^ λ₁(M)`, read off the Ohtsuki series `WRT.ohtsukiSeries M o`, is a shifted Ohtsuki
coefficient. -/
theorem isShiftedOhtsukiCoeff_ohtsukiSeries
    (hV : ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
      ∀ t t', IsValue (p ^ e) A M o t → IsValue (p ^ e) A M o t' → t = t')
    {J : HabiroRingB} (hJ : IsUnifiedSurgeryValue M o J) (hJ' : IsUnifiedInvariant M o J)
    (k : ℕ) : IsShiftedOhtsukiCoeff k M o (shiftedCoeff (ohtsukiSeries M o) k) :=
  ⟨J, hJ, by rw [ohtsukiSeries_eq_taylor_of_isUnifiedInvariant hV hJ']⟩

end Manifold

/-! ### Values -/

/-- Non-example. Euclidean space `ℝ³` is not an integral homology sphere, and no integer is a
shifted Ohtsuki coefficient of it. -/
theorem not_isShiftedOhtsukiCoeff_euclidean (k : ℕ) (l : ℤ) :
    ¬IsShiftedOhtsukiCoeff k (EuclideanSpace ℝ (Fin 3)) (Manifold.Orientation.euclidean 3) l :=
  fun ⟨J, hJ, _⟩ => not_isUnifiedSurgeryValue_euclidean J hJ

/-- Non-example. Real projective 3-space, whose first homology group has order two, has no
shifted Ohtsuki coefficient, for any orientation. -/
theorem not_isShiftedOhtsukiCoeff_projectiveSpace
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)) (k : ℕ)
    (l : ℤ) : ¬IsShiftedOhtsukiCoeff k (Manifold3.SphereQuotient Quaternion.signSubgroup) o l :=
  fun ⟨J, hJ, _⟩ => not_isUnifiedSurgeryValue_projectiveSpace o J hJ

/-- Value. The 3-sphere, whose unified invariant is `1`, has the shifted Ohtsuki coefficients
`λ'ₖ(S³) = 0`. -/
theorem isShiftedOhtsukiCoeff_sphere (k : ℕ) :
    IsShiftedOhtsukiCoeff k (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) 0 :=
  ⟨1, isUnifiedSurgeryValue_sphere_one, by rw [map_one, shiftedCoeff_one]⟩

/-! ### The Poincaré homology sphere -/

/-- The expansion at `q = 1` of the series `∑ₖ q^k (q^{k+1}; q)_{k+1} / (1 - q)` of the Poincaré
sphere begins with `1 - 6 ℏ + 45 ℏ²`: the coefficient of `ℏ²` is `45`.  Only the terms of index
`0`, `1` and `2` count: `1`, `q (1 + q) (1 - q³)` and `q² (1 + q + q²) (1 - q⁴) (1 - q⁵)`. -/
theorem coeff_two_taylor_poincareSeries :
    PowerSeries.coeff 2 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one poincareSeries) = 45 := by
  have h3 : HabiroRingB.proj 3 poincareSeries = HabiroRingB.proj 3 (HabiroRingB.ofPolynomial
      (1 + X * ((1 + X) * (1 - X ^ 3)) +
        X ^ 2 * ((1 + X + X ^ 2) * ((1 - X ^ 4) * (1 - X ^ 5))))) := by
    rw [poincareSeries, HabiroRingB.proj_seriesSum, ← map_sum]
    congr 2
    simp [Finset.sum_range_succ, Finset.prod_range_succ, HabiroRingB.shiftedPochhammer]
  have hv : aeval (1 : ℤ) (derivative (derivative (1 + X * ((1 + X) * (1 - X ^ 3)) +
      X ^ 2 * ((1 + X + X ^ 2) * ((1 - X ^ 4) * (1 - X ^ 5))) : ℤ[X]))) = 90 := by
    simp [derivative_mul, derivative_pow]
  have hf := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℤ) 2)
    (1 + X * ((1 + X) * (1 - X ^ 3)) +
      X ^ 2 * ((1 + X + X ^ 2) * ((1 - X ^ 4) * (1 - X ^ 5))) : ℤ[X])
  have h2 : (2 : ℤ) * aeval (1 : ℤ) (hasseDeriv 2 (1 + X * ((1 + X) * (1 - X ^ 3)) +
      X ^ 2 * ((1 + X + X ^ 2) * ((1 - X ^ 4) * (1 - X ^ 5))) : ℤ[X])) = 90 := by
    have h : aeval (1 : ℤ) ((Nat.factorial 2 • hasseDeriv 2) (1 + X * ((1 + X) * (1 - X ^ 3)) +
        X ^ 2 * ((1 + X + X ^ 2) * ((1 - X ^ 4) * (1 - X ^ 5))) : ℤ[X])) = 90 := by
      rw [hf]
      exact hv
    rw [LinearMap.smul_apply, map_nsmul, nsmul_eq_mul] at h
    rw [← h]
    norm_num [Nat.factorial]
  rw [HabiroRingB.coeff_taylor_congr IsOfFinOrder.one (by simp) h3,
    HabiroRingB.coeff_taylor_ofPolynomial]
  linarith

/-- Value. The shifted coefficient of degree two of the expansion of the series of the Poincaré
sphere is `λ'₂ = 45 - binom(-6, 2) = 24`. -/
theorem shiftedCoeff_taylor_poincareSeries :
    shiftedCoeff (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one poincareSeries) 2 = 24 := by
  have c2 : Ring.choose (-6 : ℤ) 2 = 21 := by decide
  rw [shiftedCoeff_eq, coeff_two_taylor_poincareSeries, coeff_one_taylor_poincareSeries.2, c2]
  norm_num

/-- Example: the Poincaré homology sphere, built.  There are a left-handed trefoil `K`, the
closed braid of `σ₀⁻³ σ₁ σ₂ σ₃` with the vertical field, and an oriented 3-manifold `(M, o)`
obtained by surgery on `K` with framing `-1`, such that `24` is a shifted Ohtsuki coefficient
`λ'₂` of `(M, o)`, as in the source's table, and `0` one of degree one. -/
theorem exists_isShiftedOhtsukiCoeff_poincare :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M),
      Braid.IsClosedBraid
          ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
            List (Fin (5 - 1) × Bool)) K.toLink ∧ K.IsBlackboard ∧
        Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => -1⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o ∧
        IsShiftedOhtsukiCoeff 2 M o 24 ∧ IsShiftedOhtsukiCoeff 1 M o 0 := by
  obtain ⟨K, M, i₁, i₂, i₃, o, hK, hb, hs, hJ, -, -⟩ := exists_isUnifiedSurgeryValue_poincareSeries
  exact ⟨K, M, i₁, i₂, i₃, o, hK, hb, hs,
    ⟨poincareSeries, hJ, shiftedCoeff_taylor_poincareSeries.symm⟩,
    ⟨poincareSeries, hJ, (shiftedCoeff_one_right _).symm⟩⟩

end WRT

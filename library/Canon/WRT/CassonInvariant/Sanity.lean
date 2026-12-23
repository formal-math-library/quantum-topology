/-
Tests of the Casson invariant through the Ohtsuki series.
-/
import Canon.WRT.CassonInvariant
import Canon.WRT.UnifiedSurgery.Sanity
import Canon.WRT.OhtsukiSeriesValue.Sanity
import Canon.Lemmas.HabiroRing.Basic

/-!
# Tests of `WRT.IsCassonValue`

* On elements of the Habiro ring: `6 λ` is the coefficient of `q - 1`; for a polynomial `p` it
  is the derivative `p'(1)`; the powers `q ^ n` have `λ = n / 6`, so `q ^ 6` has `λ = 1` and
  `q ^ (-6)` has `λ = -1`; for elements with the value `1` at `q = 1`, a product has the sum of
  the numbers of its factors.
* On manifolds: the definition with the denominator cleared; a manifold with a Casson value is
  an integral homology sphere; invariance under orientation-preserving diffeomorphisms;
  Euclidean space and real projective space have no Casson value.
* The link with the Ohtsuki series given by the values of `τ` at the roots of unity
  (`WRT.IsOhtsukiSeries`, `WRT.ohtsukiSeries`): when a value of the formula for the unified
  invariant has the values of `τ` at the roots of unity, its expansion is an Ohtsuki series, and
  one sixth of the coefficient of `q - 1` of the Ohtsuki series is a Casson value.
* The 3-sphere has the Casson value `0`.
* The surgery formula on a knot with cyclotomic coefficients `C_k`: surgery with framing `-s`
  has the Casson value `s C_1(1)`.
* The figure-eight knot: the surgeries with framings `-1` and `1` have the Casson values `1`
  and `-1`.
* The left-handed trefoil: surgery with framing `-1`, the Poincaré homology sphere, has the
  Casson value `-1`, and the same manifold with the opposite orientation has the Casson value
  `1`; surgery with framing `1` has the Casson value `1`.
-/

namespace WRT

open scoped Manifold ContDiff
open Polynomial Metric ColoredJones

/-! ### Elements of the Habiro ring -/

/-- The number `6 λ` of an element of the Habiro ring is the coefficient of `q - 1` in its
expansion at `q = 1`, an integer. -/
theorem IsCassonValue.six_mul_coeff (J : HabiroRingB) :
    6 * IsCassonValue.coeff J =
      ((PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) : ℤ) : ℚ) := by
  rw [IsCassonValue.coeff]
  ring

/-- Value. For a polynomial `p` in `q`, the number `6 λ` is the derivative of `p` at `q = 1`. -/
theorem IsCassonValue.six_mul_coeff_ofPolynomial (p : ℤ[X]) :
    6 * IsCassonValue.coeff (HabiroRingB.ofPolynomial p) = ((derivative p).eval 1 : ℤ) := by
  rw [IsCassonValue.six_mul_coeff, HabiroRingB.coeff_taylor_ofPolynomial, hasseDeriv_one,
    coe_aeval_eq_eval]

/-- Value. The element `1` has the number `0`. -/
theorem IsCassonValue.coeff_one : IsCassonValue.coeff 1 = 0 := by
  rw [IsCassonValue.coeff, map_one, PowerSeries.coeff_one, if_neg one_ne_zero, Int.cast_zero,
    zero_div]

/-- Value. The power `q ^ n` has the number `n / 6`. -/
theorem IsCassonValue.coeff_ofPolynomial_X_pow (n : ℕ) :
    IsCassonValue.coeff (HabiroRingB.ofPolynomial (X ^ n)) = n / 6 := by
  have h := IsCassonValue.six_mul_coeff_ofPolynomial (X ^ n)
  have hd : (derivative (X ^ n : ℤ[X])).eval 1 = n := by
    rw [derivative_X_pow]
    simp
  rw [hd] at h
  rw [eq_div_iff (by norm_num : (6 : ℚ) ≠ 0), mul_comm, h]
  simp

/-- Value. The element `q ^ 6` has the number `1`: its expansion is `1 + 6 (q - 1) + ⋯`. -/
theorem IsCassonValue.coeff_ofPolynomial_X_pow_six :
    IsCassonValue.coeff (HabiroRingB.ofPolynomial (X ^ 6)) = 1 := by
  rw [IsCassonValue.coeff_ofPolynomial_X_pow]
  norm_num

/-- Value. The polynomial `1 - 6 (q - 1) + 45 (q - 1)²` has the number `-1`: only the
coefficient of `q - 1` counts, and it is divided by `6`. -/
theorem IsCassonValue.coeff_ofPolynomial_neg_six :
    IsCassonValue.coeff (HabiroRingB.ofPolynomial (1 - 6 * (X - 1) + 45 * (X - 1) ^ 2)) =
      -1 := by
  have h := IsCassonValue.six_mul_coeff_ofPolynomial (1 - 6 * (X - 1) + 45 * (X - 1) ^ 2)
  have hd : (derivative (1 - 6 * (X - 1) + 45 * (X - 1) ^ 2 : ℤ[X])).eval 1 = -6 := by
    simp [derivative_mul, derivative_pow]
  rw [hd] at h
  have h6 : (6 : ℚ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h6
  rw [h]
  norm_num

/-- For elements with the value `1` at `q = 1`, the number of a product is the sum of the
numbers of the factors: the coefficient of `q - 1` is additive on series that begin with `1`. -/
theorem IsCassonValue.coeff_mul {J J' : HabiroRingB}
    (hJ : HabiroRingB.eval (1 : ℤ) IsOfFinOrder.one J = 1)
    (hJ' : HabiroRingB.eval (1 : ℤ) IsOfFinOrder.one J' = 1) :
    IsCassonValue.coeff (J * J') = IsCassonValue.coeff J + IsCassonValue.coeff J' := by
  rw [IsCassonValue.coeff, IsCassonValue.coeff, IsCassonValue.coeff, map_mul,
    PowerSeries.coeff_one_mul, HabiroRingB.constantCoeff_taylor,
    HabiroRingB.constantCoeff_taylor, hJ, hJ']
  push_cast
  ring

/-! ### Manifolds -/

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The definition with the denominator cleared: `l` is a Casson value of `(M, o)` exactly when
`6 l` is the coefficient `λ₁` of `q - 1` in the expansion at `q = 1` of a value of the formula
for the unified invariant of `(M, o)`. -/
theorem isCassonValue_iff (l : ℚ) :
    IsCassonValue M o l ↔ ∃ J : HabiroRingB, IsUnifiedSurgeryValue M o J ∧
      6 * l = ((PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) : ℤ) : ℚ) := by
  refine exists_congr fun J => and_congr_right fun _ => ?_
  rw [← IsCassonValue.six_mul_coeff]
  constructor
  · rintro rfl
    rfl
  · intro h
    exact mul_left_cancel₀ (by norm_num : (6 : ℚ) ≠ 0) h

/-- Every value `J` of the formula for the unified invariant gives a Casson value: one sixth of
the coefficient of `q - 1` in its expansion. -/
theorem IsUnifiedSurgeryValue.isCassonValue {J : HabiroRingB} (h : IsUnifiedSurgeryValue M o J) :
    IsCassonValue M o (IsCassonValue.coeff J) :=
  ⟨J, h, rfl⟩

/-- A manifold with a Casson value is an integral homology sphere. -/
theorem IsCassonValue.isIntegralHomologySphere {l : ℚ} (h : IsCassonValue M o l) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M := by
  obtain ⟨J, hJ, -⟩ := h
  exact hJ.isIntegralHomologySphere

/-- A Casson value of `(M, o)` is a Casson value of every oriented manifold related to `(M, o)`
by an orientation-preserving diffeomorphism. -/
theorem IsCassonValue.of_diffeomorphic {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} {l : ℚ} (h : IsCassonValue M o l)
    (hd : o.Diffeomorphic o') : IsCassonValue M' o' l := by
  obtain ⟨J, hJ, hl⟩ := h
  exact ⟨J, hJ.of_diffeomorphic hd, hl⟩

/-- The link with the Ohtsuki series.  If a value `J` of the formula for the unified invariant
has the values of `τ` at the roots of unity, then `(M, o)` has an Ohtsuki series `x`, a power
series that converges to values of `τ` at the roots of unity of odd prime power order, such that
one sixth of the coefficient of `q - 1` in `x` is a Casson value: the expansion of `J`. -/
theorem IsUnifiedSurgeryValue.exists_isOhtsukiSeries_isCassonValue {J : HabiroRingB}
    (hJ : IsUnifiedSurgeryValue M o J) (hJ' : IsUnifiedInvariant M o J) :
    ∃ x : PowerSeries ℤ, IsOhtsukiSeries M o x ∧
      IsCassonValue M o (((PowerSeries.coeff 1 x : ℤ) : ℚ) / 6) :=
  ⟨_, isOhtsukiSeries_taylor_of_isUnifiedInvariant hJ'.1 hJ', hJ.isCassonValue⟩

/-- The link with the Ohtsuki series: on a manifold on which `τ` has at most one value at each
root of unity of odd prime power order, if a value `J` of the formula for the unified invariant
has the values of `τ` at the roots of unity, then one sixth of the coefficient of `q - 1` in
every Ohtsuki series of the manifold is a Casson value. -/
theorem IsOhtsukiSeries.isCassonValue
    (hV : ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
      ∀ t t', IsValue (p ^ e) A M o t → IsValue (p ^ e) A M o t' → t = t')
    {J : HabiroRingB} (hJ : IsUnifiedSurgeryValue M o J) (hJ' : IsUnifiedInvariant M o J)
    {x : PowerSeries ℤ} (hx : IsOhtsukiSeries M o x) :
    IsCassonValue M o (((PowerSeries.coeff 1 x : ℤ) : ℚ) / 6) := by
  rw [isOhtsukiSeries_eq_taylor_of_isUnifiedInvariant hV hJ' hx]
  exact hJ.isCassonValue

/-- Under the same hypotheses, one sixth of the coefficient of `q - 1` in the Ohtsuki series
`WRT.ohtsukiSeries M o` is a Casson value. -/
theorem isCassonValue_ohtsukiSeries
    (hV : ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
      ∀ t t', IsValue (p ^ e) A M o t → IsValue (p ^ e) A M o t' → t = t')
    {J : HabiroRingB} (hJ : IsUnifiedSurgeryValue M o J) (hJ' : IsUnifiedInvariant M o J) :
    IsCassonValue M o (((PowerSeries.coeff 1 (ohtsukiSeries M o) : ℤ) : ℚ) / 6) := by
  rw [ohtsukiSeries_eq_taylor_of_isUnifiedInvariant hV hJ']
  exact hJ.isCassonValue

end Manifold

/-! ### Values -/

/-- Non-example. Euclidean space `ℝ³` is not an integral homology sphere, and no number is a
Casson value of it. -/
theorem not_isCassonValue_euclidean (l : ℚ) :
    ¬IsCassonValue (EuclideanSpace ℝ (Fin 3)) (Manifold.Orientation.euclidean 3) l :=
  fun ⟨J, hJ, _⟩ => not_isUnifiedSurgeryValue_euclidean J hJ

/-- Non-example. Real projective 3-space, whose first homology group has order two, has no
Casson value, for any orientation. -/
theorem not_isCassonValue_projectiveSpace
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)) (l : ℚ) :
    ¬IsCassonValue (Manifold3.SphereQuotient Quaternion.signSubgroup) o l :=
  fun ⟨J, hJ, _⟩ => not_isUnifiedSurgeryValue_projectiveSpace o J hJ

/-- Value. The 3-sphere has the Casson value `0`: the formula has the value `1` on it. -/
theorem isCassonValue_sphere_zero :
    IsCassonValue (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) 0 :=
  ⟨1, isUnifiedSurgeryValue_sphere_one, IsCassonValue.coeff_one.symm⟩

/-- **The surgery formula on a knot.**  Let the knot `K`, the closed braid of a word with
exponent sum `0` with the vertical field, have the cyclotomic coefficients `c_k` with classes
`C_k` in the Habiro ring, `C_0 = 1`.  If surgery on this knot with framing `-s`, `s = ±1`, gives
the oriented manifold `(M, o)`, then `s C_1(1)` is a Casson value of `(M, o)`, where `C_1(1)` is
the value of `C_1` at `q = 1`. -/
theorem HasCyclotomicCoefficients.isCassonValue
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {c : ℕ → RatFunc ℚ}
    {Cc : ℕ → HabiroRingB} {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (hc : HasCyclotomicCoefficients K c) (hcl : ∀ k n, IsLaurentClass n (c k) (Cc k))
    (h0 : Cc 0 = 1) (hK : Braid.IsClosedBraid w K.toLink) (hb : K.IsBlackboard)
    (he : wordExponent w = 0) (s : ℤˣ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    (hs : Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => -((s : ℤˣ) : ℤ)⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o) :
    IsCassonValue M o
      ((((s : ℤˣ) : ℤ) * HabiroRingB.eval (1 : ℤ) IsOfFinOrder.one (Cc 1) : ℤ) : ℚ) := by
  refine ⟨twistSeries s Cc, hc.isUnifiedSurgeryValue hcl hK hb he s hs, ?_⟩
  rw [IsCassonValue.coeff, coeff_one_taylor_twistSeries, h0, map_one, PowerSeries.coeff_one,
    if_neg one_ne_zero]
  push_cast
  ring

/-- **The figure-eight knot.**  For `s = ±1` there are a figure-eight knot `K`, the closed braid
of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` with the vertical field, and an oriented 3-manifold `(M, o)` obtained by
surgery on `K` with framing `-s`, and `s` is a Casson value of `(M, o)`: surgery with framing
`-1` has the Casson value `1`, surgery with framing `1` the Casson value `-1`. -/
theorem exists_isCassonValue_figureEight (s : ℤˣ) :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M),
      Braid.IsClosedBraid
          ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))
          K.toLink ∧ K.IsBlackboard ∧
        Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => -((s : ℤˣ) : ℤ)⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o ∧
        IsCassonValue M o (((s : ℤˣ) : ℤ) : ℚ) := by
  obtain ⟨K, M, i₁, i₂, i₃, o, hK, hb, hs, hJ, -, h1⟩ := exists_isUnifiedSurgeryValue_figureEight s
  refine ⟨K, M, i₁, i₂, i₃, o, hK, hb, hs, _, hJ, ?_⟩
  rw [IsCassonValue.coeff, h1]
  push_cast
  ring

/-- **The Poincaré homology sphere.**  There are a left-handed trefoil `K`, the closed braid of
`σ₀⁻³ σ₁ σ₂ σ₃` with the vertical field, and an oriented 3-manifold `(M, o)` obtained by surgery
on `K` with framing `-1`, such that `-1` is a Casson value of `(M, o)` and `1` is a Casson value
of `M` with the opposite orientation. -/
theorem exists_isCassonValue_poincare :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M),
      Braid.IsClosedBraid
          ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
            List (Fin (5 - 1) × Bool)) K.toLink ∧ K.IsBlackboard ∧
        Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => -1⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o ∧
        IsCassonValue M o (-1) ∧ IsCassonValue M (-o) 1 := by
  obtain ⟨K, M, i₁, i₂, i₃, o, hK, hb, hs, hJ, hJ', h1, h2, -⟩ :=
    exists_isUnifiedSurgeryValue_poincareSeries_neg
  refine ⟨K, M, i₁, i₂, i₃, o, hK, hb, hs, ⟨_, hJ, ?_⟩, ⟨_, hJ', ?_⟩⟩
  · rw [IsCassonValue.coeff, h1]
    norm_num
  · rw [IsCassonValue.coeff, h2]
    norm_num

/-- **Framing `1` on the left-handed trefoil.**  There are a left-handed trefoil `K` and an
oriented 3-manifold `(M, o)` obtained by surgery on `K` with framing `1`, and `1` is a Casson
value of `(M, o)`: the two surgeries on the trefoil have the Casson values `-1` and `1`. -/
theorem exists_isCassonValue_leftTrefoil_one :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M),
      Braid.IsClosedBraid
          ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
            List (Fin (5 - 1) × Bool)) K.toLink ∧ K.IsBlackboard ∧
        Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => 1⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o ∧
        IsCassonValue M o 1 := by
  obtain ⟨K, M, i₁, i₂, i₃, o, hK, hb, hs⟩ := exists_isSurgery_of_word (m := 4)
    ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
      List (Fin (4 + 1 - 1) × Bool)) (by decide) 1
  refine ⟨K, M, i₁, i₂, i₃, o, hK, hb, hs, _, isUnifiedSurgeryValue_leftTrefoil_one hK hb hs, ?_⟩
  rw [IsCassonValue.coeff, (coeff_one_taylor_twistSeries_one 1).2]
  norm_num

end WRT

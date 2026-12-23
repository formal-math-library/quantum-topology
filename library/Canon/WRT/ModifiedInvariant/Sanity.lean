/-
Tests of the modified invariant of Witten, Reshetikhin and Turaev.
-/
import Canon.WRT.ModifiedInvariant
import Canon.WRT.OhtsukiSeriesValue.Sanity
import Canon.Lemmas.WRT.ExpRoot

/-!
# Tests of `WRT.IsModifiedInvariant`

* The roots of unity: `ζ_r` is a primitive `r`-th root of unity, `ζ₁ = 1`, `ζ₂ = -1`, `ζ₄ = i`.
* The normalisation: it is undone by `q ^ λ₁`, it takes `1`, `q` and `q²` to `1`, and for an
  element with the value `1` at `q = 1` it removes the term in `q - 1`.
* The value at `ζ_r` of a normalised element is `ζ_r ^ (-λ₁) ev_{ζ_r}`; for `2q - 1` it is
  `1 - 2i` at `r = 4`.
* A modified invariant is `ζ_r ^ (-λ₁) τ_r(M)` for an Ohtsuki series of the manifold; it lies
  in `ℤ[ζ_r]`, is unique when `τ` is single-valued, is `1` at `r = 1` and `±1` at `r = 2`, and is
  carried along diffeomorphisms that preserve the orientations.
* Values: `1` for the 3-sphere, with nothing assumed; `ζ² + ζ³ - 1` at `r = 5` for the Poincaré
  homology sphere of either orientation if `τ` is single-valued; none for `ℝ³`, for real
  projective space and for a built surgery that is no homology sphere; none at the level `0`.
-/

namespace WRT

open scoped Manifold ContDiff

namespace IsModifiedInvariant

open Polynomial

/-! ### The roots of unity `ζ_r` -/

/-- The root of unity `ζ_r` is a primitive `r`-th root of unity, for `r ≥ 1`. -/
theorem isPrimitiveRoot_root {r : ℕ} (hr : r ≠ 0) : IsPrimitiveRoot (root r) r :=
  Complex.isPrimitiveRoot_exp r hr

/-- The root of unity `ζ_r` has finite order, for every `r`. -/
theorem isOfFinOrder_root (r : ℕ) : IsOfFinOrder (root r) :=
  Complex.isOfFinOrder_exp_two_pi_mul_I_div r

/-- The order of `ζ_r` is `r`, for `r ≥ 1`. -/
theorem orderOf_root {r : ℕ} (hr : r ≠ 0) : orderOf (root r) = r :=
  Complex.orderOf_exp_two_pi_mul_I_div hr

/-- Value. `ζ₁ = 1`. -/
theorem root_one : root 1 = 1 := by
  have h := (isPrimitiveRoot_root one_ne_zero).pow_eq_one
  rwa [pow_one] at h

/-- Value. `ζ₂ = -1`. -/
theorem root_two : root 2 = -1 :=
  (isPrimitiveRoot_root two_ne_zero).eq_neg_one_of_two_right

/-- Value. `ζ₄ = i`, not `-i`: the root of unity is `exp (2 π i / r)`, not its inverse. -/
theorem root_four : root 4 = Complex.I := by
  rw [root, show (2 * Real.pi * Complex.I / (4 : ℕ) : ℂ) = (Real.pi / 2 : ℝ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- Value. For `r = 0` the root of unity is `1`. -/
theorem root_zero : root 0 = 1 := by
  simp [root]

/-! ### The normalisation -/

/-- The normalisation is undone by the power `q ^ λ₁`. -/
theorem zpow_mul_normalize (J : HabiroRingB) :
    ((HabiroRingB.isUnit_ofPolynomial_X.unit ^
        PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) : HabiroRingBˣ) :
      HabiroRingB) * normalize J = J := by
  rw [normalize, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, one_mul]

/-- The coefficient `λ₁` of a polynomial `P` in `q` is the derivative of `P` at `1`. -/
theorem coeff_one_taylor_ofPolynomial_one (P : ℤ[X]) :
    PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one
      (HabiroRingB.ofPolynomial P)) = aeval (1 : ℤ) (derivative P) := by
  rw [HabiroRingB.coeff_taylor_ofPolynomial, hasseDeriv_one]

/-- Value. The element `1` is normalised. -/
theorem normalize_one : normalize 1 = 1 := by
  rw [normalize, map_one (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one), PowerSeries.coeff_one,
    if_neg one_ne_zero, neg_zero, zpow_zero, Units.val_one, mul_one]

/-- Value. The normalisation takes `q` to `1`. -/
theorem normalize_ofPolynomial_X : normalize (HabiroRingB.ofPolynomial X) = 1 := by
  have h := zpow_mul_normalize (HabiroRingB.ofPolynomial X)
  rw [coeff_one_taylor_ofPolynomial_one, derivative_X, map_one, zpow_one,
    IsUnit.unit_spec] at h
  exact HabiroRingB.isUnit_ofPolynomial_X.mul_left_cancel (h.trans (mul_one _).symm)

/-- Value. The normalisation takes `q²` to `1`. -/
theorem normalize_ofPolynomial_X_sq : normalize (HabiroRingB.ofPolynomial (X ^ 2)) = 1 := by
  have h := zpow_mul_normalize (HabiroRingB.ofPolynomial (X ^ 2))
  have h1 : aeval (1 : ℤ) (derivative (X ^ 2 : ℤ[X])) = ((2 : ℕ) : ℤ) := by simp
  rw [coeff_one_taylor_ofPolynomial_one, h1, zpow_natCast, Units.val_pow_eq_pow_val,
    IsUnit.unit_spec, map_pow] at h
  rw [map_pow]
  exact (HabiroRingB.isUnit_ofPolynomial_X.pow 2).mul_left_cancel (h.trans (mul_one _).symm)

/-- The coefficient of `q - 1` of a product of two power series with constant term `1` is the
sum of their coefficients of `q - 1`. -/
theorem coeff_one_mul {x y : PowerSeries ℤ} (hx : PowerSeries.constantCoeff x = 1)
    (hy : PowerSeries.constantCoeff y = 1) :
    PowerSeries.coeff 1 (x * y) = PowerSeries.coeff 1 x + PowerSeries.coeff 1 y := by
  rw [PowerSeries.coeff_mul, show Finset.HasAntidiagonal.antidiagonal 1 =
    {((0 : ℕ), (1 : ℕ)), (1, 0)} from rfl, Finset.sum_pair (by decide)]
  simp [hx, hy, add_comm]

/-- The expansion in powers of `q - 1` of the power `q ^ l` of the unit `q` of the Habiro ring
is `1 + l (q - 1) + ⋯`, for every integer `l`. -/
theorem taylor_zpow (l : ℤ) :
    PowerSeries.constantCoeff (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one
      ((HabiroRingB.isUnit_ofPolynomial_X.unit ^ l : HabiroRingBˣ) : HabiroRingB)) = 1 ∧
    PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one
      ((HabiroRingB.isUnit_ofPolynomial_X.unit ^ l : HabiroRingBˣ) : HabiroRingB)) = l := by
  set φ := HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one with hφ
  set u := HabiroRingB.isUnit_ofPolynomial_X.unit with hu
  have hq : φ (u : HabiroRingB) = 1 + PowerSeries.X := by
    rw [hu, IsUnit.unit_spec, hφ, HabiroRingB.taylor_ofPolynomial]
    simp [add_comm]
  have hq0 : PowerSeries.constantCoeff (φ (u : HabiroRingB)) = 1 := by rw [hq]; simp
  have hq1 : PowerSeries.coeff 1 (φ (u : HabiroRingB)) = 1 := by
    rw [hq]; simp [PowerSeries.coeff_one]
  have hinv : φ (u : HabiroRingB) * φ ((u⁻¹ : HabiroRingBˣ) : HabiroRingB) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hi0 : PowerSeries.constantCoeff (φ ((u⁻¹ : HabiroRingBˣ) : HabiroRingB)) = 1 := by
    have h := congrArg PowerSeries.constantCoeff hinv
    rwa [map_mul, hq0, one_mul, map_one] at h
  have hi1 : PowerSeries.coeff 1 (φ ((u⁻¹ : HabiroRingBˣ) : HabiroRingB)) = -1 := by
    have h := congrArg (PowerSeries.coeff 1) hinv
    rw [coeff_one_mul hq0 hi0, hq1, PowerSeries.coeff_one, if_neg one_ne_zero] at h
    linarith
  induction l using Int.induction_on with
  | zero => simp [PowerSeries.coeff_one]
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, map_mul]
    refine ⟨by rw [map_mul, ih.1, hq0, one_mul], ?_⟩
    rw [coeff_one_mul ih.1 hq0, ih.2, hq1]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, map_mul]
    refine ⟨by rw [map_mul, ih.1, hi0, one_mul], ?_⟩
    rw [coeff_one_mul ih.1 hi0, ih.2, hi1]
    ring

/-- The normalisation removes the term in `q - 1`: for an element `J` with the value `1` at
`q = 1`, the expansion of `q ^ (-λ₁) J` has no term in `q - 1`. -/
theorem coeff_one_taylor_normalize {J : HabiroRingB}
    (h : HabiroRingB.eval (1 : ℤ) IsOfFinOrder.one J = 1) :
    PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one (normalize J)) = 0 := by
  have h0 : PowerSeries.constantCoeff (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) = 1 := by
    rw [HabiroRingB.constantCoeff_taylor, h]
  have hz := taylor_zpow (-PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J))
  rw [normalize, map_mul, coeff_one_mul hz.1 h0, hz.2, neg_add_cancel]

/-- The value at `ζ_r` of the normalised element is `ζ_r ^ (-λ₁) ev_{ζ_r}(J)`. -/
theorem ofElement_eq (r : ℕ) (J : HabiroRingB) :
    ofElement r J =
      root r ^ (-PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J)) *
        HabiroRingB.eval (root r) (isOfFinOrder_root r) J := by
  have hζ := isOfFinOrder_root r
  have hq : (Units.map (HabiroRingB.eval (root r) hζ : HabiroRingB →* ℂ)
      HabiroRingB.isUnit_ofPolynomial_X.unit : ℂ) = root r := by
    rw [Units.coe_map, IsUnit.unit_spec]
    exact (HabiroRingB.eval_ofPolynomial hζ X).trans (aeval_X _)
  have h := congrArg (fun u : ℂˣ => (u : ℂ)) (map_zpow
    (Units.map (HabiroRingB.eval (root r) hζ : HabiroRingB →* ℂ))
    HabiroRingB.isUnit_ofPolynomial_X.unit
      (-PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J)))
  simp only [Units.coe_map, Units.val_zpow_eq_zpow_val, hq] at h
  rw [ofElement, normalize, map_mul]
  exact congrArg (· * _) h

/-- Value. The normalised value of `1` is `1` at every level. -/
theorem ofElement_one (r : ℕ) : ofElement r 1 = 1 := by
  rw [ofElement, normalize_one, map_one]

/-- Value. The normalised value of `q` is `1` at every level, and not `ζ_r`. -/
theorem ofElement_ofPolynomial_X (r : ℕ) : ofElement r (HabiroRingB.ofPolynomial X) = 1 := by
  rw [ofElement, normalize_ofPolynomial_X, map_one]

/-- Value. For `2q - 1`, with `λ₁ = 2`, the normalised value at `r = 4` is
`i⁻² (2i - 1) = 1 - 2i`. -/
theorem ofElement_four_two_mul_X_sub_one :
    ofElement 4 (HabiroRingB.ofPolynomial (2 * X - 1)) = 1 - 2 * Complex.I := by
  rw [ofElement_eq, coeff_one_taylor_ofPolynomial_one, HabiroRingB.eval_ofPolynomial]
  have h : aeval (1 : ℤ) (derivative (2 * X - 1 : ℤ[X])) = 2 := by simp
  rw [h, root_four, zpow_neg, zpow_ofNat, Complex.I_sq]
  simp [map_ofNat]

end IsModifiedInvariant

/-! ### The relation -/

section Manifold

open IsModifiedInvariant

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {J : HabiroRingB} {r : ℕ} {z : ℂ}

/-- A unified invariant gives a modified invariant at each level `r ≥ 1`. -/
theorem IsUnifiedInvariant.isModifiedInvariant (hJ : IsUnifiedInvariant M o J) (hr : 0 < r) :
    IsModifiedInvariant r M o
      (root r ^ (-PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J)) *
        HabiroRingB.eval (root r) (isOfFinOrder_root r) J) :=
  ⟨hr, J, hJ, (ofElement_eq r J).symm⟩

/-- A modified invariant is `ζ_r ^ (-λ₁) τ_r(M)`: there are an Ohtsuki series of the manifold
and, for every primitive `4r`-th root of unity `A` with `A⁴ = ζ_r`, a value `t` of `τ` of level
`r` with `z = ζ_r ^ (-λ₁) t`, for the coefficient `λ₁` of `q - 1` in the series. -/
theorem IsModifiedInvariant.exists_isOhtsukiSeries_isValue (h : IsModifiedInvariant r M o z) :
    ∃ x, IsOhtsukiSeries M o x ∧ ∀ A : ℂˣ, (A : ℂ) ^ 4 = root r →
      IsPrimitiveRoot (A : ℂ) (4 * r) →
        ∃ t, IsValue r A M o t ∧ z = root r ^ (-PowerSeries.coeff 1 x) * t := by
  obtain ⟨hr, J, hJ, rfl⟩ := h
  refine ⟨_, isOhtsukiSeries_taylor_of_isUnifiedInvariant hJ.1 hJ, fun A hA hprim => ?_⟩
  refine ⟨HabiroRingB.eval (root r) (isOfFinOrder_root r) J, ?_, ofElement_eq r J⟩
  have hord := orderOf_root hr.ne'
  have h := hJ.2 _ (isOfFinOrder_root r) A hA (by rw [hord]; exact hprim)
  rwa [hord] at h

/-- Only integral homology spheres have a modified invariant. -/
theorem IsModifiedInvariant.isIntegralHomologySphere (h : IsModifiedInvariant r M o z) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M := by
  obtain ⟨-, J, hJ, -⟩ := h
  exact hJ.1

/-- There is no modified invariant at the level `0`. -/
theorem not_isModifiedInvariant_zero_level : ¬IsModifiedInvariant 0 M o z :=
  fun h => lt_irrefl 0 h.1

/-- Where `τ` has at most one value at each level and root, the modified invariant is
`ζ_r ^ (-λ₁) τ_r(M)` for the Ohtsuki series `WRT.ohtsukiSeries M o`. -/
theorem IsModifiedInvariant.eq_zpow_mul_of_isValue
    (hV : ∀ (r : ℕ) (A : ℂˣ) (s t : ℂ), IsValue r A M o s → IsValue r A M o t → s = t)
    (h : IsModifiedInvariant r M o z) (A : ℂˣ) (hA : (A : ℂ) ^ 4 = root r)
    (hprim : IsPrimitiveRoot (A : ℂ) (4 * r)) {t : ℂ} (ht : IsValue r A M o t) :
    z = root r ^ (-PowerSeries.coeff 1 (ohtsukiSeries M o)) * t := by
  obtain ⟨x, hx, hz⟩ := h.exists_isOhtsukiSeries_isValue
  obtain ⟨s, hs, hz⟩ := hz A hA hprim
  rw [hz, hx.ohtsukiSeries_eq fun p e A _ _ _ _ t t' => hV (p ^ e) A t t', hV r A s t hs ht]

/-- Where `τ` has at most one value at each level and root, the modified invariant is unique. -/
theorem IsModifiedInvariant.eq
    (hV : ∀ (r : ℕ) (A : ℂˣ) (s t : ℂ), IsValue r A M o s → IsValue r A M o t → s = t)
    {w : ℂ} (h : IsModifiedInvariant r M o z) (h' : IsModifiedInvariant r M o w) : z = w := by
  obtain ⟨-, J, hJ, rfl⟩ := h
  obtain ⟨-, K, hK, rfl⟩ := h'
  rw [hJ.eq hK hV]

/-- A modified invariant lies in the ring `ℤ[ζ_r]`. -/
theorem IsModifiedInvariant.mem_adjoin (h : IsModifiedInvariant r M o z) :
    z ∈ Algebra.adjoin ℤ {root r} := by
  obtain ⟨-, J, -, rfl⟩ := h
  exact HabiroRingB.eval_mem_adjoin _ _

/-- Value. At `r = 1` the modified invariant is `1`. -/
theorem IsModifiedInvariant.eq_one_of_level_one (h : IsModifiedInvariant 1 M o z) : z = 1 := by
  obtain ⟨-, J, hJ, rfl⟩ := h
  have h1 : ∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ), ζ = 1 → HabiroRingB.eval ζ hζ J = 1 := by
    rintro ζ hζ rfl
    exact hJ.eval_one
  rw [ofElement_eq, h1 _ _ root_one, root_one, one_zpow, one_mul]

/-- Value. At `r = 2` the modified invariant is `(-1) ^ λ₁`, that is `1` or `-1`: never `0`. -/
theorem IsModifiedInvariant.eq_one_or_eq_neg_one_of_level_two
    (h : IsModifiedInvariant 2 M o z) : z = 1 ∨ z = -1 := by
  obtain ⟨-, J, hJ, rfl⟩ := h
  have h1 : ∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ), ζ = -1 → HabiroRingB.eval ζ hζ J = 1 := by
    rintro ζ hζ rfl
    exact hJ.eval_neg_one hζ
  rw [ofElement_eq, h1 _ _ root_two, root_two, mul_one]
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd'
    (-PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J)) <;> rw [hk]
  · exact Or.inl (Even.neg_one_zpow ⟨k, by ring⟩)
  · exact Or.inr (Odd.neg_one_zpow ⟨k, rfl⟩)

/-- A modified invariant is carried along orientation-preserving diffeomorphisms. -/
theorem IsModifiedInvariant.of_diffeomorphic {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} (h : IsModifiedInvariant r M o z)
    (hd : o.Diffeomorphic o') : IsModifiedInvariant r M' o' z := by
  obtain ⟨hr, J, hJ, hz⟩ := h
  exact ⟨hr, J, hJ.of_diffeomorphic hd, hz⟩

/-- Non-example. Euclidean space `ℝ³` has no modified invariant. -/
theorem not_isModifiedInvariant_euclidean :
    ¬IsModifiedInvariant r (EuclideanSpace ℝ (Fin 3)) (Manifold.Orientation.euclidean 3) z := by
  rintro ⟨-, J, hJ, -⟩
  exact not_isUnifiedInvariant_euclidean J hJ

/-- Non-example. Real projective 3-space, a rational homology sphere whose first homology group
has order two, has no modified invariant, for any orientation. -/
theorem not_isModifiedInvariant_projectiveSpace
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)) :
    ¬IsModifiedInvariant r (Manifold3.SphereQuotient Quaternion.signSubgroup) o z :=
  fun h => Manifold3.not_isIntegralHomologySphere_projectiveSpace h.isIntegralHomologySphere

/-- Value, with nothing assumed. The number `1` is a modified invariant of the 3-sphere at every
level `r ≥ 1`. -/
theorem isModifiedInvariant_sphere_one (hr : 0 < r) :
    IsModifiedInvariant r (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) 1 :=
  ⟨hr, 1, isUnifiedInvariant_sphere_one, (ofElement_one r).symm⟩

/-- Value. It is the only one if the surgery formula gives `1` on every framed link on which
surgery gives the sphere. -/
theorem isModifiedInvariant_sphere_iff (hr : 0 < r)
    (hV : ∀ (r : ℕ) (A : ℂˣ) (t : ℂ), IsValue r A (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) t → t = 1) :
    IsModifiedInvariant r (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) z ↔ z = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ isModifiedInvariant_sphere_one hr⟩
  obtain ⟨-, J, hJ, rfl⟩ := h
  rw [(isUnifiedInvariant_sphere_iff hV J).1 hJ, ofElement_one]

end Manifold

/-! ### The Poincaré homology sphere -/

section Poincare

open IsModifiedInvariant Diagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {J : HabiroRingB} {z : ℂ}

/-- Integer powers of `ζ₅` depend on the exponent modulo `5` only. -/
theorem IsModifiedInvariant.root_five_zpow_eq_of_modEq {a b : ℤ} (h : a ≡ b [ZMOD 5]) :
    root 5 ^ a = root 5 ^ b := by
  have h0 : root 5 ≠ 0 := (isPrimitiveRoot_root (by norm_num)).ne_zero (by norm_num)
  have h5 : root 5 ^ (5 : ℤ) = 1 := by
    exact_mod_cast (isPrimitiveRoot_root (r := 5) (by norm_num)).pow_eq_one
  obtain ⟨k, hk⟩ := h.dvd
  rw [show b = a + 5 * k by linarith, zpow_add₀ h0, zpow_mul, h5, one_zpow, mul_one]

/-- Where `τ` is single-valued, the Ohtsuki series of a manifold with a modified invariant is
not `0`: its constant coefficient is `1`. -/
theorem IsModifiedInvariant.ohtsukiSeries_ne_zero {r : ℕ}
    (hV : ∀ (r : ℕ) (A : ℂˣ) (s t : ℂ), IsValue r A M o s → IsValue r A M o t → s = t)
    (h : IsModifiedInvariant r M o z) : ohtsukiSeries M o ≠ 0 := fun h0 => by
  obtain ⟨-, J, hJ, -⟩ := h
  have h1 := constantCoeff_ohtsukiSeries_of_isUnifiedInvariant
    (fun p e A _ _ _ _ t t' => hV (p ^ e) A t t') hJ
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- Value. Let `(M, o)` be obtained by surgery on the left-handed trefoil with framing `-1`, as
the Poincaré homology sphere is, and let `τ` be single-valued on it.  Then its modified
invariant at `r = 5` is `ζ² + ζ³ - 1` for `ζ = ζ₅`: the value of level `5` is multiplied by
`ζ ^ (-λ₁) = ζ`, as `λ₁` is congruent to `-6` modulo `5`.  It is not `1`, the value of the
sphere. -/
theorem IsModifiedInvariant.five_of_isSurgeryDiagram_trefoilLeft
    (hV : ∀ (r : ℕ) (A : ℂˣ) (s t : ℂ), IsValue r A M o s → IsValue r A M o t → s = t)
    (h : IsModifiedInvariant 5 M o z) (oD : Example.trefoilLeft.Orientation)
    (hD : IsSurgeryDiagram Example.trefoilLeft oD (fun _ => -1) M o) :
    z = root 5 ^ 2 + root 5 ^ 3 - 1 ∧ z ≠ 1 := by
  have hprim5 := isPrimitiveRoot_root (r := 5) (by norm_num)
  have hpow : root 5 ^ 5 = 1 := hprim5.pow_eq_one
  obtain ⟨A, hA4, hprim⟩ := exists_isPrimitiveRoot_pow_four_eq (isOfFinOrder_root 5)
  rw [orderOf_root (r := 5) (by norm_num)] at hprim
  have hc := (coeff_ohtsukiSeries_of_isSurgeryDiagram_trefoilLeft
    (h.ohtsukiSeries_ne_zero hV) oD hD).2
  have hv := isValue_five_of_isSurgeryDiagram_trefoilLeft oD hD (A := A) hprim
  rw [hA4] at hv
  have hz : z = root 5 ^ 2 + root 5 ^ 3 - 1 := by
    rw [h.eq_zpow_mul_of_isValue hV A hA4 hprim hv,
      root_five_zpow_eq_of_modEq (hc.neg.trans (show (- -6 : ℤ) ≡ 1 [ZMOD 5] by decide)), zpow_one]
    linear_combination (-(1 + root 5)) * hpow
  refine ⟨hz, fun h1 => ?_⟩
  rw [hz] at h1
  have h3 : root 5 ^ 3 * (root 5 ^ 2 - 1) ^ 2 = 0 := by
    linear_combination h1 + (root 5 ^ 2 - 2) * hpow
  have h2 := (mul_eq_zero.1 h3).resolve_left (pow_ne_zero 3 (hprim5.ne_zero (by norm_num)))
  have h4 := (pow_eq_zero_iff two_ne_zero).1 h2
  exact absurd (hprim5.pow_eq_one_iff_dvd 2 |>.1 (sub_eq_zero.1 h4)) (by norm_num)

/-- Value: the opposite orientation.  Surgery on the right-handed trefoil with framing `1` gives
the same, real, number at `r = 5`: the value of level `5` is multiplied by `ζ ^ (-λ₁) = ζ⁴`. -/
theorem IsModifiedInvariant.five_of_isSurgeryDiagram_trefoilRight
    (hV : ∀ (r : ℕ) (A : ℂˣ) (s t : ℂ), IsValue r A M o s → IsValue r A M o t → s = t)
    (h : IsModifiedInvariant 5 M o z) (oD : Example.trefoilRight.Orientation)
    (hD : IsSurgeryDiagram Example.trefoilRight oD (fun _ => 1) M o) :
    z = root 5 ^ 2 + root 5 ^ 3 - 1 := by
  have hpow : root 5 ^ 5 = 1 := (isPrimitiveRoot_root (r := 5) (by norm_num)).pow_eq_one
  obtain ⟨A, hA4, hprim⟩ := exists_isPrimitiveRoot_pow_four_eq (isOfFinOrder_root 5)
  rw [orderOf_root (r := 5) (by norm_num)] at hprim
  have hc := (coeff_ohtsukiSeries_of_isSurgeryDiagram_trefoilRight
    (h.ohtsukiSeries_ne_zero hV) oD hD).2
  have hv := isValue_five_of_isSurgeryDiagram_trefoilRight oD hD (A := A) hprim
  rw [hA4] at hv
  rw [h.eq_zpow_mul_of_isValue hV A hA4 hprim hv,
    root_five_zpow_eq_of_modEq (hc.neg.trans (show (-6 : ℤ) ≡ 4 [ZMOD 5] by decide))]
  have h4 : root 5 ^ (4 : ℤ) = root 5 ^ 4 := by exact_mod_cast rfl
  rw [h4]
  linear_combination
    (root 5 ^ 3 + (root 5 ^ 2 - 1 - root 5 ^ 4) * (root 5 ^ 5 + 1)) * hpow

/-- The divisibility of the source on the example: `z - 1` is a multiple of
`(ζ - 1) (ζ⁶ - 1) (ζ² + 1)` in `ℤ[ζ]` for the number `z = ζ² + ζ³ - 1`, `ζ = ζ₅`. -/
theorem IsModifiedInvariant.five_sub_one :
    ∃ c ∈ Algebra.adjoin ℤ {root 5}, (root 5 ^ 2 + root 5 ^ 3 - 1) - 1 =
      (root 5 - 1) * (root 5 ^ 6 - 1) * (root 5 ^ 2 + 1) * c := by
  have hprim := isPrimitiveRoot_root (r := 5) (by norm_num)
  have hpow : root 5 ^ 5 = 1 := hprim.pow_eq_one
  have hΦ : root 5 ^ 4 + root 5 ^ 3 + root 5 ^ 2 + root 5 + 1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 (hprim.ne_one (by norm_num)))
    linear_combination hpow
  have hmem : root 5 ∈ Algebra.adjoin ℤ {root 5} := Algebra.self_mem_adjoin_singleton ℤ _
  refine ⟨root 5 ^ 3 * (root 5 + 1) ^ 2 * (1 + root 5 ^ 3 + root 5 ^ 4),
    mul_mem (mul_mem (pow_mem hmem 3) (pow_mem (add_mem hmem (one_mem _)) 2))
      (add_mem (add_mem (one_mem _) (pow_mem hmem 3)) (pow_mem hmem 4)), ?_⟩
  linear_combination (-root 5 ^ 14 - root 5 ^ 13 + root 5 ^ 12 + root 5 ^ 11 + root 5 ^ 7 +
    root 5 ^ 6 - root 5 ^ 5 - root 5 ^ 4 - root 5 ^ 3 + root 5 ^ 2 + 2 * root 5 - 2) * hΦ

/-- Example: the Poincaré homology sphere, built.  There is an oriented integral homology sphere
of which the standard diagram of the left-handed trefoil, framed by `-1`, is a surgery diagram,
and wherever `τ` is single-valued on it every modified invariant of level `5` is
`ζ² + ζ³ - 1`, which is not the value `1` of the 3-sphere. -/
theorem exists_isIntegralHomologySphere_isModifiedInvariant_five :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
        IsSurgeryDiagram Example.trefoilLeft Example.trefoilLeftOrientation (fun _ => -1) M o ∧
        ∀ z, (∀ (r : ℕ) (A : ℂˣ) (s t : ℂ), IsValue r A M o s → IsValue r A M o t → s = t) →
          IsModifiedInvariant 5 M o z → z = root 5 ^ 2 + root 5 ^ 3 - 1 ∧ z ≠ 1 := by
  obtain ⟨M, i₁, i₂, i₃, o, -, hD, hM⟩ := PoincareSphere.exists_isSurgeryDiagram_trefoilLeft
  exact ⟨M, i₁, i₂, i₃, o, hM, hD, fun z hV h => h.five_of_isSurgeryDiagram_trefoilLeft hV _ hD⟩

/-- Non-example, built.  Surgery on the left-handed trefoil with framing `0` gives a closed
oriented 3-manifold without a modified invariant. -/
theorem exists_isSurgery_forall_not_isModifiedInvariant :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      Kirby.IsSurgery (⟨Knot.leftTrefoil.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o ∧
        ∀ (r : ℕ) (z : ℂ), ¬IsModifiedInvariant r M o z := by
  obtain ⟨M, i₁, i₂, i₃, o, -, hs, hiff⟩ :=
    Kirby.exists_isSurgery_isIntegralHomologySphere_iff ⟨Knot.leftTrefoil.toSphere, fun _ => 0⟩
  have hM : ¬Manifold3.IsIntegralHomologySphere (𝓡 3) M := fun h => by simpa using hiff.1 h
  exact ⟨M, i₁, i₂, i₃, o, hs, fun r z h => hM h.isIntegralHomologySphere⟩

end Poincare

end WRT

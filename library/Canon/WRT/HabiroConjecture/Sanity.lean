/-
Tests of Habiro's conjecture on the modified invariant at `r = 8`.
-/
import Canon.WRT.HabiroConjecture
import Canon.WRT.ModifiedInvariant.Sanity
import Canon.WRT.Witnesses.PoincareSphere
import Canon.Lemmas.HomologySphere.ThreeSphere
import Canon.Lemmas.WRT.SqrtTwo

/-!
# Tests of `WRT.HabiroConjectureFor`

* The congruence: `1`, `5`, `-3`, `1 ± 2√2` satisfy it and `0`, `3`, `1 + √2`, `3 + 2i` do not;
  it is closed under products, forces a real number, and is sharper than Proposition 12.23.
* At `r = 8` the normalised elements of `1` and `q` satisfy it and that of `2q² + 3` does not.
* The conjecture is the congruence for every modified invariant of level `8`, equivalently the
  membership in the submodule of the source; it makes `τ̃₈` real and `τ₈` real or imaginary, and
  it says nothing of `ℝ³`, real projective space and other manifolds without a unified invariant.
-/

namespace WRT

open scoped Manifold ContDiff

namespace HabiroConjectureFor

/-- Example. The number `1`, the value of the 3-sphere, is congruent to `1`. -/
theorem isCongruent_one : IsCongruent 1 :=
  ⟨0, 0, by simp⟩

/-- Example. The number `5 = 1 + 4` is congruent to `1`. -/
theorem isCongruent_five : IsCongruent 5 :=
  ⟨1, 0, by norm_num⟩

/-- Example. The number `-3 = 1 - 4` is congruent to `1`: the integer `a` may be negative. -/
theorem isCongruent_neg_three : IsCongruent (-3) :=
  ⟨-1, 0, by norm_num⟩

/-- Example. The number `1 + 2√2` is congruent to `1`. -/
theorem isCongruent_one_add_two_mul_sqrt_two : IsCongruent (1 + 2 * (√2 : ℝ)) :=
  ⟨0, 1, by simp⟩

/-- Example. The number `1 - 2√2` is congruent to `1`: the integer `b` may be negative. -/
theorem isCongruent_one_sub_two_mul_sqrt_two : IsCongruent (1 - 2 * (√2 : ℝ)) :=
  ⟨0, -1, by push_cast; ring⟩

/-- The integers `a` and `b` are determined by a number `1 + 4a + 2√2 b` congruent to `1`: the
subgroup `4ℤ + 2√2 ℤ` of `ℂ` is free on `4` and `2√2`. -/
theorem IsCongruent.existsUnique {t : ℂ} (h : IsCongruent t) :
    ∃! p : ℤ × ℤ, t - 1 = 4 * p.1 + 2 * (√2 : ℝ) * p.2 := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨(a, b), h, ?_⟩
  rintro ⟨a', b'⟩ h'
  have h0 : ((4 * (a' - a) : ℤ) : ℂ) + ((2 * (b' - b) : ℤ) : ℂ) * (√2 : ℝ) = 0 := by
    push_cast
    linear_combination h - h'
  obtain ⟨h1, h2⟩ := Complex.intCast_add_mul_sqrt_two_eq_zero h0
  exact Prod.ext (by omega) (by omega)

/-- Non-example. The number `0`, the value of a manifold without an element `J_M`, is not
congruent to `1`. -/
theorem not_isCongruent_zero : ¬ IsCongruent 0 := by
  rintro ⟨a, b, h⟩
  have h' : ((4 * a + 1 : ℤ) : ℂ) + ((2 * b : ℤ) : ℂ) * (√2 : ℝ) = 0 := by
    push_cast
    linear_combination -h
  have h1 := (Complex.intCast_add_mul_sqrt_two_eq_zero h').1
  omega

/-- Non-example. The number `3 = 1 + 2` is not congruent to `1`: the rational integers in
`4ℤ + 2√2 ℤ` are the multiples of `4`. -/
theorem not_isCongruent_three : ¬ IsCongruent 3 := by
  rintro ⟨a, b, h⟩
  have h' : ((4 * a - 2 : ℤ) : ℂ) + ((2 * b : ℤ) : ℂ) * (√2 : ℝ) = 0 := by
    push_cast
    linear_combination -h
  have h1 := (Complex.intCast_add_mul_sqrt_two_eq_zero h').1
  omega

/-- Non-example. The number `1 + √2` is not congruent to `1`: the coefficient of `√2` has to be
even. -/
theorem not_isCongruent_one_add_sqrt_two : ¬ IsCongruent (1 + (√2 : ℝ)) := by
  rintro ⟨a, b, h⟩
  have h' : ((4 * a : ℤ) : ℂ) + ((2 * b - 1 : ℤ) : ℂ) * (√2 : ℝ) = 0 := by
    push_cast
    linear_combination -h
  have h2 := (Complex.intCast_add_mul_sqrt_two_eq_zero h').2
  omega

/-- A number congruent to `1` is real. -/
theorem IsCongruent.im_eq_zero {t : ℂ} (h : IsCongruent t) : t.im = 0 := by
  obtain ⟨a, b, h⟩ := h
  have h' := congrArg Complex.im h
  simpa using h'

/-- Non-example. The number `3 + 2i` is not congruent to `1`: it is not real. -/
theorem not_isCongruent_three_add_two_mul_I : ¬ IsCongruent (3 + 2 * Complex.I) := fun h => by
  simpa using h.im_eq_zero

/-- If `i ^ λ t` is congruent to `1` for an integer `λ`, then the number `t` is real or purely
imaginary. -/
theorem IsCongruent.im_eq_zero_or_re_eq_zero {t : ℂ} {l : ℤ}
    (h : IsCongruent (Complex.I ^ l * t)) : t.im = 0 ∨ t.re = 0 := by
  have him := h.im_eq_zero
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' l
  · left
    rw [zpow_mul, zpow_ofNat, Complex.I_sq] at him
    rcases Int.even_or_odd k with hk | hk <;> rw [hk.neg_one_zpow] at him <;> simpa using him
  · right
    rw [zpow_add₀ Complex.I_ne_zero, zpow_mul, zpow_ofNat, Complex.I_sq, zpow_one] at him
    rcases Int.even_or_odd k with hk | hk <;> rw [hk.neg_one_zpow] at him <;> simpa using him

/-- The numbers congruent to `1` are closed under multiplication, as the multiplicativity of the
invariant under connected sums requires: `(4a + 2√2 b) (4c + 2√2 d)` is
`4 (4ac + 2bd) + 2√2 (4ad + 4bc)`. -/
theorem IsCongruent.mul {s t : ℂ} (hs : IsCongruent s) (ht : IsCongruent t) :
    IsCongruent (s * t) := by
  obtain ⟨a, b, hs⟩ := hs
  obtain ⟨c, d, ht⟩ := ht
  have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨a + c + 4 * a * c + 2 * b * d, b + d + 4 * a * d + 4 * b * c, ?_⟩
  rw [show s = 1 + (4 * a + 2 * (√2 : ℝ) * b) by linear_combination hs,
    show t = 1 + (4 * c + 2 * (√2 : ℝ) * d) by linear_combination ht]
  push_cast
  linear_combination (4 * (b : ℂ) * d) * h2

/-- The congruence in the words of the source: `t - 1` belongs to the `ℤ`-submodule of `ℂ`
generated by `4` and `2√2`. -/
theorem isCongruent_iff_mem_span (t : ℂ) :
    IsCongruent t ↔ t - 1 ∈ Submodule.span ℤ {(4 : ℂ), 2 * ((√2 : ℝ) : ℂ)} := by
  rw [Submodule.mem_span_pair]
  refine exists₂_congr fun a b => ?_
  rw [zsmul_eq_mul, zsmul_eq_mul]
  constructor <;> intro h <;> linear_combination -h

end HabiroConjectureFor

/-! ### The root of unity `ζ₈` -/

namespace IsModifiedInvariant

/-- Value. The root of unity `ζ₈ = exp (2 π i / 8)` is `(1 + i) / √2`. -/
theorem root_eight : root 8 = (1 + Complex.I) / (√2 : ℝ) := by
  have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := fun h => by simp [h] at h2
  rw [root, show (2 * Real.pi * Complex.I / (8 : ℕ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four, eq_div_iff h0]
  push_cast
  linear_combination ((1 + Complex.I) / 2) * h2

/-- Value. The square of `ζ₈` is the imaginary unit `i`. -/
theorem root_eight_sq : root 8 ^ 2 = Complex.I := by
  rw [← root_four, root, root, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Value. The number `√2` is `ζ₈ - ζ₈³ = ζ₈ + ζ₈⁻¹`, an element of `ℤ[ζ₈]`. -/
theorem sqrt_two_eq : ((√2 : ℝ) : ℂ) = root 8 - root 8 ^ 3 := by
  have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := fun h => by simp [h] at h2
  rw [show root 8 ^ 3 = root 8 ^ 2 * root 8 by ring, root_eight_sq, root_eight,
    ← sub_eq_zero]
  field_simp
  linear_combination h2 + Complex.I_sq

/-- The factor of the source at `r = 8`: `ζ₈ ^ (-6λ) = i ^ λ` for every integer `λ`. -/
theorem root_eight_zpow (l : ℤ) : root 8 ^ (-(6 * l)) = Complex.I ^ l := by
  have hprim := isPrimitiveRoot_root (r := 8) (by norm_num)
  have h6 : root 8 ^ (-6 : ℤ) = Complex.I := by
    rw [show (-6 : ℤ) = 2 - 8 by norm_num, zpow_sub₀ (hprim.ne_zero (by norm_num)), zpow_ofNat,
      zpow_ofNat, hprim.pow_eq_one, div_one, root_eight_sq]
  rw [show -(6 * l) = -6 * l by ring, zpow_mul, h6]

end IsModifiedInvariant

/-! ### The congruence and the ring `ℤ[ζ₈]` -/

namespace HabiroConjectureFor

open IsModifiedInvariant

/-- A number `t` congruent to `1` has `t - 1` a multiple of `2 (ζ₈ - 1)` in `ℤ[ζ₈]`, the
divisibility of Proposition 12.23 of the source: `4 = -2 (ζ₈ - 1) (ζ₈³ + ζ₈² + ζ₈ + 1)` and
`2√2 = -2 (ζ₈ - 1) ζ₈ (ζ₈ + 1)`. -/
theorem IsCongruent.exists_mem_adjoin {t : ℂ} (h : IsCongruent t) :
    ∃ c ∈ Algebra.adjoin ℤ {root 8}, t - 1 = 2 * (root 8 - 1) * c := by
  obtain ⟨a, b, h⟩ := h
  have hmem : root 8 ∈ Algebra.adjoin ℤ {root 8} := Algebra.self_mem_adjoin_singleton ℤ _
  have h4 : root 8 ^ 4 = -1 := by
    rw [show root 8 ^ 4 = (root 8 ^ 2) ^ 2 by ring, root_eight_sq, Complex.I_sq]
  refine ⟨-(a * (root 8 ^ 3 + root 8 ^ 2 + root 8 + 1)) - b * (root 8 * (root 8 + 1)),
    sub_mem (neg_mem (mul_mem (intCast_mem _ a) (add_mem (add_mem (add_mem (pow_mem hmem 3)
      (pow_mem hmem 2)) hmem) (one_mem _))))
      (mul_mem (intCast_mem _ b) (mul_mem hmem (add_mem hmem (one_mem _)))), ?_⟩
  linear_combination h + (2 * (b : ℂ)) * sqrt_two_eq + (2 * (a : ℂ)) * h4

/-- The congruence is sharper than that divisibility: `(3 + 2i) - 1` is a multiple of
`2 (ζ₈ - 1)` in `ℤ[ζ₈]`, and `3 + 2i` is not congruent to `1`. -/
theorem exists_mem_adjoin_and_not_isCongruent :
    ∃ t : ℂ, (∃ c ∈ Algebra.adjoin ℤ {root 8}, t - 1 = 2 * (root 8 - 1) * c) ∧
      ¬ IsCongruent t := by
  have hmem : root 8 ∈ Algebra.adjoin ℤ {root 8} := Algebra.self_mem_adjoin_singleton ℤ _
  have h4 : root 8 ^ 4 = -1 := by
    rw [show root 8 ^ 4 = (root 8 ^ 2) ^ 2 by ring, root_eight_sq, Complex.I_sq]
  refine ⟨3 + 2 * Complex.I, ⟨-(root 8 ^ 2 * (root 8 + 1)),
    neg_mem (mul_mem (pow_mem hmem 2) (add_mem hmem (one_mem _))), ?_⟩,
    not_isCongruent_three_add_two_mul_I⟩
  rw [← root_eight_sq]
  linear_combination (2 : ℂ) * h4

/-- The congruence at `r = 8` for an element with `λ₁ = 6λ` is that of the number
`(√-1) ^ λ ev_{ζ₈}(J)` of the source. -/
theorem holdsAt_iff_of_coeff_one {J : HabiroRingB} {l : ℤ}
    (hl : PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) = 6 * l) :
    HoldsAt J ↔ IsCongruent (Complex.I ^ l * HabiroRingB.eval (root 8) (isOfFinOrder_root 8) J) := by
  rw [HoldsAt, ofElement_eq, hl, root_eight_zpow]

/-- Example. The congruence holds for `1` and for `q`, whose normalised element is `1`. -/
theorem holdsAt_one_and_X :
    HoldsAt 1 ∧ HoldsAt (HabiroRingB.ofPolynomial Polynomial.X) := by
  rw [HoldsAt, HoldsAt, ofElement_one, ofElement_ofPolynomial_X]
  exact ⟨isCongruent_one, isCongruent_one⟩

/-- Non-example. For `2q² + 3`, with `λ₁ = 4`, the number at `ζ₈` is `-3 - 2i`, which is not
real, so the congruence fails; at `ζ₄` the number would be `1`. -/
theorem not_holdsAt_two_mul_X_sq_add_three :
    ¬ HoldsAt (HabiroRingB.ofPolynomial (2 * Polynomial.X ^ 2 + 3)) ∧
      ofElement 4 (HabiroRingB.ofPolynomial (2 * Polynomial.X ^ 2 + 3)) = 1 := by
  have hc : PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one
      (HabiroRingB.ofPolynomial (2 * Polynomial.X ^ 2 + 3))) = 4 := by
    rw [coeff_one_taylor_ofPolynomial_one]
    simp [map_ofNat]
  refine ⟨fun h => ?_, ?_⟩
  · have him := IsCongruent.im_eq_zero h
    rw [ofElement_eq, HabiroRingB.eval_ofPolynomial, hc, zpow_neg, zpow_ofNat,
      show root 8 ^ 4 = (root 8 ^ 2) ^ 2 by ring, root_eight_sq, Complex.I_sq] at him
    simp [map_ofNat, root_eight_sq] at him
  · rw [ofElement_eq, HabiroRingB.eval_ofPolynomial, hc, zpow_neg, zpow_ofNat, root_four,
      Complex.I_pow_four]
    simp [map_ofNat, Complex.I_sq]
    norm_num

end HabiroConjectureFor

/-! ### The conjecture -/

section Conjecture

open IsModifiedInvariant HabiroConjectureFor

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {J : HabiroRingB} {z : ℂ}

/-- The conjecture in the words of the source: for every integral homology sphere `M`, with any
orientation, `τ̃₈(M) - 1` belongs to the `ℤ`-submodule of `ℂ` generated by `4` and `2√2`. -/
theorem forall_habiroConjectureFor_iff_forall_mem_span :
    (∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M), HabiroConjectureFor M o) ↔
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (z : ℂ),
        Manifold3.IsIntegralHomologySphere (𝓡 3) M → IsModifiedInvariant 8 M o z →
          z - 1 ∈ Submodule.span ℤ {(4 : ℂ), 2 * ((√2 : ℝ) : ℂ)} := by
  constructor
  · intro h M _ _ _ o z _ hz
    obtain ⟨-, J, hJ, rfl⟩ := hz
    exact (HabiroConjectureFor.isCongruent_iff_mem_span _).1 (h M o J hJ)
  · intro h M _ _ _ o J hJ
    exact (HabiroConjectureFor.isCongruent_iff_mem_span _).2
      (h M o _ hJ.1 ⟨by norm_num, J, hJ, rfl⟩)

/-- The conjecture gives the congruence of every modified invariant of level `8`. -/
theorem HabiroConjectureFor.isCongruent (h : HabiroConjectureFor M o)
    (hz : IsModifiedInvariant 8 M o z) : IsCongruent z := by
  obtain ⟨-, J, hJ, rfl⟩ := hz
  exact h J hJ

/-- The first consequence that the source draws: the modified invariant at `r = 8` is real. -/
theorem HabiroConjectureFor.im_eq_zero (h : HabiroConjectureFor M o)
    (hz : IsModifiedInvariant 8 M o z) : z.im = 0 :=
  (h.isCongruent hz).im_eq_zero

/-- The second consequence that the source draws: if `λ₁ = 6λ`, the value
`τ₈(M) = ev_{ζ₈}(J)` is real or purely imaginary. -/
theorem HabiroConjectureFor.im_eq_zero_or_re_eq_zero (h : HabiroConjectureFor M o)
    (hJ : IsUnifiedInvariant M o J) {l : ℤ}
    (hl : PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) = 6 * l) :
    (HabiroRingB.eval (root 8) (isOfFinOrder_root 8) J).im = 0 ∨
      (HabiroRingB.eval (root 8) (isOfFinOrder_root 8) J).re = 0 :=
  IsCongruent.im_eq_zero_or_re_eq_zero (l := l) ((holdsAt_iff_of_coeff_one hl).1 (h J hJ))

/-- The conjecture is stronger than Proposition 12.23 of the source: it makes `τ̃₈(M) - 1` a
multiple of `2 (ζ₈ - 1)` in `ℤ[ζ₈]`. -/
theorem HabiroConjectureFor.exists_mem_adjoin (h : HabiroConjectureFor M o)
    (hz : IsModifiedInvariant 8 M o z) :
    ∃ c ∈ Algebra.adjoin ℤ {root 8}, z - 1 = 2 * (root 8 - 1) * c :=
  (h.isCongruent hz).exists_mem_adjoin

/-- A consequence: no element like `2q² + 3` is the unified invariant of a manifold. -/
theorem HabiroConjectureFor.not_isUnifiedInvariant (h : HabiroConjectureFor M o) :
    ¬ IsUnifiedInvariant M o (HabiroRingB.ofPolynomial (2 * Polynomial.X ^ 2 + 3)) :=
  fun hJ => not_holdsAt_two_mul_X_sq_add_three.1 (h _ hJ)

/-- Example. The known invariant `1` of the 3-sphere satisfies the congruence of the conjecture,
with nothing assumed. -/
theorem exists_isModifiedInvariant_sphere_isCongruent :
    ∃ z, IsModifiedInvariant 8 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) z ∧ IsCongruent z :=
  ⟨1, isModifiedInvariant_sphere_one (by norm_num), isCongruent_one⟩

/-- The conjecture asserts nothing of real projective 3-space, a rational homology sphere, for
either orientation. -/
theorem habiroConjectureFor_projectiveSpace
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)) :
    HabiroConjectureFor (Manifold3.SphereQuotient Quaternion.signSubgroup) o :=
  fun _ h => absurd h.1 Manifold3.not_isIntegralHomologySphere_projectiveSpace

/-- The conjecture asserts nothing of Euclidean space `ℝ³`. -/
theorem habiroConjectureFor_euclidean :
    HabiroConjectureFor (EuclideanSpace ℝ (Fin 3)) (Manifold.Orientation.euclidean 3) :=
  fun J h => absurd h (not_isUnifiedInvariant_euclidean J)

/-- Example. The conjecture holds for the 3-sphere if the surgery formula gives `1` on every
framed link on which surgery gives the sphere: the modified invariant is then `1`. -/
theorem habiroConjectureFor_sphere
    (hV : ∀ (r : ℕ) (A : ℂˣ) (t : ℂ), IsValue r A (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) t → t = 1) :
    HabiroConjectureFor (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) := fun J hJ => by
  rw [(isUnifiedInvariant_sphere_iff hV J).1 hJ]
  exact holdsAt_one_and_X.1

end Conjecture

end WRT

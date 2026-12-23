import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.CyclotomicRing
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.CoreSubalgebra
import Canon.Other.Proofs.QuantumInvariant.HabiroRing

/-!
# Square roots of the scaling factors of the integral core subalgebra

Chosen square roots of `1 - q ^ N` give multiplicative square roots `√(q_i; q_i)_m` of the factors
`(q; q)_n` by which the De Concini–Procesi lattice is scaled inside Lusztig's one. The choices
differ by signs only, which are units of the ring.

## Main definitions

* `Canon.FormalQuantumGroup.sqrtOneSubQPow`, `qFactorialRoot`: the square roots.
* `Canon.FormalQuantumGroup.pbwScale`, `pbwScaleRoot`: the factor of a PBW index and its root.

## Main results

* `Canon.FormalQuantumGroup.pbwScaleRoot_sq`, `exists_unit_pbwScaleRoot`: the root squares to the
  factor and is a unit times the power of `√ℏ` by which the core subalgebra is scaled.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

/-- A square root of `1 - q ^ N` in the ring, with `q = exp t²`; it is `0` for `N = 0`. -/
def sqrtOneSubQPow (N : ℕ) : PowerSeries ℂ :=
  if hN : N = 0 then 0 else (exists_sq_eq_one_sub_qPow hN).choose

/-- The chosen square roots lie in the ring. -/
theorem sqrtOneSubQPow_mem (N : ℕ) : sqrtOneSubQPow N ∈ rootCyclotomicRing := by
  rw [sqrtOneSubQPow]
  split_ifs with hN
  · exact zero_mem _
  · exact (exists_sq_eq_one_sub_qPow hN).choose_spec.1

/-- The defining property. -/
theorem sqrtOneSubQPow_sq (N : ℕ) :
    sqrtOneSubQPow N ^ 2 = parameterHom (1 - T (2 * N : ℤ)) := by
  rw [sqrtOneSubQPow]
  split_ifs with hN
  · simp [hN]
  · exact (exists_sq_eq_one_sub_qPow hN).choose_spec.2.2.2

/-- For `N ≠ 0` the square root is `t` times a unit. -/
theorem exists_unit_sqrtOneSubQPow {N : ℕ} (hN : N ≠ 0) :
    ∃ u : (PowerSeries ℂ)ˣ, sqrtOneSubQPow N = (PowerSeries.X : PowerSeries ℂ) * ↑u := by
  obtain ⟨-, h0, h1, -⟩ := (exists_sq_eq_one_sub_qPow hN).choose_spec
  rw [sqrtOneSubQPow, dif_neg hN]
  obtain ⟨w, hw⟩ := PowerSeries.X_dvd_iff.2 h0
  have hu : IsUnit w := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hw, PowerSeries.coeff_succ_X_mul] at h1
    exact h1
  exact ⟨hu.unit, hw⟩

/-- The square root of `(q ^ d; q ^ d)_m`. -/
def qFactorialRoot (d m : ℕ) : PowerSeries ℂ :=
  ∏ j ∈ Finset.range m, sqrtOneSubQPow (d * (j + 1))

/-- The square roots of the `q`-factorials lie in the ring. -/
theorem qFactorialRoot_mem (d m : ℕ) : qFactorialRoot d m ∈ rootCyclotomicRing :=
  prod_mem fun _ _ ↦ sqrtOneSubQPow_mem _

/-- The square is the `q`-Pochhammer symbol at `q ^ d = v ^ (2d)`. -/
theorem qFactorialRoot_sq (d m : ℕ) :
    qFactorialRoot d m ^ 2 = parameterHom (qPochhammer (T (2 * d : ℤ)) m) := by
  simp only [qFactorialRoot, qPochhammer, ← Finset.prod_pow, sqrtOneSubQPow_sq, map_prod,
    LaurentPolynomial.T_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 3
  push_cast
  ring

/-- The square root is a unit times `t ^ m`. -/
theorem exists_unit_qFactorialRoot {d : ℕ} (hd : d ≠ 0) (m : ℕ) :
    ∃ u : (PowerSeries ℂ)ˣ, qFactorialRoot d m = (PowerSeries.X : PowerSeries ℂ) ^ m * ↑u := by
  choose u hu using fun j : ℕ ↦ exists_unit_sqrtOneSubQPow (mul_ne_zero hd (Nat.succ_ne_zero j))
  exact ⟨∏ j ∈ Finset.range m, u j, by
    simp [qFactorialRoot, hu, Finset.prod_mul_distrib]⟩

variable {I : Type*} [Fintype I] (D : CartanDatum I) {w : List I}

/-- The factor `(q; q)_n` of an index of a PBW monomial of a word. -/
def pbwScale (J : PBWIndex w) : ℤ[T;T⁻¹] :=
  (∏ r, qPochhammer (T (2 * D.d (w.get r) : ℤ)) (J.1 r)) *
    (∏ i, qPochhammer (T (2 * D.d i : ℤ)) (J.2.1 i)) *
    ∏ r, qPochhammer (T (2 * D.d (w.get r) : ℤ)) (J.2.2 r)

/-- Its chosen square root. -/
def pbwScaleRoot (J : PBWIndex w) : PowerSeries ℂ :=
  (∏ r, qFactorialRoot (D.d (w.get r)) (J.1 r)) * (∏ i, qFactorialRoot (D.d i) (J.2.1 i)) *
    ∏ r, qFactorialRoot (D.d (w.get r)) (J.2.2 r)

/-- The root lies in the ring. -/
theorem pbwScaleRoot_mem (J : PBWIndex w) : pbwScaleRoot D J ∈ rootCyclotomicRing :=
  mul_mem (mul_mem (prod_mem fun _ _ ↦ qFactorialRoot_mem _ _)
    (prod_mem fun _ _ ↦ qFactorialRoot_mem _ _)) (prod_mem fun _ _ ↦ qFactorialRoot_mem _ _)

/-- The root squares to the factor. -/
theorem pbwScaleRoot_sq (J : PBWIndex w) :
    pbwScaleRoot D J ^ 2 = parameterHom (pbwScale D J) := by
  simp only [pbwScale, pbwScaleRoot, mul_pow, ← Finset.prod_pow, qFactorialRoot_sq, map_mul,
    map_prod]

/-- The root is a unit times the scaling `t ^ ‖J‖` of the core subalgebra. -/
theorem exists_unit_pbwScaleRoot (J : PBWIndex w) :
    ∃ u : (PowerSeries ℂ)ˣ,
      pbwScaleRoot D J = (PowerSeries.X : PowerSeries ℂ) ^ J.degree * ↑u := by
  choose a ha using fun r ↦ exists_unit_qFactorialRoot (D.d_pos (w.get r)).ne' (J.1 r)
  choose b hb using fun i ↦ exists_unit_qFactorialRoot (D.d_pos i).ne' (J.2.1 i)
  choose c hc using fun r ↦ exists_unit_qFactorialRoot (D.d_pos (w.get r)).ne' (J.2.2 r)
  refine ⟨(∏ r, a r) * (∏ i, b i) * ∏ r, c r, ?_⟩
  simp only [pbwScaleRoot, ha, hb, hc, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    PBWIndex.degree, Units.val_mul, Units.coe_prod, pow_add]
  ring

/-- The factor is not zero. -/
theorem pbwScale_ne_zero (J : PBWIndex w) : pbwScale D J ≠ 0 := fun h ↦ by
  obtain ⟨u, hu⟩ := exists_unit_pbwScaleRoot D J
  have h0 := pbwScaleRoot_sq D J
  rw [h, map_zero, sq_eq_zero_iff, hu] at h0
  exact mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) u.ne_zero h0

end Canon.FormalQuantumGroup

end

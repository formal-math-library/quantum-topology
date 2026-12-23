import Canon.Lemmas.TwistKnots.TwistVector
import Canon.Lemmas.VolumeConjecture.QuantumFactorial

/-!
# The positive weight of an ideal tetrahedron at a root of unity

Let `{k}!` be the product of `2 sin (π j / N)` over `1 ≤ j ≤ k`.  For integers
`a + b + c = N - 1` the weight
`N / ({a}! {b}! {c}!)` is positive, and it grows like the exponential of `N / π` times
the volume of the ideal tetrahedron with the angles `π a / N`, `π b / N` and `π c / N`.

## Main definition

* `KashaevVolumeConjecture.tetrahedronWeight`: the weight.

## Main results

* `KashaevVolumeConjecture.tetrahedronWeight_pos`: it is positive.
* `KashaevVolumeConjecture.eventually_abs_log_tetrahedronWeight_sub_le`: its growth, uniformly in
  the angles.
-/

noncomputable section

open Filter Finset
open scoped Real
open KashaevVolumeConjecture.TwistKnots (sineProduct)

namespace KashaevVolumeConjecture

/-- The weight `N / ({a}! {b}! {c}!)` of a tetrahedron. -/
def tetrahedronWeight (N a b c : ℕ) : ℝ :=
  N / (sineProduct N a * sineProduct N b * sineProduct N c)

/-- The products of sines are positive below `N`. -/
theorem sineProduct_pos {N k : ℕ} (hk : k < N) : 0 < sineProduct N k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast k.zero_le.trans_lt hk
  refine prod_pos fun j hj => mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  rw [div_lt_iff₀ hN]
  have : (j : ℝ) + 1 < N := by exact_mod_cast (by have := mem_range.1 hj; omega : j + 1 < N)
  exact mul_lt_mul_of_pos_left this Real.pi_pos

/-- The logarithm of a product of sines. -/
theorem log_sineProduct {N k : ℕ} (hk : k < N) :
    Real.log (sineProduct N k) = VolumeConjecture.logSinFactorial N k := by
  rw [← abs_of_pos (sineProduct_pos hk), sineProduct, abs_prod,
    Real.log_prod fun j hj => ?_, VolumeConjecture.logSinFactorial]
  · refine sum_congr rfl fun j _ => ?_
    rw [mul_div_right_comm, mul_comm (π / N)]
  · have h := (sineProduct_pos (k := j + 1) (N := N) (by have := mem_range.1 hj; omega)).ne'
    rw [sineProduct, prod_range_succ] at h
    exact abs_ne_zero.2 (right_ne_zero_of_mul h)

variable {N a b c : ℕ}

/-- The weight of a tetrahedron is positive. -/
theorem tetrahedronWeight_pos (h : a + b + c < N) : 0 < tetrahedronWeight N a b c :=
  div_pos (by exact_mod_cast (by omega : 0 < N)) (mul_pos (mul_pos (sineProduct_pos (by omega))
    (sineProduct_pos (by omega))) (sineProduct_pos (by omega)))

/-- The logarithm of the weight of a tetrahedron. -/
theorem log_tetrahedronWeight (h : a + b + c < N) : Real.log (tetrahedronWeight N a b c) =
    Real.log N - (VolumeConjecture.logSinFactorial N a + VolumeConjecture.logSinFactorial N b +
      VolumeConjecture.logSinFactorial N c) := by
  have h1 := (sineProduct_pos (N := N) (k := a) (by omega)).ne'
  have h2 := (sineProduct_pos (N := N) (k := b) (by omega)).ne'
  have h3 := (sineProduct_pos (N := N) (k := c) (by omega)).ne'
  rw [tetrahedronWeight, Real.log_div (by exact_mod_cast (by omega : N ≠ 0))
    (mul_ne_zero (mul_ne_zero h1 h2) h3), Real.log_mul (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2,
    log_sineProduct (by omega), log_sineProduct (by omega), log_sineProduct (by omega)]

/-- **The weight grows like the volume of the tetrahedron**, uniformly in the angles. -/
theorem eventually_abs_log_tetrahedronWeight_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a b c, a + b + c < N →
      |π / N * Real.log (tetrahedronWeight N a b c) - (Hyperbolic.lobachevsky (a * (π / N)) +
        Hyperbolic.lobachevsky (b * (π / N)) + Hyperbolic.lobachevsky (c * (π / N)))| ≤ ε := by
  have hlog : Tendsto (fun N : ℕ => π * (Real.log N / N)) atTop (nhds 0) := by
    have h := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop).const_mul π
    simpa using h
  filter_upwards [
    VolumeConjecture.eventually_abs_logSinFactorial_sub_le (ε := ε / 4) (by positivity),
    (tendsto_order.1 hlog).2 (ε / 4) (by positivity), eventually_ge_atTop 1] with N h1 h2 hN a b c h
  have ha := h1 a (by omega)
  have hb := h1 b (by omega)
  have hc := h1 c (by omega)
  have h0 : 0 ≤ π * (Real.log N / N) :=
    mul_nonneg Real.pi_pos.le (div_nonneg (Real.log_natCast_nonneg N) N.cast_nonneg)
  rw [log_tetrahedronWeight h]
  have he : π / N * Real.log N = π * (Real.log N / N) := by ring
  rw [mul_sub, he, mul_add, mul_add]
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]

end KashaevVolumeConjecture

end

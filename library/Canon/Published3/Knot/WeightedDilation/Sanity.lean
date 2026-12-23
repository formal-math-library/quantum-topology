/-
Tests for weighted dilations.
-/
import Canon.Published3.Knot.MilnorMap
import Canon.Published3.Knot.WeightedDilation
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Tests for `Published3.weightedDilation`

The dilations with given weights form an action of the multiplicative monoid of complex numbers,
which is the usual multiplication when all weights are `1`.  A weighted homogeneous polynomial of
weight `m` is multiplied by `c ^ m`.  So the dilations with weights `(m, n)` preserve the curve
`z₁ⁿ = z₂ᵐ`, and those by numbers of the unit circle preserve the torus knot in the sphere; there
the fixed points are as in the source.  When all weights are positive, every nonzero point is moved
to the unit sphere by exactly one positive real number.
-/

namespace Published3.WeightedDilationSanity

open MvPolynomial

variable {n : ℕ}

/-- Value. The dilation by `2` with the weights `2`, `3` sends `(1, i)` to `(4, 8i)`. -/
theorem weightedDilation_two_three :
    weightedDilation ![2, 3] 2 ![1, Complex.I] = ![4, 8 * Complex.I] := by
  ext i
  fin_cases i <;> norm_num [weightedDilation]

/-- Property. The number `1` acts as the identity, and a product as the composite. -/
theorem weightedDilation_one_mul (w : Fin n → ℕ) (a b : ℂ) (z : Fin n → ℂ) :
    weightedDilation w 1 z = z ∧
      weightedDilation w (a * b) z = weightedDilation w a (weightedDilation w b z) := by
  constructor <;> ext i <;> simp [weightedDilation, mul_pow, mul_assoc]

/-- Special case. With all weights `1` it is the multiplication by `c`. -/
theorem weightedDilation_const_one (c : ℂ) (z : Fin n → ℂ) :
    weightedDilation (fun _ => 1) c z = c • z := by
  ext i
  simp [weightedDilation]

/-- Property. A weighted homogeneous polynomial of weight `m` is multiplied by `c ^ m`. -/
theorem eval_weightedDilation {w : Fin n → ℕ} {f : MvPolynomial (Fin n) ℂ} {m : ℕ}
    (hf : IsWeightedHomogeneous w f m) (c : ℂ) (z : Fin n → ℂ) :
    eval (weightedDilation w c z) f = c ^ m * eval z f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∏ i ∈ d.support, (c ^ w i) ^ d i = c ^ m := by
    rw [← hf (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum,
      ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm, pow_mul]
  simp only [weightedDilation, mul_pow, Finset.prod_mul_distrib, h]
  ring

/-- Property of the source. The dilations with the weights `(q, p)` by nonzero numbers preserve the
curve `z₁ᵖ = z₂ᵠ`; those with the weights `(p, q)` do not, already for the trefoil. -/
theorem eval_torusKnotPolynomial_weightedDilation (p q : ℕ) {c : ℂ} (hc : c ≠ 0) (z : Fin 2 → ℂ) :
    (eval (weightedDilation ![q, p] c z) (torusKnotPolynomial p q) = 0 ↔
        eval z (torusKnotPolynomial p q) = 0) ∧
      eval ![1, 1] (torusKnotPolynomial 3 2) = 0 ∧
        eval (weightedDilation ![3, 2] 2 ![1, 1]) (torusKnotPolynomial 3 2) ≠ 0 := by
  have h : IsWeightedHomogeneous ![q, p] (torusKnotPolynomial p q) (p * q) := by
    refine IsWeightedHomogeneous.sub ?_ ?_
    · simpa using (isWeightedHomogeneous_X ℂ ![q, p] 0).pow p
    · simpa [mul_comm] using (isWeightedHomogeneous_X ℂ ![q, p] 1).pow q
  refine ⟨by rw [eval_weightedDilation h, mul_eq_zero, or_iff_right (pow_ne_zero _ hc)], ?_, ?_⟩ <;>
    norm_num [torusKnotPolynomial, weightedDilation]

/-- Property of the source. The dilations by numbers of the unit circle preserve the spheres. -/
theorem norm_weightedDilation (w : Fin n → ℕ) {c : ℂ} (hc : ‖c‖ = 1) (z : Fin n → ℂ) :
    ‖WithLp.toLp 2 (weightedDilation w c z)‖ = ‖WithLp.toLp 2 z‖ := by
  simp [EuclideanSpace.norm_eq, weightedDilation, hc]

/-- Property of the source. The dilation by `c` with the weights `(m, n)` fixes a point with two
nonzero coordinates only for `cᵐ = cⁿ = 1`; it fixes the points with `z₂ = 0` when `cᵐ = 1`, and
those with `z₁ = 0` when `cⁿ = 1`. -/
theorem weightedDilation_eq_self_iff (m n : ℕ) (c : ℂ) (z : Fin 2 → ℂ) :
    weightedDilation ![m, n] c z = z ↔ (c ^ m = 1 ∨ z 0 = 0) ∧ (c ^ n = 1 ∨ z 1 = 0) := by
  simp [funext_iff, Fin.forall_fin_two, weightedDilation, mul_left_eq_self₀]

/-- Property. When all weights are positive, exactly one positive real number moves a given nonzero
point to the unit sphere. -/
theorem existsUnique_norm_weightedDilation {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) {z : Fin n → ℂ}
    (hz : z ≠ 0) : ∃! r : ℝ, 0 < r ∧ ‖WithLp.toLp 2 (weightedDilation w r z)‖ = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  have hi' : 0 < ‖z i‖ := norm_pos_iff.2 hi
  have hf : ∀ r : ℝ, 0 ≤ r → (‖WithLp.toLp 2 (weightedDilation w r z)‖ = 1 ↔
      ∑ j, (r ^ w j * ‖z j‖) ^ 2 = 1) := fun r hr => by
    simp [EuclideanSpace.norm_eq, weightedDilation, abs_of_nonneg hr]
  have hmono : StrictMonoOn (fun r : ℝ => ∑ j, (r ^ w j * ‖z j‖) ^ 2) (Set.Ici 0) := by
    intro a ha b _ hab
    have ha' : 0 ≤ a := ha
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · gcongr
    · have := pow_lt_pow_left₀ hab ha' (hw i).ne'
      gcongr
  have hcont : Continuous fun r : ℝ => ∑ j, (r ^ w j * ‖z j‖) ^ 2 := by fun_prop
  set R : ℝ := max 1 (1 / ‖z i‖)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR : 1 ≤ ∑ j, (R ^ w j * ‖z j‖) ^ 2 := by
    have h1 : 1 ≤ R ^ w i * ‖z i‖ := by
      calc 1 = 1 / ‖z i‖ * ‖z i‖ := by field_simp
        _ ≤ R * ‖z i‖ := by gcongr; exact le_max_right _ _
        _ ≤ R ^ w i * ‖z i‖ := by gcongr; exact le_self_pow₀ hR1 (hw i).ne'
    exact (one_le_pow₀ h1).trans
      (Finset.single_le_sum (f := fun j => (R ^ w j * ‖z j‖) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i))
  have h0 : ∑ j, ((0 : ℝ) ^ w j * ‖z j‖) ^ 2 = 0 := by simp [(hw _).ne']
  obtain ⟨r, hr, hr1⟩ := intermediate_value_Icc (zero_le_one.trans hR1) hcont.continuousOn
    (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨h0.le.trans zero_le_one, hR⟩)
  have hr0 : 0 < r := hr.1.lt_of_ne fun h => by
    rw [← h] at hr1
    exact zero_ne_one (h0.symm.trans hr1)
  exact ⟨r, ⟨hr0, (hf r hr0.le).2 hr1⟩, fun s hs =>
    hmono.injOn hs.1.le hr0.le (((hf s hs.1.le).1 hs.2).trans hr1.symm)⟩

end Published3.WeightedDilationSanity

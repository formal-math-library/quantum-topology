/-
Tests for the quotient of Hadamard's lemma.
-/
import Canon.Published3.Analysis.HadamardQuotient
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for `Published3.hadamardQuotient`

* Hadamard's lemma: for a map `f` of class `C¹` the increment `f (a + t v) - f a` is `t` times the
  quotient, which is continuous in `(t, v)`, and smooth if `f` is; it is the only continuous
  function with this property.
* Values: at `t = 0` the derivative of `f` at `a`, at `t ≠ 0` the difference quotient; for a linear
  map the map itself; for `x ↦ x ^ 2` the function `2 a v + t v ^ 2`.
* Non-example: for `x ↦ |x|`, which is not of class `C¹`, the quotient is not continuous.
-/

namespace Published3

namespace HadamardQuotientSanity

open MeasureTheory Filter Set
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {a : E}

/-- Value. At the time zero the quotient is the derivative of the map. -/
theorem hadamardQuotient_zero (v : E) :
    hadamardQuotient f a (0, v) = fderiv ℝ f a v := by
  simp [hadamardQuotient]

/-- **Hadamard's lemma**: the increment of a map of class `C¹` is the time multiplied by the
quotient. -/
theorem smul_hadamardQuotient (hf : ContDiff ℝ 1 f) (t : ℝ) (v : E) :
    t • hadamardQuotient f a (t, v) = f (a + t • v) - f a := by
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => f (a + (u * t) • v))
      (t • fderiv ℝ f (a + (u * t) • v) v) u := fun u _ => by
    have h1 : HasDerivAt (fun u : ℝ => a + (u * t) • v) (t • v) u := by
      simpa using (((hasDerivAt_id u).mul_const t).smul_const v).const_add a
    simpa [Function.comp_def] using
      (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt u h1
  have hi : IntervalIntegrable (fun u : ℝ => t • fderiv ℝ f (a + (u * t) • v) v) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [hadamardQuotient, ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp

/-- The increment `f x - f a` is the quotient at the time one and the vector `x - a`. -/
theorem hadamardQuotient_one_sub (hf : ContDiff ℝ 1 f) (x : E) :
    hadamardQuotient f a (1, x - a) = f x - f a := by
  simpa using smul_hadamardQuotient hf (a := a) 1 (x - a)

/-- Value. At a time different from zero the quotient is the difference quotient. -/
theorem hadamardQuotient_of_ne_zero (hf : ContDiff ℝ 1 f) {t : ℝ} (ht : t ≠ 0)
    (v : E) : hadamardQuotient f a (t, v) = t⁻¹ • (f (a + t • v) - f a) := by
  rw [← smul_hadamardQuotient hf, inv_smul_smul₀ ht]

/-- The quotient of a map of class `C¹` is continuous. -/
theorem continuous_hadamardQuotient (hf : ContDiff ℝ 1 f) : Continuous (hadamardQuotient f a) := by
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (q : ℝ × E) (u : ℝ) => fderiv ℝ f (a + (u * q.1) • q.2) q.2) (by fun_prop) 0 1

/-- The quotient of a smooth map is smooth. -/
theorem contDiff_hadamardQuotient (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (hadamardQuotient f a) := by
  have hc : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact contDiff_intervalIntegral_of_contDiff
    (ψ := fun (q : ℝ × E) (u : ℝ) => fderiv ℝ f (a + (u * q.1) • q.2) q.2)
    ((hc.comp (by fun_prop)).clm_apply (by fun_prop))

/-- The quotient is the only continuous function `g` with `f (a + t v) - f a = t g (t, v)`. -/
theorem eq_hadamardQuotient (hf : ContDiff ℝ 1 f) {g : ℝ × E → F}
    (hg : Continuous g) (h : ∀ t v, f (a + t • v) - f a = t • g (t, v)) :
    g = hadamardQuotient f a := by
  have hd : Dense {q : ℝ × E | q.1 ≠ 0} := (dense_compl_singleton (0 : ℝ)).preimage isOpenMap_fst
  refine hg.ext_on hd (continuous_hadamardQuotient hf) fun q hq => ?_
  rw [← Prod.mk.eta (p := q), hadamardQuotient_of_ne_zero hf hq, h, inv_smul_smul₀ hq]

/-- Value. The quotient of a continuous linear map is the map, at all points and times. -/
theorem hadamardQuotient_clm (L : E →L[ℝ] F) (t : ℝ) (v : E) :
    hadamardQuotient L a (t, v) = L v := by
  simp [hadamardQuotient]

/-- Value. The quotient of `x ↦ x ^ 2` is `2 a v + t v ^ 2`. -/
theorem hadamardQuotient_sq (a t v : ℝ) :
    hadamardQuotient (fun x : ℝ => x ^ 2) a (t, v) = 2 * a * v + t * v ^ 2 := by
  have h := eq_hadamardQuotient (f := fun x : ℝ => x ^ 2) (a := a) (by fun_prop)
    (g := fun q : ℝ × ℝ => 2 * a * q.2 + q.1 * q.2 ^ 2) (by fun_prop)
    fun t v => by simp only [smul_eq_mul]; ring
  exact (congrFun h (t, v)).symm

/-- Value. The quotient of `x ↦ |x|` at the origin is the sign of `t` at `(t, 1)`, `t ≠ 0`. -/
theorem hadamardQuotient_abs {t : ℝ} (ht : t ≠ 0) :
    hadamardQuotient (fun x : ℝ => |x|) 0 (t, 1) = SignType.sign t := by
  rw [hadamardQuotient, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun (g := fun _ => (SignType.sign t : ℝ)) measurableSet_Ioc fun u hu => ?_]
  · simp
  · have h := (hasDerivAt_abs (mul_ne_zero hu.1.ne' ht)).hasFDerivAt.fderiv
    simp [h, sign_mul, sign_pos hu.1]

/-- Non-example. For `x ↦ |x|`, which is not of class `C¹`, the quotient is not continuous. -/
theorem not_continuous_hadamardQuotient_abs :
    ¬ Continuous (hadamardQuotient (fun x : ℝ => |x|) 0) := by
  intro h
  have h0 : Tendsto (fun t : ℝ => hadamardQuotient (fun x : ℝ => |x|) 0 (t, 1)) (𝓝 0)
      (𝓝 (hadamardQuotient (fun x : ℝ => |x|) 0 (0, 1))) :=
    (h.comp (Continuous.prodMk_left (1 : ℝ))).tendsto 0
  have h1 : Tendsto (fun t : ℝ => hadamardQuotient (fun x : ℝ => |x|) 0 (t, 1)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => by
      simp [hadamardQuotient_abs ht.ne', sign_pos ht])
  have h2 : Tendsto (fun t : ℝ => hadamardQuotient (fun x : ℝ => |x|) 0 (t, 1)) (𝓝[<] 0) (𝓝 (-1)) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t (ht : t < 0) => by
      simp [hadamardQuotient_abs ht.ne, sign_neg ht])
  have h3 := tendsto_nhds_unique (h0.mono_left nhdsWithin_le_nhds) h1
  rw [tendsto_nhds_unique (h0.mono_left nhdsWithin_le_nhds) h2] at h3
  norm_num at h3

end HadamardQuotientSanity

end Published3

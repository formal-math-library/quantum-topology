/-
The solid Klein bottle as a bundle of planes over the circle.
-/
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The solid Klein bottle

A bundle of planes over the circle that has no frame, so that it is no product.  Its charts preserve
the distance from the core, and two charts differ by the identity or by a reflection.
-/

namespace Published3.SurfaceExteriorSanity

open Set Topology ComplexConjugate

/-- An open solid Klein bottle, a bundle of planes over the circle.  The plane over `u` is the sum
of the real line of all `w` with `u * conj w = w`, which turns over along the circle, and a constant
line. -/
def solidKleinBottle : Set (Circle × ℂ × ℝ) := {q | q.1 * conj q.2.1 = q.2.1}

/-- A unit vector on the real line over `u`, if `u` is not `-a / conj a`. -/
noncomputable def unitVector (a : ℂ) (u : Circle) : ℂ := (a + u * conj a) / ‖a + u * conj a‖

/-- The vector lies on the line. -/
theorem mul_conj_unitVector (a : ℂ) (u : Circle) :
    u * conj (unitVector a u) = unitVector a u := by
  have hu : (u : ℂ) * conj (u : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  rw [unitVector, map_div₀, Complex.conj_ofReal, mul_div_assoc', map_add, map_mul,
    Complex.conj_conj, mul_add, ← mul_assoc, hu, one_mul, add_comm]

/-- The vector has length one. -/
theorem norm_unitVector {a : ℂ} {u : Circle} (h : a + u * conj a ≠ 0) : ‖unitVector a u‖ = 1 := by
  rw [unitVector, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

/-- The vector spans the line. -/
theorem re_mul_unitVector {a w : ℂ} {u : Circle} (h : a + u * conj a ≠ 0) (hw : u * conj w = w) :
    ((w * conj (unitVector a u)).re : ℂ) * unitVector a u = w := by
  have h1 : conj (w * conj (unitVector a u)) = w * conj (unitVector a u) := by
    rw [map_mul, Complex.conj_conj]
    nth_rw 1 [← mul_conj_unitVector a u]
    rw [← mul_assoc, mul_comm _ (u : ℂ), hw]
  rw [Complex.conj_eq_iff_re.1 h1, mul_assoc, mul_comm (conj _), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, norm_unitVector h]
  simp

/-- The vector depends continuously on `u`. -/
theorem continuous_unitVector (a : ℂ) :
    Continuous fun u : {u : Circle | a + u * conj a ≠ 0} => unitVector a u := by
  unfold unitVector
  exact Continuous.div (by fun_prop) (by fun_prop) fun u =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 u.2)

/-- The part of the solid Klein bottle over `u ≠ -a / conj a` is a product. -/
noncomputable def kleinChart (a : ℂ) : ℂ × {u : Circle | a + u * conj a ≠ 0} ≃ₜ
    {x : solidKleinBottle | a + x.1.1 * conj a ≠ 0} where
  toFun q := ⟨⟨(q.2, q.1.re * unitVector a q.2, q.1.im), by
    rw [solidKleinBottle, mem_ofPred_eq, map_mul, Complex.conj_ofReal, mul_left_comm,
      mul_conj_unitVector]⟩, q.2.2⟩
  invFun x := ((x.1.1.2.1 * conj (unitVector a x.1.1.1)).re + x.1.1.2.2 * Complex.I, ⟨x.1.1.1, x.2⟩)
  left_inv q := by
    refine Prod.ext ?_ rfl
    change ((q.1.re * unitVector a q.2 * conj (unitVector a q.2)).re + q.1.im * Complex.I : ℂ) = _
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitVector q.2.2]
    simp
  right_inv x := Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext
    (by simpa using re_mul_unitVector x.2 x.1.2) (by simp))))
  continuous_toFun := by
    have := (continuous_unitVector a).comp (continuous_snd (X := ℂ))
    refine .subtype_mk (.subtype_mk ?_ _) _
    fun_prop
  continuous_invFun := by
    have h1 : Continuous fun x : {x : solidKleinBottle | a + x.1.1 * conj a ≠ 0} =>
      (⟨x.1.1.1, x.2⟩ : {u : Circle | a + u * conj a ≠ 0}) := .subtype_mk (by fun_prop) _
    have h2 := (continuous_unitVector a).comp h1
    have h3 := Complex.continuous_conj.comp h2
    refine .prodMk (.add (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
      (.mul (by fun_prop) h3))) (by fun_prop)) h1

/-- The charts preserve distances in the planes. -/
theorem norm_sq_kleinChart (a : ℂ) (q : ℂ × {u : Circle | a + u * conj a ≠ 0}) :
    ‖(kleinChart a q).1.1.2.1‖ ^ 2 + (kleinChart a q).1.1.2.2 ^ 2 = ‖q.1‖ ^ 2 := by
  change ‖(q.1.re * unitVector a q.2 : ℂ)‖ ^ 2 + q.1.im ^ 2 = _
  rw [norm_mul, norm_unitVector q.2.2, mul_one, Complex.norm_real, Complex.sq_norm,
    Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- Two charts differ by the identity or by a reflection. -/
theorem exists_isometry_kleinChart {a b : ℂ} {u : Circle} (ha : a + u * conj a ≠ 0)
    (hb : b + u * conj b ≠ 0) : ∃ A : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ z,
      (kleinChart a (z, ⟨u, ha⟩)).1 = (kleinChart b (A z, ⟨u, hb⟩)).1 := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, unitVector a u = ε * unitVector b u :=
    ⟨_, (re_mul_unitVector hb (mul_conj_unitVector a u)).symm⟩
  have h1 : |ε| = 1 := by
    simpa [norm_unitVector ha, norm_unitVector hb] using (congrArg norm hε).symm
  rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl
  · exact ⟨.refl ℝ ℂ, fun z => Subtype.ext (Prod.ext rfl (Prod.ext (by simp [kleinChart, hε]) rfl))⟩
  · exact ⟨Complex.conjLIE.trans (.neg ℝ), fun z =>
      Subtype.ext (Prod.ext rfl (Prod.ext (by simp [kleinChart, hε]) (by simp [kleinChart])))⟩

/-- The bundle has no frame: two sections of it are linearly dependent somewhere. -/
theorem exists_linearDependent {w w' : Circle → ℂ} {t t' : Circle → ℝ} (hw : Continuous w)
    (hw' : Continuous w') (ht : Continuous t) (ht' : Continuous t')
    (h : ∀ u, u * conj (w u) = w u) (h' : ∀ u, u * conj (w' u) = w' u) :
    ∃ u, w u * t' u = w' u * t u := by
  by_contra! hne
  let D : Circle → ℂ := fun u => w u * t' u - w' u * t u
  have hD0 (u : Circle) : D u ≠ 0 := sub_ne_zero.2 (hne u)
  have hDu (u : Circle) : u * conj (D u) = D u := by
    simp only [D, map_sub, map_mul, Complex.conj_ofReal, mul_sub, ← mul_assoc, h, h']
  have hsq (u : Circle) : (D u / ‖D u‖) ^ 2 = u := by
    have h1 : D u * D u = u * ‖D u‖ ^ 2 := by
      nth_rw 1 [← hDu u]
      rw [mul_assoc, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    rw [div_pow, sq, h1, mul_div_assoc, div_self (by simpa using hD0 u), mul_one]
  have hc : Continuous fun u => D u / ‖D u‖ :=
    Continuous.div (by fun_prop) (by fun_prop) fun u => by simpa using hD0 u
  rcases (isPreconnected_univ (α := ℝ)).eq_or_eq_neg_of_sq_eq
    (hc.comp Circle.exp.continuous).continuousOn
    (by fun_prop : Continuous fun θ : ℝ => Complex.exp (θ / 2 * Complex.I)).continuousOn
    (fun θ _ => (hsq _).trans (by
      rw [Pi.pow_apply, ← Complex.exp_nat_mul, Circle.coe_exp]
      ring_nf))
    (fun _ => Complex.exp_ne_zero _) with h1 | h1
  all_goals
    have h2 := h1 (mem_univ 0)
    have h3 := h1 (mem_univ (2 * Real.pi))
    rw [Function.comp_apply, Circle.exp_two_pi, ← Circle.exp_zero] at h3
    have h4 := h2.symm.trans h3
    norm_num at h4

end Published3.SurfaceExteriorSanity

/-
The projective line in real projective three-space, as a parametrized knot.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.Manifold3.LensSpace.Projection

/-!
# The projective line in real projective three-space

Real projective three-space is the quotient of the unit sphere of `ℂ²` by the antipodal map, that
is, the lens space `L(2, 1)`.  A great circle of the sphere covers a projective line twice: the line
is run through once while the angle along the great circle grows by `π`.

## Main definition

* `Published3.projectiveLine h`: the projective line covered by the great circle `w = 0`, as a knot;
  `h` says that `π` is the projection of the sphere onto real projective three-space.
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace Published3

attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}

/-- The point `(e^{iθ}, 0)` of the great circle `w = 0` of the unit sphere of `ℂ²`. -/
def greatCirclePoint (θ : ℝ) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨EuclideanSpace.single 0 (Complex.exp (θ * Complex.I)), by simp [Complex.norm_exp_ofReal_mul_I]⟩

theorem greatCirclePoint_eq_iff {s t : ℝ} :
    greatCirclePoint s = greatCirclePoint t ↔ ∃ k : ℤ, s = t + k * (2 * Real.pi) := by
  rw [← Circle.exp_eq_exp, Circle.ext_iff, Circle.coe_exp, Circle.coe_exp, Subtype.ext_iff]
  exact ⟨fun h => by simpa [greatCirclePoint] using congrArg (fun x => x.ofLp 0) h,
    fun h => congrArg (EuclideanSpace.single 0) h⟩

theorem greatCirclePoint_add_pi (t : ℝ) :
    greatCirclePoint (t + Real.pi) = -greatCirclePoint t := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [greatCirclePoint, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]

theorem contMDiff_greatCirclePoint_half :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => greatCirclePoint (t / 2) := by
  refine Manifold.contMDiff_sphere_of_contDiff ((contDiff_piLp 2).2 fun i => ?_) _
  have h : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
  fin_cases i <;> simp <;> fun_prop

theorem mfderiv_greatCirclePoint_half_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => greatCirclePoint (t / 2)) t ≠ 0 := by
  refine Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero
    (contMDiff_greatCirclePoint_half.mdifferentiableAt (by simp)) fun h => ?_
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp ((t / 2 : ℝ) * Complex.I))
      (Complex.exp ((t / 2 : ℝ) * Complex.I) * ((1 / 2 : ℝ) * Complex.I)) t :=
    ((((hasDerivAt_id t).div_const 2).ofReal_comp).mul_const Complex.I).cexp
  have h2 := ((contMDiff_coe_sphere.comp contMDiff_greatCirclePoint_half).contDiff.differentiable
    (by simp) t).hasDerivAt
  have h3 := ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt t h2
  have h4 := h1.unique (h3.congr_of_eventuallyEq
    (.of_forall fun s => by simp [greatCirclePoint]))
  erw [h, map_zero] at h4
  simp [Complex.exp_ne_zero] at h4

/-- Two points of the great circle have the same image in real projective space exactly when their
angles differ by a multiple of `π`. -/
theorem apply_greatCirclePoint_eq_iff (h : Manifold3.IsLensSpaceProjection I 2 1 π) {s t : ℝ} :
    π (greatCirclePoint s) = π (greatCirclePoint t) ↔ ∃ k : ℤ, s - t = k * Real.pi := by
  rw [h.eq_iff_exists_zpow, Manifold3.ComplexSphere.exists_zpow_iff_eq_or_eq_neg
    Circle.coe_exp_two_pi_div_two odd_one, ← greatCirclePoint_add_pi, greatCirclePoint_eq_iff,
    greatCirclePoint_eq_iff]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨-(2 * k), by push_cast; linarith⟩
    · exact ⟨-(2 * k + 1), by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
    · exact Or.inl ⟨-m, by push_cast at hk ⊢; linarith⟩
    · exact Or.inr ⟨-m - 1, by push_cast at hk ⊢; linarith⟩

/-- The **projective line** in real projective three-space `M`, as a parametrized knot.  Let `π` be
the projection of the unit sphere of `ℂ²` onto `M`, which identifies antipodal points.  The line is
the image of the great circle `w = 0`, and its parameter is twice the angle along this circle: the
curve is `t ↦ π (e^{it/2}, 0)`, which closes up at `t = 2π`.

See more: standard textbooks
Convention: real projective three-space is the lens space `L(2, 1)`, a smooth manifold given together with the projection of the sphere; of its lines, which diffeomorphisms carry onto each other, the one covered by the circle `w = 0` is taken. -/
def projectiveLine (h : Manifold3.IsLensSpaceProjection I 2 1 π) : Knot.Link I M 1 where
  isManifold := inferInstance
  t2Space := h.t2Space two_pos
  toFun _ t := π (greatCirclePoint (t / 2))
  contMDiff' _ := h.1.contMDiff.comp contMDiff_greatCirclePoint_half
  periodic' _ t := (apply_greatCirclePoint_eq_iff h).2 ⟨1, by push_cast; ring⟩
  mfderiv_ne_zero' _ t h0 := by
    have h1 := mfderiv_comp t (h.1.contMDiff.mdifferentiableAt (by simp))
      (contMDiff_greatCirclePoint_half.mdifferentiableAt (x := t) (by simp))
    refine mfderiv_greatCirclePoint_half_ne_zero t (ContinuousLinearMap.ext fun v => ?_)
    apply (h.1.mfderivToContinuousLinearEquiv (by simp) (greatCirclePoint (t / 2))).injective
    have h2 := DFunLike.congr_fun (h1.symm.trans h0) v
    rw [← ContinuousLinearEquiv.coe_coe, h.1.mfderivToContinuousLinearEquiv_coe]
    exact h2.trans (map_zero _).symm
  injective' i j s t hst := by
    obtain ⟨k, hk⟩ := (apply_greatCirclePoint_eq_iff h).1 hst
    exact ⟨Subsingleton.elim _ _, k, by linarith⟩

end Published3

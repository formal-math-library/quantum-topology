/-
Tests for the round metric of the unit sphere.
-/
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Published3.Riemannian.RoundSphere

/-!
# Tests for the round metric of the unit sphere

* The speed of a curve on the sphere is its speed in `ℝⁿ⁺¹`.  The great circle
  `t ↦ (cos t, sin t)` has speed one.
* The orthogonal maps of `ℝⁿ⁺¹` are isometries of the sphere.
* The round metric has constant sectional curvature one.
-/

namespace Published3.Riemannian.RoundSphereSanity

open Metric Module
open scoped Manifold ContDiff RealInnerProductSpace

variable {n : ℕ}

/-- The inclusion of the sphere is differentiable. -/
theorem mdifferentiableAt_coe (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero

/-- The squared speed of a curve on the sphere is its squared speed in `ℝⁿ⁺¹`. -/
theorem inner_velocity {γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t) :
    (roundMetric n).inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ)) =
        ‖deriv (fun s => (γ s : EuclideanSpace ℝ (Fin (n + 1)))) t‖ ^ 2 := by
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (fun s => (γ s : EuclideanSpace ℝ (Fin (n + 1)))) t (1 : ℝ) =
      mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ((↑) :
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) (γ t)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ)) :=
    mfderiv_comp_apply t (mdifferentiableAt_coe (γ t)) hγ (1 : ℝ)
  rw [mfderiv_eq_fderiv] at h
  rw [← real_inner_self_eq_norm_sq]
  exact (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin (n + 1)) => ⟪a, b⟫) h h).symm

/-- The great circle `t ↦ (cos t, sin t)`. -/
noncomputable def greatCircle : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  Set.codRestrict (fun t => !₂[Real.cos t, Real.sin t]) _ fun t => by
    simp [EuclideanSpace.norm_eq]

/-- The great circle has speed one. -/
theorem inner_velocity_greatCircle (t : ℝ) :
    (roundMetric 1).inner (greatCircle t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) greatCircle t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) greatCircle t (1 : ℝ)) = 1 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h : ContDiff ℝ 1 fun t => (!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
  have hd : HasDerivAt (fun t => (!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2)))
      !₂[-Real.sin t, Real.cos t] t :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.2 fun i => by
        fin_cases i
        exacts [Real.hasDerivAt_cos t, Real.hasDerivAt_sin t])
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) greatCircle t :=
    (h.contMDiff.codRestrict_sphere (fun _ => (greatCircle _).2) t).mdifferentiableAt one_ne_zero
  refine (inner_velocity hg).trans ((congrArg (fun v => ‖v‖ ^ 2) hd.deriv).trans ?_)
  simp [EuclideanSpace.norm_eq]

/-- The map of the sphere given by an orthogonal map of `ℝⁿ⁺¹`. -/
noncomputable def ofOrthogonal (f : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  fun x => ⟨f x, by simp⟩

/-- The orthogonal maps of `ℝⁿ⁺¹` are isometries of the sphere. -/
theorem inner_mfderiv_ofOrthogonal
    (f : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (v w : TangentSpace (𝓡 n) x) :
    (roundMetric n).inner (ofOrthogonal f x) (mfderiv (𝓡 n) (𝓡 n) (ofOrthogonal f) x v)
      (mfderiv (𝓡 n) (𝓡 n) (ofOrthogonal f) x w) = (roundMetric n).inner x v w := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hf : MDifferentiableAt (𝓡 n) (𝓡 n) (ofOrthogonal f) x :=
    ((f.toContinuousLinearEquiv.contDiff.contMDiff.comp
      (contMDiff_coe_sphere (m := 1))).codRestrict_sphere
        (fun y => (ofOrthogonal f y).2) x).mdifferentiableAt one_ne_zero
  have h : ∀ v : TangentSpace (𝓡 n) x,
      mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ((↑) :
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
          (ofOrthogonal f x) (mfderiv (𝓡 n) (𝓡 n) (ofOrthogonal f) x v) =
      f (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ((↑) :
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x v) := by
    intro v
    have h1 := mfderiv_comp_apply x (mdifferentiableAt_coe (ofOrthogonal f x)) hf v
    have h2 := mfderiv_comp_apply x
      (f.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt) (mdifferentiableAt_coe x) v
    refine h1.symm.trans (h2.trans ?_)
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) =>
      T _) f.toContinuousLinearEquiv.fderiv
  refine (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin (n + 1)) => ⟪a, b⟫) (h v) (h w)).trans ?_
  exact f.inner_map_map _ _

/-- The round metric has constant sectional curvature one. -/
theorem hasConstantCurvature_roundMetric :
    _root_.Riemannian.HasConstantCurvature (roundMetric n) 1 := by
  have h : (roundMetric n).inner = (_root_.Riemannian.sphereRoundMetric n).inner := by
    funext x
    ext u v
    exact (_root_.Riemannian.sphereRoundMetric_inner n x u v).symm
  have h' := _root_.Riemannian.hasConstantCurvature_sphereRoundMetric n
  rw [_root_.Riemannian.HasConstantCurvature] at h' ⊢
  rwa [h]

end Published3.Riemannian.RoundSphereSanity

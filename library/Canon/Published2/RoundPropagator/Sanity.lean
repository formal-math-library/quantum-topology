import Canon.Lemmas.Jacobi.KnotSeriesLowDegree
import Canon.Lemmas.Links2.RoundPropagator.Stereographic
import Canon.Lemmas.Manifold.PropagatorModels.GaussForm
import Canon.Published2.RoundPropagator

/-!
# Tests for the standard propagator of the three-sphere

On `ℝ³` the form is that of Gauss, and the stereographic parametrisation of the three-sphere pulls
the standard propagator back to it. In inverted coordinates, in which the point at infinity is the
origin, the form is a propagator in the sense of `Manifold.IsPropagator`. -/

noncomputable section

namespace Published2.RoundPropagator.Sanity

open Manifold.PropagatorSanity
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The value at two points where the coordinates are differentiable. -/
theorem inCoordinates_eq {φ : M → EuclideanSpace ℝ (Fin 3)} {x y : M}
    (hx : MDifferentiableAt (𝓡 3) (𝓡 3) φ x) (hy : MDifferentiableAt (𝓡 3) (𝓡 3) φ y) :
    inCoordinates φ (x, y) = (LinkIntegral.gaussForm (φ x, φ y)).compContinuousLinearMap
      ((mfderiv (𝓡 3) (𝓡 3) φ x).prodMap (mfderiv (𝓡 3) (𝓡 3) φ y)) := by
  rw [inCoordinates, mfderiv_prodMap hx hy]
  rfl

/-- On `ℝ³` this is the form of Gauss. -/
theorem inCoordinates_id (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    inCoordinates id p = LinkIntegral.gaussForm p := by
  rw [inCoordinates, Prod.map_id, mfderiv_id]
  rfl

/-- At the origin and the first unit vector the value on the motions of the second point along the
second and the third axis is `1 / 4π`. -/
theorem inCoordinates_id_single :
    inCoordinates id ((0 : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 0 1)
      ![((0 : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 1 1),
        (0, EuclideanSpace.single 2 1)] =
      (4 * Real.pi)⁻¹ := by
  rw [inCoordinates_id]
  have h : LinkIntegral.gaussForm ((0 : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 0 1)
      ![((0 : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 1 1),
        (0, EuclideanSpace.single 2 1)] =
      Manifold.solidAngleForm (EuclideanSpace.single 0 1 - 0)
        ![EuclideanSpace.single 1 1 - 0, EuclideanSpace.single 2 1 - 0] := by
    change Manifold.solidAngleForm _ _ = _
    congr 1
    ext i
    fin_cases i <;> rfl
  refine h.trans ?_
  rw [Jacobi.Diagram.solidAngleForm_det]
  simp

/-- The parametrisation of the three-sphere by the stereographic projection pulls the standard
propagator back to the form of Gauss. -/
theorem sphere_point (x y : EuclideanSpace ℝ (Fin 3)) :
    (sphere (point x, point y)).compContinuousLinearMap
      (mfderiv ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) (Prod.map point point) (x, y)) =
      LinkIntegral.gaussForm (x, y) := by
  have hp : ∀ z, (point z).1 3 ≠ 1 := fun z h => by
    have h1 : (‖z‖ ^ 2 + 1)⁻¹ * (‖z‖ ^ 2 - 1) = 1 := by simpa [point, lift] using h
    rw [inv_mul_eq_one₀ (by positivity)] at h1
    linarith
  have h1 : MDifferentiableAt ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) (Prod.map point point) (x, y) :=
    (contMDiff_point.mdifferentiableAt (by simp)).prodMap
      (contMDiff_point.mdifferentiableAt (by simp))
  have h2 : MDifferentiableAt ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3))
      (Prod.map coordinates coordinates) (Prod.map point point (x, y)) :=
    (mdifferentiableAt_coordinates (hp x)).prodMap (mdifferentiableAt_coordinates (hp y))
  have h3 : Prod.map coordinates coordinates ∘ Prod.map point point = id :=
    funext fun q => Prod.ext (coordinates_point q.1) (coordinates_point q.2)
  have h4 := mfderiv_comp (x, y) h2 h1
  rw [h3, mfderiv_id] at h4
  have h5 : Prod.map coordinates coordinates (point x, point y) = (x, y) := congrFun h3 (x, y)
  ext v
  change LinkIntegral.gaussForm (Prod.map coordinates coordinates (point x, point y)) (fun i =>
    ((mfderiv ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) (Prod.map coordinates coordinates)
      (Prod.map point point (x, y))).comp
        (mfderiv ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) (Prod.map point point) (x, y))) (v i)) = _
  rw [h5, ← h4]
  rfl

/-- The inversion is not continuous at the origin. -/
theorem not_continuousAt_invert : ¬ ContinuousAt invert 0 := fun h =>
  (h.tendsto.mono_left nhdsWithin_le_nhds).not_tendsto (disjoint_nhds_cocompact _)
    Manifold.PropagatorWitnesses.tendsto_inv₃_infty

/-- In inverted coordinates the form is that of Gauss there. -/
theorem inCoordinates_invert (p : E × E) : inCoordinates invert p = gaussForm p := by
  obtain ⟨x, y⟩ := p
  by_cases h : x ≠ 0 ∧ y ≠ 0
  · have h1 := (contDiffAt_invert h.1).differentiableAt (by simp)
    have h2 := (contDiffAt_invert h.2).differentiableAt (by simp)
    have h3 : HasFDerivAt gap ((fderiv ℝ invert y).comp (ContinuousLinearMap.snd ℝ E E) -
        (fderiv ℝ invert x).comp (ContinuousLinearMap.fst ℝ E E)) (x, y) :=
      (h2.hasFDerivAt.comp (x, y) hasFDerivAt_snd).sub (h1.hasFDerivAt.comp (x, y) hasFDerivAt_fst)
    rw [inCoordinates_eq h1.mdifferentiableAt h2.mdifferentiableAt, mfderiv_eq_fderiv,
      mfderiv_eq_fderiv, gaussForm, h3.fderiv]
    rfl
  · have h0 : x = 0 ∨ y = 0 := by tauto
    have h1 : ¬ MDifferentiableAt ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) (Prod.map invert invert)
        (x, y) := fun h1 => by
      rcases h0 with rfl | rfl
      · exact not_continuousAt_invert ((continuousAt_fst.comp h1.continuousAt).comp
          (f := fun z => (z, y)) (by fun_prop))
      · exact not_continuousAt_invert ((continuousAt_snd.comp h1.continuousAt).comp
          (f := fun z => (x, z)) (by fun_prop))
    have h2 : ¬ DifferentiableAt ℝ gap (x, y) := fun h2 => by
      rcases h0 with rfl | rfl
      · have h3 := (continuousAt_const (y := invert y)).sub (h2.continuousAt.comp
          (f := fun z => (z, y)) (by fun_prop))
        exact not_continuousAt_invert (h3.congr (.of_forall fun z => sub_sub_cancel _ _))
      · have h3 := (h2.continuousAt.comp (f := fun z => (x, z)) (by fun_prop)).add
          (continuousAt_const (y := invert x))
        exact not_continuousAt_invert (h3.congr (.of_forall fun z => sub_add_cancel _ _))
    have hz (η : (E × E) [⋀^Fin 2]→L[ℝ] ℝ) :
        η.compContinuousLinearMap (0 : E × E →L[ℝ] E × E) = 0 := by
      ext v
      exact η.map_coord_zero (0 : Fin 2) rfl
    have hz' (η : E [⋀^Fin 2]→L[ℝ] ℝ) : η.compContinuousLinearMap (0 : E × E →L[ℝ] E) = 0 := by
      ext v
      exact η.map_coord_zero (0 : Fin 2) rfl
    rw [inCoordinates, mfderiv_zero_of_not_mdifferentiableAt h1, gaussForm,
      fderiv_zero_of_not_differentiableAt h2, hz']
    exact hz _

/-- In inverted coordinates, in which the origin is the point at infinity, the form is a propagator
for the frame of translations. -/
theorem isPropagator_inCoordinates :
    Manifold.IsPropagator invertedOrientation (id : E → E) 1 translations
      (inCoordinates (EuclideanGeometry.inversion 0 1)) := by
  rw [show inCoordinates (EuclideanGeometry.inversion 0 1) = gaussForm from
    funext inCoordinates_invert]
  exact gaussForm_isPropagator

end Published2.RoundPropagator.Sanity

end

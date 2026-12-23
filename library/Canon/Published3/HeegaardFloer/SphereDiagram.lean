/-
The Heegaard diagram of genus zero of the three-sphere.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.HeegaardFloer.SphereDiagram
import Canon.Lemmas.HeegaardFloer.SphereMetric
import Canon.Published3.Riemannian.FubiniStudyMetric

/-!
# The Heegaard diagram of genus zero of the three-sphere

A great two-sphere cuts the three-sphere into two balls, so it is a Heegaard surface without any
circle.  With a basepoint and the complex structure of the Riemann sphere it is the simplest diagram
from which the Floer groups of the three-sphere can be computed.

## Main definition

* `Published3.sphereDiagram`: the diagram, with its analytic data.
-/

namespace Published3

open Canon.Models.RiemannSphereOnePoint HeegaardFloer Metric Set
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace SphereDiagram

/-- The Riemann sphere as the great two-sphere `x₁ = 0` of the unit sphere of `ℝ⁴`: the inverse of
the stereographic projection from the point `(1, 0, 0, 0)`, which is the image of `∞`. -/
noncomputable def greatSphere (p : OnePoint ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  p.elim ⟨!₂[1, 0, 0, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]⟩ fun z =>
    ⟨!₂[(‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1), 0, 2 * z.re / (‖z‖ ^ 2 + 1), 2 * z.im / (‖z‖ ^ 2 + 1)],
      mem_sphere_zero_iff_norm.2 (HeegaardFloer.SphereDiagram.norm_planeVec z)⟩

/-- The two half spheres, without circles, with the surface between them parametrised by the Riemann
sphere and with any basepoint on it, form a Heegaard diagram of the three-sphere: the surface is
oriented as the boundary of the half sphere `0 ≤ x₁`. -/
theorem isComplexHeegaardDiagram (p : OnePoint ℂ) :
    IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 0 1
      {x | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 1} {x | (x : EuclideanSpace ℝ (Fin 4)) 1 ≤ 0}
      (fun i => greatSphere ∘ Fin.elim0 i) (fun i => greatSphere ∘ Fin.elim0 i)
      (fun _ => greatSphere p) greatSphere := by
  have h : greatSphere = HeegaardFloer.SphereDiagram.embed :=
    HeegaardFloer.SphereDiagram.eq_embed (fun _ => rfl) rfl
  rw [← HeegaardFloer.SphereDiagram.lower_eq, ← HeegaardFloer.SphereDiagram.upper_eq, h]
  refine ⟨?_, (HeegaardFloer.SphereDiagram.isComplexHeegaardDiagram Fin.elim0
    Fin.elim0).complexStructure, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  convert Manifold3.UnknotDiagram.isPointedHeegaardDiagram _ _
    (HeegaardFloer.SphereDiagram.range_embed ▸ mem_range_self p) using 1
  exact funext fun i => by rw [Subsingleton.elim i 0]; rfl

/-- The Fubini–Study metric, taken in the chart `z` or `1 / z` at the point, is the round metric
that `HeegaardFloer.SphereMetric` proves to be smooth. -/
theorem fubiniStudyMetric_chartAt (p : OnePoint ℂ) :
    fubiniStudyMetric (chartAt ℂ p p) = SphereMetric.roundMetric.inner p := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  change ((1 + ‖chartAt ℂ p p‖ ^ 2) ^ 2)⁻¹ * inner ℝ v w =
    ((1 + Complex.normSq (chartAt ℂ p p)) ^ 2)⁻¹ *
      (Complex.reCLM.smulRight Complex.reCLM + Complex.imCLM.smulRight Complex.imCLM :
        ℂ →L[ℝ] ℂ →L[ℝ] ℝ) v w
  have flat_apply (a b : ℂ) :
      (Complex.reCLM.smulRight Complex.reCLM + Complex.imCLM.smulRight Complex.imCLM :
        ℂ →L[ℝ] ℂ →L[ℝ] ℝ) a b = a.re * b.re + a.im * b.im := by
    simp
  rw [Complex.sq_norm, flat_apply, real_inner_comm, Complex.inner]
  simp

/-- The round metric of the Riemann sphere: the Fubini–Study metric, in the coordinate `z` at the
points of the plane and in the coordinate `1 / z` at `∞`. -/
noncomputable def roundMetric : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : OnePoint ℂ => TangentSpace 𝓘(ℝ, ℂ) p where
  inner p := fubiniStudyMetric (chartAt ℂ p p)
  symm p := fubiniStudyMetric_chartAt p ▸ SphereMetric.roundMetric.symm p
  pos p := fubiniStudyMetric_chartAt p ▸ SphereMetric.roundMetric.pos p
  isVonNBounded p := fubiniStudyMetric_chartAt p ▸ SphereMetric.roundMetric.isVonNBounded p
  contMDiff := by
    simpa only [fubiniStudyMetric_chartAt] using SphereMetric.roundMetric.contMDiff

/-- Multiplication by `i` is an isometry of the round metric. -/
theorem roundMetric_mul_I (p : OnePoint ℂ) (v w : ℂ) :
    roundMetric.inner p (Complex.I * v) (Complex.I * w) = roundMetric.inner p v w := by
  change fubiniStudyMetric (chartAt ℂ p p) _ _ = fubiniStudyMetric (chartAt ℂ p p) v w
  rw [fubiniStudyMetric_chartAt]
  exact SphereMetric.roundMetric_mul_I p v w

end SphereDiagram

open SphereDiagram

/-- The **Heegaard diagram of genus zero of the three-sphere**, `(S², ∅, ∅, z)`, with analytic data.
The unit sphere of `ℝ⁴` is cut by the hyperplane `x₁ = 0` into two half spheres, `0 ≤ x₁` on the
side of the `α`-circles and `x₁ ≤ 0` on the side of the `β`-circles; there is no circle of either
kind.  The Riemann sphere is embedded by the stereographic projection onto the great two-sphere
between them.  Its point `0` is the basepoint and the only marked point; it lies at `(-1, 0, 0, 0)`.
The metric is the round one.

See more: standard textbooks
Convention: the zero-fold symmetric product is one point, so the open set near the diagonal is empty. -/
noncomputable def sphereDiagram : AnalyticDiagram (Manifold.sphereOrientation 3) where
  genus := 0
  lowerBody := {x | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 1}
  upperBody := {x | (x : EuclideanSpace ℝ (Fin 4)) 1 ≤ 0}
  Surface := OnePoint ℂ
  inclusion := greatSphere
  lower := Fin.elim0
  upper := Fin.elim0
  basepoint := ((0 : ℂ) : OnePoint ℂ)
  isDiagram := isComplexHeegaardDiagram _
  sphere_eq_const _ _ _ _ _ _ _ := Subsingleton.elim (α := SymmetricProductSpace (OnePoint ℂ) 0) _ _
  marked := {((0 : ℂ) : OnePoint ℂ)}
  nearDiagonal := ∅
  metric := roundMetric
  exists_isNearlySymmetric := by
    refine ⟨0, ⟨finite_singleton _, disjoint_right.2 fun _ h => ?_, isOpen_empty, ?_, ?_,
      empty_disjoint _, fun p v w => ?_⟩,
      PointModel.isAlmostComplexPath (X := SymmetricProductSpace (OnePoint ℂ) 0) _,
      fun _ _ _ h => h.elim, fun _ _ _ _ v _ h => ?_⟩
    · exact (mem_iUnion.1 h).elim fun k => k.elim0
    · exact fun _ ⟨_, h, _⟩ => h fun k => k.elim0
    · exact fun _ ⟨_, ⟨k, _⟩, _⟩ => k.elim0
    · exact roundMetric_mul_I p v w
    · exact (h (Subsingleton.elim (α := Fin 0 → ℂ) v 0)).elim
  meetsEveryRegion x _ := by
    refine ⟨_, rfl,
      isPreconnected_univ.subset_connectedComponentIn (mem_univ x) ?_ (mem_univ _)⟩
    exact fun _ _ h => (mem_iUnion.1 h).elim fun k => k.elim0

end Published3

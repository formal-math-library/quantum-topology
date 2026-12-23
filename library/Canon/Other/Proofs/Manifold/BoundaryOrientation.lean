import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# The orientation induced on a boundary

The convention is outward normal first: if `ν` points out of `W` at a boundary point and
`(v₁, …, v_d)` is a positive frame of the boundary, then `(ν, v₁, …, v_d)` is positive in `W`.
-/

noncomputable section

open Module Set
open scoped Manifold Topology

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']

/-- A tangent vector at a boundary point points outward if, in the chart at that point, moving a
small positive amount against it leads into the interior of the model.

-/
def IsOutwardVector (J : ModelWithCorners ℝ F H') {W : Type*} [TopologicalSpace W]
    [ChartedSpace H' W] (x : W) (ν : F) : Prop :=
  J.IsBoundaryPoint x ∧ ∃ t > (0 : ℝ), extChartAt J x x - t • ν ∈ interior (range J)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]

/-- The map `(t, v) ↦ t ν + df v` from a line and the tangent space at `y` to that at `f y`. -/
def normalFirstMap (J : ModelWithCorners ℝ F H') (I : ModelWithCorners ℝ E H) (f : N → W) (y : N)
    (ν : F) : ℝ × E →L[ℝ] F :=
  (ContinuousLinearMap.toSpanSingleton ℝ ν).coprod (differential I J f y)

/-- `oN` is the boundary orientation induced from `oW` along `f : N → W`, a map into the boundary
(typically an embedding onto some boundary components): at each point, for every outward vector
`ν`, the map `(t, v) ↦ t ν + df v` carries the product of the positive line and `oN` to `oW`.

-/
def IsBoundaryOrientation (oN : ManifoldOrientation I N) (oW : ManifoldOrientation J W)
    (f : N → W) : Prop :=
  ∀ y, J.IsBoundaryPoint (f y) ∧ ∀ ν, IsOutwardVector J (f y) ν →
    PreservesOrientation (normalFirstMap J I f y ν).toLinearMap
      (prodOrientation realOrientation (oN.orient y)) (oW.orient (f y))

omit [FiniteDimensional ℝ F] [IsManifold J 1 W] in
theorem exists_isOutwardVector {x : W} (hx : J.IsBoundaryPoint x) :
    ∃ ν, IsOutwardVector J x ν := by
  obtain ⟨z, hz⟩ := J.nonempty_interior
  exact ⟨extChartAt J x x - z, hx, 1, one_pos, by simpa using hz⟩

/-- The induced boundary orientation is unique. -/
theorem IsBoundaryOrientation.unique {o₁ o₂ : ManifoldOrientation I N}
    {oW : ManifoldOrientation J W} {f : N → W} (h₁ : IsBoundaryOrientation o₁ oW f)
    (h₂ : IsBoundaryOrientation o₂ oW f) : o₁ = o₂ := by
  ext1
  funext y
  obtain ⟨ν, hν⟩ := exists_isOutwardVector (h₁ y).1
  by_contra hne
  rw [← ne_eq, Orientation.ne_iff_eq_neg _ _ (by simp)] at hne
  have h := (h₁ y).2 ν hν
  rw [hne, prodOrientation_neg_right] at h
  have h' := (h₂ y).2 ν hν
  have h3 := preservesOrientation_neg_iff.2 h'
  exact ((Module.Ray.ne_neg_self _) (h.unique h3)).elim

end Canon

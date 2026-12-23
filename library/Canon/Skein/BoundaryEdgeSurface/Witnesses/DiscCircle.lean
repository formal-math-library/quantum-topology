/-
A diameter and the boundary circle of the closed unit disc.
-/
import Canon.Manifold.Models.ClosedBall
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A diameter and the boundary circle of the closed unit disc

Two subsets of the closed unit disc that are not boundary edges of a marked surface.

## Main definitions and statements

* `Skein.DiscCircle.diameter`: a diameter of the disc, an arc through the centre, which is an
  interior point.
* `Skein.DiscCircle.isPreconnected_boundary_diff`: the boundary circle stays connected when a
  point is removed.
-/

open Set Manifold
open scoped Manifold ContDiff

namespace Skein.DiscCircle

/-- The centre of the disc. -/
noncomputable def centre : ClosedBall 2 :=
  ClosedBall.mk 0 (by simp)

/-- The centre of the disc is an interior point. -/
theorem isInteriorPoint_centre : (𝓡∂ 2).IsInteriorPoint centre := by
  rw [ClosedBall.isInteriorPoint_iff]
  change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < 1
  simp

/-- The horizontal diameter of the disc: its points with second coordinate `0`. -/
def diameter : Set (ClosedBall 2) :=
  {p | p.val 1 = 0}

/-- The centre of the disc lies on the diameter. -/
theorem centre_mem_diameter : centre ∈ diameter :=
  rfl

/-- The unit circle stays connected when one of its points is removed. -/
theorem isPreconnected_boundary_diff (x : ClosedBall 2)
    (hx : x ∈ (𝓡∂ 2).boundary (ClosedBall 2)) :
    IsPreconnected ((𝓡∂ 2).boundary (ClosedBall 2) \ {x}) := by
  rw [ClosedBall.boundary_eq] at hx ⊢
  have hx1 : ‖x.val‖ = 1 := hx
  have hsrc : IsPreconnected (stereographic hx1).source := by
    rw [← (stereographic hx1).symm_image_target_eq_source]
    exact (stereographic_target hx1 ▸ isPreconnected_univ).image _
      (stereographic hx1).continuousOn_symm
  have hι : Continuous fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      ClosedBall.mk y.1 (mem_sphere_zero_iff_norm.1 y.2).le :=
    Continuous.subtype_mk continuous_subtype_val _
  have himg : {p : ClosedBall 2 | ‖p.val‖ = 1} \ {x} =
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        ClosedBall.mk y.1 (mem_sphere_zero_iff_norm.1 y.2).le) '' (stereographic hx1).source := by
    rw [stereographic_source]
    ext p
    constructor
    · rintro ⟨hp, hpx⟩
      exact ⟨⟨p.val, mem_sphere_zero_iff_norm.2 hp⟩,
        fun h => hpx (ClosedBall.ext (Subtype.mk.inj (mem_singleton_iff.1 h))),
        ClosedBall.ext rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mem_sphere_zero_iff_norm.1 y.2,
        fun h => hy (Subtype.ext (congrArg ClosedBall.val (mem_singleton_iff.1 h)))⟩
  rw [himg]
  exact hsrc.image _ hι.continuousOn

end Skein.DiscCircle

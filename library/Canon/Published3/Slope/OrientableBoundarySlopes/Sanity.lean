/-
Tests for the boundary slopes of a knot that connected orientable surfaces realise.
-/
import Canon.Published3.Slope.OrientableBoundarySlopes
import Canon.Lemmas.Slope.TrefoilEssentialSlope
import Canon.Lemmas.Slope.UnknotEssentialSlope
import Canon.Slope.BoundarySlopeSet.Sanity

/-!
# Tests for the boundary slopes of orientable surfaces

The slopes are boundary slopes; the only one of the unknot is `0`, the slope of its spanning disc;
and `6` is one of the trefoil, the slope of its cabling annulus.
-/

namespace Published3.OrientableBoundarySlopesSanity

open Knot
open scoped Manifold OnePoint

/-- Property. The slopes are boundary slopes of the knot. -/
theorem orientableBoundarySlopes_subset
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    orientableBoundarySlopes K ⊆ boundarySlopes K := by
  rintro _ ⟨p, q, T, F, -, -, h, rfl⟩
  exact BoundarySlopeSet.Sanity.ofPair_mem_boundarySlopes_of_isSlopeSurface K T F p q h

/-- Value. The only slope of the unknot is `0`, the slope of its spanning disc. -/
theorem orientableBoundarySlopes_greatCircle :
    orientableBoundarySlopes SphereTube.greatCircle = {((0 : ℚ) : OnePoint ℚ)} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ?_)
  · rw [← BoundarySlopeSet.Sanity.boundarySlopes_greatCircle]
    exact orientableBoundarySlopes_subset _
  · have h := SphereTube.isBoundarySlopeOf_spanningDisc
    exact ⟨0, 1, SphereTube.tube 0, SphereTube.spanningDisc, h.1, h.2.1,
      SphereTube.isSlopeSurface_spanningDisc, by simp [Slope.ofPair]⟩

/-- Non-example. The slope `1/0` of the meridian is none of the unknot, although the exterior of the
unknot contains a connected orientable surface whose boundary circles are meridians: this annulus is
incompressible and not boundary-incompressible. -/
theorem infty_notMem_orientableBoundarySlopes_greatCircle :
    (∞ : OnePoint ℚ) ∉ orientableBoundarySlopes SphereTube.greatCircle ∧
      ∃ F : Set ↥(SphereTube.tube 0).exterior, IsConnected F ∧ Manifold3.IsTwoSided F ∧
        (SphereTube.tube 0).HasBoundarySlope (Manifold.sphereOrientation 3) F 1 0 := by
  refine ⟨?_, _, SphereTube.isConnected_preimage_crossSphere,
    SphereTube.isTwoSided_preimage_crossSphere, SphereTube.hasBoundarySlope_crossSphere⟩
  rw [orientableBoundarySlopes_greatCircle]
  simp

/-- Example. The cabling annulus of the trefoil `T(2, 3)` has the slope `6`. -/
theorem six_mem_orientableBoundarySlopes_trefoil (h : Int.gcd 2 3 = 1) :
    ((6 : ℚ) : OnePoint ℚ) ∈ orientableBoundarySlopes (torusKnot 2 3 h) := by
  have h6 := TorusKnotTube.isBoundarySlopeOf_cliffordAnnulus_two_three h
  exact ⟨6, 1, _, _, h6.1, h6.2.1,
    (TorusKnotTube.isSlopeSurface_cliffordAnnulus_two_three_iff h 6 1).2 (Or.inl ⟨rfl, rfl⟩),
    by simp [Slope.ofPair]⟩

/-- Property. The set tells the trefoil from the unknot. -/
theorem orientableBoundarySlopes_trefoil_ne_greatCircle (h : Int.gcd 2 3 = 1) :
    orientableBoundarySlopes (torusKnot 2 3 h) ≠
      orientableBoundarySlopes SphereTube.greatCircle := by
  intro he
  have h6 := six_mem_orientableBoundarySlopes_trefoil h
  rw [he, orientableBoundarySlopes_greatCircle, Set.mem_singleton_iff, OnePoint.coe_eq_coe] at h6
  norm_num at h6

end Published3.OrientableBoundarySlopesSanity

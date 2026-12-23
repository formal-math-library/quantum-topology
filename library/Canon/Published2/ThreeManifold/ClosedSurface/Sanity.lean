/-
Tests for closed orientable surfaces in 3-manifolds.
-/
import Canon.Lemmas.Manifold.KleinBottle
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.Manifold3.SurfaceCounterexamples
import Canon.Lemmas.NormalSurfaces.Counting.OrientationTransport
import Canon.Lemmas.NormalSurfaces.Orientation.AffineClass
import Canon.Lemmas.SingularHomology.StandardSurfaceClass
import Canon.Lemmas.SingularHomology.SurfaceClassEverywhere
import Canon.Lemmas.Surface.TypeCompact
import Canon.Manifold3.TwoSided.Sanity
import Canon.Published2.ThreeManifold.ClosedSurface
import Canon.TopManifold.Witnesses.ClosedSurface

/-!
# Tests for closed orientable surfaces in 3-manifolds

A two-sided closed surface of genus `g` is an example, such as the unit sphere of `ℝ³`.  The slice
`X × {u}` of `X × S¹` over a closed surface `X`, connected or not, is an example exactly when `X` is
orientable.  The Klein bottle, a one-sided torus and a plane are not.
-/

namespace Published2.ThreeManifold.Sanity

open scoped Manifold
open Set Metric Manifold3 TopManifold AlgebraicTopology CategoryTheory

/-- A two-sided copy of the closed orientable surface of genus `g` is a closed orientable
surface. -/
theorem isClosedOrientableSurface_of_isOfType {M : Type} [TopologicalSpace M] {S : Set M} {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (h2 : IsTwoSided S) : IsClosedOrientableSurface S := by
  have : ConnectedSpace S := hS.connectedSpace
  obtain ⟨α, h⟩ := exists_isSurfaceClass_of_isOfType
    (hS.of_homeomorph (Homeomorph.Set.univ S).symm)
  have : T2Space S :=
    have := h.1
    (Homeomorph.Set.univ S).t2Space
  have : CompactSpace S := isCompact_univ_iff.1 h.isCompact
  have hM := isClosedManifold_of_compactSpace
    (exists_planeChart_of_homeomorph (Homeomorph.Set.univ S) h.2.1)
  refine ⟨hM, (NormalSurfaces.nonempty_orientation_iff hM).2
    ⟨_, h.span_toRelative, fun x => ⟨univ, isOpen_univ, mem_univ x,
      (ZeroSetChart.toRelative ℤ (univᶜ : Set S) 2).hom α, fun y hy => ?_⟩⟩, h2⟩
  have e : ZeroSetChart.toRelative ℤ (univᶜ : Set S) 2 ≫
      homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) 2 =
        ZeroSetChart.toRelative ℤ ({y}ᶜ : Set S) 2 := by
    refine (ZeroSetChart.toRelative_naturality ℤ (ContinuousMap.id S) univᶜ {y}ᶜ
      (fun _ hz => compl_subset_compl.2 (singleton_subset_iff.2 hy) hz) 2).trans ?_
    rw [singularChainMap_id, HomologicalComplex.homologyMap_id, Category.id_comp]
  exact congrArg (fun f => f.hom α) e

/-- The unit sphere is a closed orientable surface in `ℝ³`. -/
theorem isClosedOrientableSurface_sphere :
    IsClosedOrientableSurface (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  isClosedOrientableSurface_of_isOfType isOfType_sphere TwoSidedSanity.isTwoSided_sphere

/-- The slice `X × {u}` of `X × S¹` over a closed surface `X`, connected or not, is a closed
orientable surface exactly when `X` is orientable. -/
theorem isClosedOrientableSurface_slice_iff {X : Type} [TopologicalSpace X]
    (hX : IsClosedManifold 2 X) (u : Circle) :
    IsClosedOrientableSurface ((univ : Set X) ×ˢ ({u} : Set Circle)) ↔
      Nonempty (TopManifold.Orientation 2 X) :=
  have e := prodSingletonHomeomorph X Circle u
  ⟨fun h => (NormalSurfaces.nonempty_orientation_congr e).1 h.orientable,
    fun h => ⟨hX.of_homeomorph e.symm, (NormalSurfaces.nonempty_orientation_congr e).2 h,
      Slice.isTwoSided_univ_prod_singleton_of_boundary_eq_empty
        (hX.prod isClosedManifold_circle).boundary_eq_empty u⟩⟩

/-- Two spheres in `(S² ⊔ S²) × S¹` are a closed orientable surface, which is not connected. -/
theorem isClosedOrientableSurface_two_spheres :
    IsClosedOrientableSurface ((univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ ({1} : Set Circle)) := by
  rw [isClosedOrientableSurface_slice_iff
    ((isClosedManifold_sphere 2).sum (isClosedManifold_sphere 2))]
  have h := Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 2)
    (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  rw [finrank_euclideanSpace_fin] at h
  exact h.1 ⟨(Manifold.sphereOrientation 2).sum (Manifold.sphereOrientation 2)⟩

/-- The empty subset is a closed orientable surface. -/
theorem isClosedOrientableSurface_empty {M : Type} [TopologicalSpace M] :
    IsClosedOrientableSurface (∅ : Set M) := by
  have hM : IsClosedManifold 2 (∅ : Set M) := isClosedManifold_of_isEmpty
  exact ⟨hM, (NormalSurfaces.nonempty_orientation_iff hM).2 ⟨fun x => x.2.elim, fun x => x.2.elim,
    fun x => x.2.elim⟩, TwoSidedSanity.isTwoSided_empty⟩

/-- A closed orientable surface lies in the interior of the 3-manifold. -/
theorem disjoint_boundary {M : Type} [TopologicalSpace M] {S : Set M}
    (h : IsClosedOrientableSurface S) : Disjoint S (TopManifold.boundary 3 M) := by
  rw [disjoint_left]
  intro x hx hb
  have hx' : (⟨x, hx⟩ : S) ∈ TopManifold.boundary 2 S := by
    have hS := (isClosedManifold_iff_isTopologicalManifold.1 h.isClosedManifold).1
    exact (TwoSidedSanity.mem_boundary_iff_of_isTwoSided h.isTwoSided ⟨x, hx⟩
      (hS.exists_halfSpace_chart _)).1 hb
  rw [h.isClosedManifold.boundary_eq_empty] at hx'
  exact hx'

/-- The Klein bottle in the product of a Klein bottle and a circle is two-sided, and it is not a
closed orientable surface. -/
theorem not_isClosedOrientableSurface_kleinBottle :
    ¬ IsClosedOrientableSurface
      ((univ : Set Manifold.KleinBottle) ×ˢ ({1} : Set Circle)) := by
  have : BoundarylessManifold (𝓡∂ 2) Manifold.KleinBottle :=
    ⟨fun x => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).2 fun h =>
      (Manifold.KleinBottle.boundary_eq_empty.subset h : x ∈ (∅ : Set _))⟩
  rw [isClosedOrientableSurface_slice_iff (isClosedManifold_iff_boundarylessManifold.2 this)]
  have h := Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡∂ 2) (M := Manifold.KleinBottle)
  rw [finrank_euclideanSpace_fin] at h
  exact h.not.1 Manifold.KleinBottle.not_isOrientable

/-- In the torus bundle of the reflection `(a, b) ↦ (a, b⁻¹)`, the torus swept out by the circle
`b = 1` of fixed points is one-sided, so it is not a closed orientable two-sided surface. -/
theorem not_isClosedOrientableSurface_oneSidedTorus :
    ¬ IsClosedOrientableSurface (OneSidedTorus.carrier (Homeomorph.refl (Circle × Circle))
      (MappingTorusB.mk ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)))) := fun h =>
  OneSidedTorus.not_isTwoSided_carrier (e := Homeomorph.refl (Circle × Circle))
    (MappingTorusB.isPresentation_mk _) (fun _ _ => rfl) h.isTwoSided

/-- A plane in `ℝ³` is not closed. -/
theorem not_isClosedOrientableSurface_plane :
    ¬ IsClosedOrientableSurface {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0} := by
  rw [← (Set.ext CoordPlane.mem_iff : coordPlane 3 2 = {x | x 2 = 0})]
  exact fun h => CoordPlane.not_isCompact
    (isCompact_iff_compactSpace.2 h.isClosedManifold.compactSpace)

end Published2.ThreeManifold.Sanity

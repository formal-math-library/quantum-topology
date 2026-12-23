/-
Tests for attached surfaces.
-/
import Canon.Published3.FourManifold.AttachedSurfaces
import Canon.TopologicalFour.Immersion.ClosedDisc
import Canon.TopologicalFour.Immersion.GenericImmersion

/-!
# Tests for `Published3.IsAttachedTo`

* The discs `z ↦ (z, i)` of `ℂ²`, of different heights `i`, are attached to the solid torus
  `S¹ × ℂ`, and so is the disc of height `0` to its own boundary circle.
* They are not attached to `ℂ²`, which contains their interiors, nor to the boundary circle of one
  of them, nor to the empty set.
* A generic immersion of a surface in a 4-manifold is attached to the boundary of the manifold.
* A surface without boundary is attached to the sets that it misses.
* The condition in two parts: the boundaries lie in the set, and the interiors miss it.
-/

namespace Published3.AttachedSurfacesSanity

open scoped Manifold
open TopologicalFour Set

/-- Example: the parallel discs `z ↦ (z, i)` are attached to the solid torus `S¹ × ℂ`. -/
theorem isAttachedTo_solidTorus :
    IsAttachedTo (𝓡∂ 2) (fun (i : ℕ) (z : ClosedDisc) => (z.val, (i : ℂ)))
      {p : ℂ × ℂ | ‖p.1‖ = 1} :=
  fun _ z => (ClosedDisc.isBoundaryPoint_iff z).symm

/-- Example: a disc is attached to its boundary circle. -/
theorem isAttachedTo_circle :
    IsAttachedTo (𝓡∂ 2) (fun (_ : Unit) (z : ClosedDisc) => (z.val, (0 : ℂ)))
      {p : ℂ × ℂ | ‖p.1‖ = 1 ∧ p.2 = 0} :=
  fun _ z => (and_iff_left rfl).trans (ClosedDisc.isBoundaryPoint_iff z).symm

/-- Non-example: a disc is not attached to a set that contains its interior. -/
theorem not_isAttachedTo_univ :
    ¬ IsAttachedTo (𝓡∂ 2) (fun (_ : Unit) (z : ClosedDisc) => (z.val, (0 : ℂ))) univ := by
  intro h
  have h0 := (ClosedDisc.isBoundaryPoint_iff (ClosedDisc.mk 0 (by simp))).1
    ((h () (ClosedDisc.mk 0 (by simp))).1 (mem_univ _))
  simp at h0

/-- Non-example: a disc is not attached to a set that misses it. -/
theorem not_isAttachedTo_empty :
    ¬ IsAttachedTo (𝓡∂ 2) (fun (_ : Unit) (z : ClosedDisc) => (z.val, (0 : ℂ))) ∅ := fun h =>
  (h () (ClosedDisc.mk 1 (by simp))).2 ((ClosedDisc.isBoundaryPoint_iff _).2 (by simp))

/-- Non-example: of two parallel discs only one is attached to its boundary circle. -/
theorem not_isAttachedTo_parallel :
    ¬ IsAttachedTo (𝓡∂ 2) (fun (i : ℕ) (z : ClosedDisc) => (z.val, (i : ℂ)))
      {p : ℂ × ℂ | ‖p.1‖ = 1 ∧ p.2 = 0} := by
  intro h
  have h1 := ((h 1 (ClosedDisc.mk 1 (by simp))).2
    ((ClosedDisc.isBoundaryPoint_iff _).2 (by simp))).2
  simp at h1

/-- A generic immersion of a surface in a 4-manifold is attached to the boundary. -/
theorem isAttachedTo_boundary {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {A : Type*} [TopologicalSpace A]
    [ChartedSpace H A] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    {f : A → M} (hf : IsGenericImmersion I f) :
    IsAttachedTo I (fun _ : Unit => f) ((𝓡∂ 4).boundary M) :=
  fun _ a => hf.isBoundaryPoint_iff a

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]
  [∀ i, ChartedSpace H (A i)] {M : Type*} {f : ∀ i, A i → M} {X : Set M}

/-- A surface is attached to a set when its boundary lies in the set and its interior misses it. -/
theorem isAttachedTo_iff : IsAttachedTo I f X ↔
    ∀ i, MapsTo (f i) (I.boundary (A i)) X ∧ MapsTo (f i) (I.interior (A i)) Xᶜ := by
  refine ⟨fun h i => ⟨fun a ha => (h i a).2 ha, fun a ha hX => ?_⟩, fun h i a => ⟨fun hX => ?_,
    fun ha => (h i).1 ha⟩⟩
  · exact (I.isInteriorPoint_iff_not_isBoundaryPoint a).1 ha ((h i a).1 hX)
  · by_contra ha
    exact (h i).2 ((I.isInteriorPoint_iff_not_isBoundaryPoint a).2 ha) hX

/-- Surfaces without boundary are attached to the sets that they miss. -/
theorem isAttachedTo_iff_of_boundaryless [∀ i, BoundarylessManifold I (A i)] :
    IsAttachedTo I f X ↔ ∀ i a, f i a ∉ X := by
  refine forall₂_congr fun i a => iff_false_right fun ha => ?_
  exact (I.isInteriorPoint_iff_not_isBoundaryPoint a).1 BoundarylessManifold.isInteriorPoint ha

end General

end Published3.AttachedSurfacesSanity

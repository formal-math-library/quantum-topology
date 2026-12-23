/-
Tests for small 3-manifolds in the form "every incompressible surface is boundary parallel".
-/
import Canon.Topology.ThreeManifold.Small
import Canon.Manifold3.Small.Sanity
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Manifold3.Models.TorusPointSum

/-!
# Tests for `ThreeManifold.IsSmall`

On 3-manifolds the notion agrees with `Manifold3.IsSmall`, which is stated for every space: a
surface obstructs smallness there exactly when it is an incompressible surface here and is not
boundary parallel.  A small space is a 3-manifold.  The plane, a point and the disjoint union of
the 3-torus and a point are not 3-manifolds, so they are not small, although every
incompressible surface of the plane and of a point is boundary parallel, there being none.

The incompressible surfaces are tested on explicit subsets of explicit spaces.  The sphere
`S² × {1}` of `S² × S¹` (it bounds no ball), the meridian disc `D² × {1}` of the solid torus
`D² × S¹` and the torus `(S¹ × S¹) × {1}` of the 3-torus are incompressible surfaces, and none
of them is boundary parallel, so these three spaces are not small.  The middle torus of the thickened
torus `T² × [0,1]` is an incompressible surface that is boundary parallel.  The round sphere
of `ℝ³` (it bounds a ball), the torus of radius `1 / 2` in the solid torus and the torus
`{‖z‖ = 1}` of the open solid torus (compressible), the Möbius band of the solid torus
(one-sided), a plane in `ℝ³` (not compact) and the empty set are not incompressible surfaces.

In a small 3-manifold every two-sided sphere bounds a ball or is boundary parallel, and every
two-sided properly embedded disc is isotopic into the boundary.  A small 3-manifold without
boundary is irreducible, and a small 3-manifold contains no essential torus.  Smallness is
invariant under homeomorphisms.  For the 3-sphere it comes down to the absence of
incompressible surfaces; no nonempty space is proved small here.
-/

namespace ThreeManifold

open Set Metric Topology Manifold3
open scoped Manifold

section Link

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- The surfaces that obstruct smallness in the sense of `Manifold3.IsSmall` are the
incompressible surfaces that are not boundary parallel. -/
theorem isObstruction_iff_isIncompressibleSurface_and :
    Manifold3.IsSmall.IsObstruction S ↔
      IsSmall.IsIncompressibleSurface S ∧ ¬ IsBoundaryParallel S :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h₆⟩,
    fun ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h₆⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

/-- A small space is a 3-manifold. -/
theorem IsSmall.isTopologicalManifold (h : IsSmall M) : TopManifold.IsTopologicalManifold 3 M :=
  h.1

/-- In a small 3-manifold every incompressible surface is boundary parallel. -/
theorem IsSmall.isBoundaryParallel (h : IsSmall M) (hS : IsSmall.IsIncompressibleSurface S) :
    IsBoundaryParallel S :=
  h.2 S hS

/-- The first form of the definition: a 3-manifold is small exactly when no surface in it is at
once incompressible and not boundary parallel. -/
theorem isSmall_iff_not_exists :
    IsSmall M ↔ TopManifold.IsTopologicalManifold 3 M ∧
      ¬ ∃ S : Set M, IsSmall.IsIncompressibleSurface S ∧ ¬ IsBoundaryParallel S := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro h ⟨S, hS, hpar⟩
    exact hpar (h S hS)
  · intro h S hS
    by_contra hpar
    exact h ⟨S, hS, hpar⟩

/-- The notion is the one of `Manifold3.IsSmall`, which is stated for every space, together with
the condition that the space is a 3-manifold. -/
theorem isSmall_iff_manifold3 :
    IsSmall M ↔ TopManifold.IsTopologicalManifold 3 M ∧ Manifold3.IsSmall M := by
  rw [isSmall_iff_not_exists]
  exact and_congr_right fun _ =>
    not_congr (exists_congr fun _ => isObstruction_iff_isIncompressibleSurface_and.symm)

/-- On a 3-manifold the notion is the one of `Manifold3.IsSmall`. -/
theorem isSmall_iff_manifold3_of_isTopologicalManifold
    (hM : TopManifold.IsTopologicalManifold 3 M) : IsSmall M ↔ Manifold3.IsSmall M := by
  rw [isSmall_iff_manifold3, and_iff_right hM]

/-- On a second countable Hausdorff space with an atlas of charts in the closed half-space of
`ℝ³`, a 3-manifold with boundary as Mathlib has them, the notion is the one of
`Manifold3.IsSmall`. -/
theorem isSmall_iff_manifold3_of_chartedSpace [SecondCountableTopology M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] : IsSmall M ↔ Manifold3.IsSmall M :=
  isSmall_iff_manifold3_of_isTopologicalManifold .of_chartedSpace

end Link

section Surfaces

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- An incompressible surface bounds no ball. -/
theorem IsSmall.IsIncompressibleSurface.not_boundsBall (h : IsSmall.IsIncompressibleSurface S) :
    ¬ BoundsBall S := by
  intro hb
  rcases h.2.2.2.2 with hi | ⟨-, hn⟩
  · exact not_isIncompressible_of_sphere (Slice.nonempty_homeomorph_sphere_of_boundsBall hb) hi
  · exact hn hb

/-- An incompressible surface satisfies the loop condition in its homotopy form: every circle on
it that bounds an embedded disc of `M` meeting it only in that circle is null-homotopic on it.
For a sphere this holds because a sphere is simply connected. -/
theorem IsSmall.IsIncompressibleSurface.forall_exists_extension
    (h : IsSmall.IsIncompressibleSurface S) (d : closedBall (0 : ℂ) 1 → M) (hd : IsEmbedding d)
    (hdS : d ⁻¹' S = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) :
    ∃ g : closedBall (0 : ℂ) 1 → M, Continuous g ∧ range g ⊆ S ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = d z := by
  rcases h.2.2.2.2 with hi | ⟨⟨e⟩, -⟩
  · exact hi.isLoopContractible d hd hdS
  · have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    refine isLoopContractible_of_forall_nullhomotopic (fun γ => ?_) d hd hdS
    have h₁ := (Surface.CurveSystem.nullhomotopic_of_simplyConnectedSpace
      ((e : C(S, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).comp γ)).comp_right
      (e.symm : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, S))
    have h₂ : (e.symm : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, S)).comp
        ((e : C(S, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).comp γ) = γ := by
      ext x
      simp
    rwa [h₂] at h₁

/-- A two-sided properly embedded 2-sphere is an incompressible surface exactly when it bounds
no ball. -/
theorem isIncompressibleSurface_iff_of_sphere
    (hS : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsSmall.IsIncompressibleSurface S ↔
      TopManifold.IsProperSubmanifold 3 2 S ∧ IsTwoSided S ∧ ¬ BoundsBall S := by
  obtain ⟨e⟩ := hS
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hc : CompactSpace S := e.symm.compactSpace
  have hconn : ConnectedSpace S := e.symm.surjective.connectedSpace e.symm.continuous
  constructor
  · intro h
    exact ⟨h.1, h.2.2.2.1, h.not_boundsBall⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, isCompact_iff_compactSpace.2 hc, isConnected_iff_connectedSpace.2 hconn, h₂,
      Or.inr ⟨⟨e⟩, h₃⟩⟩

/-- A surface other than a 2-sphere is an incompressible surface exactly when it is compact,
connected, two-sided, properly embedded and incompressible. -/
theorem isIncompressibleSurface_iff_of_not_sphere
    (hS : ¬ Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsSmall.IsIncompressibleSurface S ↔ TopManifold.IsProperSubmanifold 3 2 S ∧ IsCompact S ∧
      IsConnected S ∧ IsTwoSided S ∧ IsIncompressible S := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, hi | ⟨hs, -⟩⟩
    · exact ⟨h₁, h₂, h₃, h₄, hi⟩
    · exact (hS hs).elim
  · rintro ⟨h₁, h₂, h₃, h₄, hi⟩
    exact ⟨h₁, h₂, h₃, h₄, Or.inl hi⟩

end Surfaces

section Examples

/-- The sphere `S² × {1}` of `S² × S¹` is an incompressible surface: it bounds no ball. -/
theorem isIncompressibleSurface_sphere_slice (c : EuclideanSpace ℝ (Fin 3)) (hc : c = 0) :
    IsSmall.IsIncompressibleSurface {p : sphere c 1 × Circle | p.2 = 1} :=
  (isObstruction_iff_isIncompressibleSurface_and.1 (isObstruction_sphere_slice c hc)).1

/-- The sphere `S² × {1}` of `S² × S¹` is not boundary parallel: `S² × S¹` has no boundary. -/
theorem not_isBoundaryParallel_sphere_slice (c : EuclideanSpace ℝ (Fin 3)) (hc : c = 0) :
    ¬ IsBoundaryParallel {p : sphere c 1 × Circle | p.2 = 1} :=
  (isObstruction_iff_isIncompressibleSurface_and.1 (isObstruction_sphere_slice c hc)).2

/-- The meridian disc `D² × {1}` of the solid torus `D² × S¹` is an incompressible surface: a
properly embedded two-sided disc, with boundary on the boundary torus, that cannot be pushed
into the boundary torus. -/
theorem isIncompressibleSurface_solidTorus_disc (z : ℂ) (hz : z = 0) :
    IsSmall.IsIncompressibleSurface {p : closedBall z 1 × Circle | p.2 = 1} :=
  (isObstruction_iff_isIncompressibleSurface_and.1 (isObstruction_solidTorus_disc z hz)).1

/-- The meridian disc `D² × {1}` of the solid torus `D² × S¹` is not boundary parallel: its
boundary circle bounds no disc in the boundary torus. -/
theorem not_isBoundaryParallel_solidTorus_disc (z : ℂ) (hz : z = 0) :
    ¬ IsBoundaryParallel {p : closedBall z 1 × Circle | p.2 = 1} :=
  (isObstruction_iff_isIncompressibleSurface_and.1 (isObstruction_solidTorus_disc z hz)).2

/-- The torus `(S¹ × S¹) × {1}` of the 3-torus is an incompressible surface. -/
theorem isIncompressibleSurface_torus_slice :
    IsSmall.IsIncompressibleSurface {p : (Circle × Circle) × Circle | p.2 = 1} :=
  (isObstruction_iff_isIncompressibleSurface_and.1 isObstruction_torus_slice).1

/-- The torus `(S¹ × S¹) × {1}` of the 3-torus is not boundary parallel: the 3-torus has no
boundary. -/
theorem not_isBoundaryParallel_torus_slice :
    ¬ IsBoundaryParallel {p : (Circle × Circle) × Circle | p.2 = 1} :=
  (isObstruction_iff_isIncompressibleSurface_and.1 isObstruction_torus_slice).2

/-- The middle torus `T² × {1 / 2}` of the thickened torus `T² × [0,1]` is an incompressible
surface, and it is boundary parallel, as smallness asks of every incompressible surface. -/
theorem isIncompressibleSurface_middleTorus_and_isBoundaryParallel :
    IsSmall.IsIncompressibleSurface
        {p : (Circle × Circle) × unitInterval | (p.2 : ℝ) = 1 / 2} ∧
      IsBoundaryParallel {p : (Circle × Circle) × unitInterval | (p.2 : ℝ) = 1 / 2} := by
  obtain ⟨c, hc, hT⟩ := LevelTorus.exists_collar_level_half (F := Circle × Circle)
  obtain ⟨h1, h2, hconn, he⟩ := collaredTorus hc
  rw [hT] at h1 h2 hconn he
  exact ⟨⟨h1, (isClosed_eq (by fun_prop) continuous_const).isCompact, hconn, h2,
    Or.inl (LevelTorus.isLoopIncompressible_level_half.isIncompressible_of_torus
      (TopManifold.isTopologicalManifold_torus.prod_one
        TopManifold.isTopologicalManifold_unitInterval) he)⟩,
    LevelTorus.isBoundaryParallel_level_half⟩

/-- The round unit sphere of `ℝ³` is not an incompressible surface: it bounds a ball. -/
theorem not_isIncompressibleSurface_unit_sphere (c : EuclideanSpace ℝ (Fin 3)) (hc : c = 0) :
    ¬ IsSmall.IsIncompressibleSurface (sphere c 1) := by
  subst hc
  exact fun h => h.not_boundsBall Slice.boundsBall_sphere

/-- The torus of radius `1 / 2` in the solid torus `D² × S¹` is not an incompressible surface: a
meridian disc compresses it. -/
theorem not_isIncompressibleSurface_innerTorus (z : ℂ) (hz : z = 0) :
    ¬ IsSmall.IsIncompressibleSurface {p : closedBall z 1 × Circle | ‖(p.1 : ℂ)‖ = 1 / 2} := by
  subst hz
  exact fun h => InnerTorus.not_isLoopContractible h.forall_exists_extension

/-- The torus `{‖z‖ = 1}` of the open solid torus `ℂ × S¹` is not an incompressible surface: the
disc `{‖z‖ ≤ 1} × {1}` compresses it. -/
theorem not_isIncompressibleSurface_standardTorus :
    ¬ IsSmall.IsIncompressibleSurface {p : ℂ × Circle | ‖p.1‖ = 1} := fun h =>
  StandardTorus.not_isLoopContractible h.forall_exists_extension

/-- The Möbius band `{(r u, u²)}` of the solid torus `D² × S¹` is not an incompressible surface
in the sense used here: it is one-sided. -/
theorem not_isIncompressibleSurface_moebiusBand (z : ℂ) (hz : z = 0) :
    ¬ IsSmall.IsIncompressibleSurface {p : closedBall z 1 × Circle |
      ((p.1 : ℂ), p.2) ∈ range fun q : ℝ × Circle => ((q.1 : ℂ) * (q.2 : ℂ), q.2 ^ 2)} := by
  subst hz
  exact fun h => not_isTwoSided_moebiusBandIn_closedBall h.2.2.2.1

/-- A plane in `ℝ³` is not an incompressible surface in the sense used here: it is not
compact. -/
theorem not_isIncompressibleSurface_plane :
    ¬ IsSmall.IsIncompressibleSurface {y : EuclideanSpace ℝ (Fin 3) | y 2 = 0} := by
  have hset : {y : EuclideanSpace ℝ (Fin 3) | y 2 = 0} = TopManifold.coordPlane 3 2 := by
    ext y
    constructor
    · intro h i hi
      have hi2 : i = 2 := Fin.ext (by have := i.2; simp only [Fin.val_two]; omega)
      rw [hi2]
      exact h
    · intro h
      exact h 2 le_rfl
  rw [hset]
  exact fun h => TopManifold.not_isCompact_coordPlane (n := 3) (k := 2) (by norm_num) h.2.1

/-- The empty set is not an incompressible surface: it is not connected. -/
theorem not_isIncompressibleSurface_empty {M : Type*} [TopologicalSpace M] :
    ¬ IsSmall.IsIncompressibleSurface (∅ : Set M) := fun h => h.2.2.1.nonempty.ne_empty rfl

end Examples

section NotSmall

/-- The product `S² × S¹` is not small: the sphere `S² × {1}` bounds no ball, and there is no
boundary for it to be parallel into. -/
theorem not_isSmall_sphere_prod_circle (c : EuclideanSpace ℝ (Fin 3)) (hc : c = 0) :
    ¬ IsSmall (sphere c 1 × Circle) := fun h =>
  not_isBoundaryParallel_sphere_slice c hc (h.2 _ (isIncompressibleSurface_sphere_slice c hc))

/-- The solid torus `D² × S¹` is not small: its meridian disc, a surface with boundary, is
incompressible and not boundary parallel. -/
theorem not_isSmall_solidTorus (z : ℂ) (hz : z = 0) : ¬ IsSmall (closedBall z 1 × Circle) :=
  fun h =>
    not_isBoundaryParallel_solidTorus_disc z hz
      (h.2 _ (isIncompressibleSurface_solidTorus_disc z hz))

/-- The 3-torus is not small: the torus `(S¹ × S¹) × {1}` is incompressible. -/
theorem not_isSmall_torus_prod_circle : ¬ IsSmall ((Circle × Circle) × Circle) := fun h =>
  not_isBoundaryParallel_torus_slice (h.2 _ isIncompressibleSurface_torus_slice)

/-- These three spaces are 3-manifolds: it is an incompressible surface that is not boundary
parallel, and not the space, that keeps each of them from being small. -/
theorem isTopologicalManifold_not_small_examples :
    TopManifold.IsTopologicalManifold 3 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) ∧
      TopManifold.IsTopologicalManifold 3 (closedBall (0 : ℂ) 1 × Circle) ∧
      TopManifold.IsTopologicalManifold 3 ((Circle × Circle) × Circle) :=
  ⟨TopManifold.isTopologicalManifold_sphere.prod (k := 2) (m := 1)
      TopManifold.exists_chart_circle,
    TopManifold.isTopologicalManifold_solidTorus, TopManifold.isTopologicalManifold_threeTorus⟩

end NotSmall

section NotManifold

/-- The plane `ℝ²` contains no incompressible surface: a surface of a space has 3-dimensional
charts of the space at its points, and no point of the plane has one. -/
theorem not_isIncompressibleSurface_of_plane (S : Set (EuclideanSpace ℝ (Fin 2))) :
    ¬ IsSmall.IsIncompressibleSurface S := by
  intro h
  obtain ⟨x, hx⟩ := h.2.2.1.nonempty
  rcases h.1.2.2 x hx with ⟨Φ, hxs, -⟩ | ⟨-, Φ, hxs, -⟩
  · have hfin := Brouwer.finrank_eq_of_mem_source (𝓡 2) (𝓡 3)
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))) Φ (mem_univ _) hxs
    simp at hfin
  · have hfin := Brouwer.finrank_eq_of_mem_source (𝓡 2) (𝓡∂ 3)
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))) Φ (mem_univ _) hxs
    simp at hfin

/-- Every incompressible surface of the plane `ℝ²` is boundary parallel, since there is
none. -/
theorem forall_isBoundaryParallel_plane (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hS : IsSmall.IsIncompressibleSurface S) : IsBoundaryParallel S :=
  (not_isIncompressibleSurface_of_plane S hS).elim

/-- The plane `ℝ²` is not small: it is a surface, not a 3-manifold. -/
theorem not_isSmall_plane : ¬ IsSmall (EuclideanSpace ℝ (Fin 2)) := fun h => by
  have := TopManifold.isTopologicalManifold_euclideanSpace_iff.1 h.1
  omega

/-- A point is not small: it is not a 3-manifold. -/
theorem not_isSmall_point : ¬ IsSmall Unit := fun h =>
  TopManifold.not_isTopologicalManifold_of_discreteTopology h.1

/-- The disjoint union of the 3-torus and a point is not small: its isolated point has no
chart. -/
theorem not_isSmall_torusPointSum : ¬ IsSmall TorusPointSum := fun h =>
  TorusPointSum.not_isTopologicalManifold h.1

/-- A space that is not second countable is not small: the disjoint union of uncountably many
copies of the 3-sphere is an example. -/
theorem not_isSmall_of_not_secondCountableTopology {M : Type*} [TopologicalSpace M]
    (hM : ¬ SecondCountableTopology M) : ¬ IsSmall M := fun h =>
  hM h.1.secondCountableTopology

/-- A space that is not Hausdorff is not small. -/
theorem not_isSmall_of_not_t2Space {M : Type*} [TopologicalSpace M] (hM : ¬ T2Space M) :
    ¬ IsSmall M := fun h =>
  hM h.1.t2Space

end NotManifold

section Properties

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- In a small 3-manifold every two-sided embedded 2-sphere bounds a ball or is boundary
parallel. -/
theorem IsSmall.boundsBall_or_isBoundaryParallel (h : IsSmall M) {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hb : IsTwoSided S)
    (he : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    BoundsBall S ∨ IsBoundaryParallel S := by
  by_contra hcon
  rw [not_or] at hcon
  exact hcon.2 (h.2 S ((isIncompressibleSurface_iff_of_sphere he).2 ⟨hS, hb, hcon.1⟩))

/-- In a small 3-manifold every two-sided properly embedded disc is isotopic into the
boundary. -/
theorem IsSmall.isIsotopicIntoBoundary_of_disc (h : IsSmall M) {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hb : IsTwoSided S)
    (he : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1)) : IsIsotopicIntoBoundary S :=
  (isSmall_iff_manifold3.1 h).2.isIsotopicIntoBoundary_of_disc h.1 hS hb he

/-- A small 3-manifold without boundary is irreducible: a two-sided sphere bounding no ball
would be an incompressible surface, and nothing is boundary parallel there. -/
theorem IsSmall.isIrreducible (h : IsSmall M) (hB : TopManifold.boundary 3 M = ∅) :
    IsIrreducible M :=
  have := h.1.t2Space
  (isSmall_iff_manifold3.1 h).2.isIrreducible hB

/-- A small 3-manifold contains no essential torus. -/
theorem IsSmall.not_isEssentialTorus (h : IsSmall M) (T : Set M) : ¬ IsEssentialTorus T :=
  have := h.1.t2Space
  (isSmall_iff_manifold3.1 h).2.not_isEssentialTorus T

/-- In a space without boundary nothing is boundary parallel: such a space is small exactly when
it is a 3-manifold that contains no incompressible surface. -/
theorem isSmall_iff_of_boundary_eq_empty (hB : TopManifold.boundary 3 M = ∅) :
    IsSmall M ↔ TopManifold.IsTopologicalManifold 3 M ∧
      ¬ ∃ S : Set M, IsSmall.IsIncompressibleSurface S := by
  rw [isSmall_iff_not_exists]
  refine and_congr_right fun _ =>
    not_congr (exists_congr fun S => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩)
  rw [isBoundaryParallel_iff_eq_empty_of_boundary_eq_empty hB]
  exact h.2.2.1.nonempty.ne_empty

/-- Smallness is invariant under homeomorphisms. -/
theorem isSmall_iff_of_homeomorph (e : M ≃ₜ N) : IsSmall M ↔ IsSmall N := by
  rw [isSmall_iff_manifold3, isSmall_iff_manifold3]
  exact and_congr ⟨fun h => h.of_homeomorph e, fun h => h.of_homeomorph e.symm⟩
    (Manifold3.isSmall_iff_of_homeomorph e)

/-- The 3-sphere: by Alexander's theorem every two-sided 2-sphere in it bounds a ball, and it has
no boundary, so it is small exactly when it contains no compact, connected, two-sided
incompressible surface. -/
theorem isSmall_threeSphere_iff (c : EuclideanSpace ℝ (Fin 4)) (hc : c = 0) :
    IsSmall (sphere c 1) ↔ ¬ ∃ S : Set (sphere c 1), TopManifold.IsProperSubmanifold 3 2 S ∧
      IsCompact S ∧ IsConnected S ∧ IsTwoSided S ∧ IsIncompressible S := by
  subst hc
  rw [isSmall_iff_manifold3_of_isTopologicalManifold .of_chartedSpace_euclideanSpace]
  exact Manifold3.isSmall_threeSphere_iff 0 rfl

end Properties

end ThreeManifold

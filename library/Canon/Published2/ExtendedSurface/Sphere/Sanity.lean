/-
Tests for the 2-sphere as an extended surface.
-/
import Canon.Lemmas.Bordism.CircleChart
import Canon.Lemmas.Bordism.SpaceBall
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Published2.ExtendedSurface.Sphere

/-!
# Tests for `Canon.Published2.ExtendedSurface.Sphere`

The first cohomology of the sphere vanishes, so the Lagrangian subspace is the whole cohomology
and the sphere is an extended surface in one way only.

The sphere has the outward-normal-first orientation: at the point `e₀` the vectors `e₁, e₂` are
positively oriented, and the closed unit ball, with the orientation of space, is a bordism from
the empty surface to the sphere.

It is neither the empty surface nor a torus.
-/

namespace Published2.ExtendedSurface.SphereSanity

open BordismB AlgebraicTopology Module
open scoped Manifold ContDiff

/-- The first real cohomology of the extended sphere vanishes. -/
theorem subsingleton_singularCohomology_sphere :
    Subsingleton (singularCohomologyB ℝ sphere.surface.carrier ℝ 1) :=
  subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl

/-- The Lagrangian subspace of the extended sphere is the whole first cohomology. -/
theorem lagrangian_sphere_eq_top : sphere.lagrangian = ⊤ :=
  have := subsingleton_singularCohomology_sphere
  Subsingleton.elim _ _

/-- An extended surface with the surface of the extended sphere is the extended sphere: there is
only one Lagrangian subspace. -/
theorem eq_sphere_of_surface_eq {S : BordismB.ExtendedSurface} (h : S.surface = sphere.surface) :
    S = sphere := by
  obtain ⟨M, L, hL⟩ := S
  obtain rfl : M = sphere.surface := h
  have := subsingleton_singularCohomology_sphere
  obtain rfl : L = sphere.lagrangian := Subsingleton.elim _ _
  rfl

/-- At the point `e₀` of the sphere the tangent vectors `e₁, e₂`, in this order, are a positively
oriented basis. -/
theorem exists_basis_orientation_eq : ∃ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
    (x : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 0 1 ∧
      (∀ j : Fin 2, mvfderiv (𝓡 2) (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) x
          (b (finCongr finrank_euclideanSpace_fin.symm j)) = EuclideanSpace.single j.succ 1) ∧
      b.orientation = sphere.surface.orientation.toFun x := by
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨b, hb⟩ := Manifold.exists_basis_mvfderiv_coe_sphere_eq_single 2 x rfl
  exact ⟨x, b, rfl, hb,
    Manifold.basis_orientation_eq_sphereOrientation_of_eq_single 2 x rfl b hb⟩

/-- The extended sphere bounds the unit ball: there is a bordism from the empty surface to the
sphere with an orientation-preserving identification with the closed unit ball of space, under
which the outgoing end is the unit sphere. -/
theorem exists_ball :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 2) sphere.surface)
      (ι : W.carrier → EuclideanSpace ℝ (Fin 3)), Manifold.IsSmoothDomain (𝓡∂ 3) ι ∧
      W.orientation.Preserves (Manifold.Orientation.euclidean 3) ι ∧
      Set.range ι = Metric.closedBall 0 1 ∧
      ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ι (W.outCollar (Manifold.halfLineMk 0, z)) = z :=
  exists_spaceBall

/-- The extended sphere has a point, so it is not the empty extended surface. -/
theorem nonempty_sphere : Nonempty sphere.surface.carrier :=
  ClosedOrientedManifold.nonempty_sphere_carrier 2

/-- The extended sphere is not homeomorphic to a torus. -/
theorem isEmpty_homeomorph_torus :
    IsEmpty (sphere.surface.carrier ≃ₜ flatTorusExtended.surface.carrier) := by
  refine ⟨fun e => ?_⟩
  have := subsingleton_singularCohomology_sphere
  refine Manifold.FlatTorus.windingClassTwo_ne_zero (R := ℝ) ?_
  have h := (singularCohomologyB.equivOfHomotopyEquiv ℝ ℝ 1 e.toHomotopyEquiv).injective
  exact h (Subsingleton.elim _ _)

end Published2.ExtendedSurface.SphereSanity

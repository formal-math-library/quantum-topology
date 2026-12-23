import Canon.Topology.Knot.StringLink.Monoid.Marking
import Canon.Topology.Knot.StringLink.Monoid.Core.Widening.FurtherChecks2
import Canon.Manifold.Models.ClosedBall
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for markings of surfaces

Examples in the plane and in the closed disc, and families of points that no marking has: points
of the boundary and repeated points.
-/

namespace SurfaceMarking

open Set unitInterval
open scoped Manifold ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓢 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- Different indices have different marked points. -/
theorem marked_points_distinct (x : SurfaceMarking 𝓢 S n) {i j : Fin n} (h : i ≠ j) :
    x.point i ≠ x.point j := fun e => by
  obtain ⟨q, q_injective, q_centre⟩ := x.exists_squares
  rw [← q_centre i, ← q_centre j] at e
  exact h (Prod.mk.inj (q_injective e)).1

/-- On a Hausdorff surface, possibly with boundary, the families of points of markings are
exactly the families of distinct interior points. -/
theorem exists_marking_iff_of_surface [T2Space S] (hE : Module.finrank ℝ E = 2) (p : Fin n → S) :
    (∃ x : SurfaceMarking 𝓢 S n, x.point = p) ↔
      Function.Injective p ∧ ∀ i, p i ∈ 𝓢.interior S :=
  exists_point_eq_iff (Module.one_lt_rank_of_one_lt_finrank (by omega)) p

/-- The plane can be marked at the two points `0` and `1`. -/
theorem exists_plane_marking :
    ∃ x : SurfaceMarking 𝓘(ℝ, ℂ) ℂ 2, x.point = ![0, 1] := by
  refine (exists_marking_iff_of_surface Complex.finrank_real_complex _).2 ⟨?_, fun i => ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [ModelWithCorners.interior_eq_univ]
    exact mem_univ _

/-- The closed disc can be marked at its centre. -/
theorem exists_disc_marking :
    ∃ x : SurfaceMarking (𝓡∂ 2) (Manifold.ClosedBall 2) 1,
      x.point 0 = Manifold.ClosedBall.mk 0 (by simp) := by
  obtain ⟨x, hx⟩ := (exists_marking_iff_of_surface (𝓢 := 𝓡∂ 2) (S := Manifold.ClosedBall 2)
    (by simp) fun _ : Fin 1 => Manifold.ClosedBall.mk 0 (by simp)).2
    ⟨Function.injective_of_subsingleton _, fun _ =>
      (Manifold.ClosedBall.isInteriorPoint_iff _).2 (by simp [Manifold.ClosedBall.val_mk])⟩
  exact ⟨x, congrFun hx 0⟩

/-- A point of the boundary circle of the closed disc is no marked point. -/
theorem not_exists_marking_on_boundary :
    ¬ ∃ x : SurfaceMarking (𝓡∂ 2) (Manifold.ClosedBall 2) 1, ‖(x.point 0).val‖ = 1 := by
  rintro ⟨x, hx⟩
  exact ((Manifold.ClosedBall.isInteriorPoint_iff _).1 (x.point_mem_interior 0)).ne hx

/-- The same point cannot be marked twice. -/
theorem not_exists_marking_repeated (p : ℂ) :
    ¬ ∃ x : SurfaceMarking 𝓘(ℝ, ℂ) ℂ 2, x.point = ![p, p] := by
  rintro ⟨x, hx⟩
  exact marked_points_distinct x (i := 0) (j := 1) (by decide) (by simp [hx])

/-- In half-space no marked point lies on the bounding plane, although squares in that plane
exist. -/
theorem not_exists_marking_on_halfSpace_boundary :
    ¬ ∃ x : SurfaceMarking (𝓡∂ 3) (EuclideanHalfSpace 3) 1, (x.point 0).val 0 = 0 := by
  rintro ⟨x, hx⟩
  have h := x.point_mem_interior 0
  rw [ModelWithCorners.interior, mem_ofPred_eq, ModelWithCorners.IsInteriorPoint,
    interior_range_modelWithCornersEuclideanHalfSpace] at h
  simp [chartAt_self_eq, hx] at h

end SurfaceMarking

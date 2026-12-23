/-
Tests for the self-intersection number.
-/
import Canon.TopologicalFour.Immersion.SelfIntersection
import Canon.Lemmas.TopologicalFour.Immersion.WhitneySphereSign

/-!
# Tests for the self-intersection number

* The Whitney sphere, with one double point, has `μ = 1` for the standard orientations and `-1`
  for the opposite orientation of the half-space, while `λ(f, f) = 2` counts both orders.
* An injective map has `μ = 0`.
* The pairs `(a, a)` never count, so `μ` is half the intersection number of `f` with itself; it
  does not change when the orientation of the surface is reversed.
-/

namespace TopologicalFour.SelfIntersectionTests

open HalfSpaceModels
open scoped Manifold
open Module

section General

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) 1 M]

/-- A point paired with itself has sign `0`, so it makes no difference to leave the diagonal
out. -/
theorem intersectionSign_diagonal (oA : Manifold.Orientation I A)
    (oM : Manifold.Orientation (𝓡∂ 4) M) (f : A → M) (a : A) :
    Manifold.intersectionSign oA oA oM f f a a = 0 := by
  refine Manifold.intersectionSign_of_not_bijective fun h => ?_
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have h1 : ((u, -u) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = 0 := by
    refine h.1 ?_
    rw [map_zero, Manifold.sumDeriv_apply]
    exact (congrArg _ (map_neg _ u)).trans (add_neg_cancel _)
  simpa [u] using congrArg
    (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => p.1 0) h1

/-- `μ` is half the intersection number of the map with itself. -/
theorem selfIntersectionNumber_eq_intersectionNumber_div_two (oA : Manifold.Orientation I A)
    (oM : Manifold.Orientation (𝓡∂ 4) M) (f : A → M) :
    selfIntersectionNumber oA oM f = Manifold.intersectionNumber oA oA oM f f / 2 := by
  classical
  unfold selfIntersectionNumber Manifold.intersectionNumber
  congr 1
  refine (finsum_set_coe_eq_finsum_mem {p : A × A | p.1 ≠ p.2}
    (f := fun p => Manifold.intersectionSign oA oA oM f f p.1 p.2)).trans (finsum_congr fun p => ?_)
  by_cases h : p.1 = p.2
  · obtain ⟨a, b⟩ := p
    obtain rfl : a = b := h
    simp [intersectionSign_diagonal]
  · exact finsum_eq_if.trans (if_pos h)

/-- An injective map has no double points, so `μ = 0`. -/
theorem selfIntersectionNumber_of_injective (oA : Manifold.Orientation I A)
    (oM : Manifold.Orientation (𝓡∂ 4) M) {f : A → M} (hf : Function.Injective f) :
    selfIntersectionNumber oA oM f = 0 := by
  unfold selfIntersectionNumber
  rw [finsum_eq_zero_of_forall_eq_zero fun p : {p : A × A // p.1 ≠ p.2} =>
    Manifold.intersectionSign_of_ne fun h => p.2 (hf h)]
  rfl

/-- `μ` does not depend on the orientation of the surface. -/
theorem selfIntersectionNumber_neg_surface (oA : Manifold.Orientation I A)
    (oM : Manifold.Orientation (𝓡∂ 4) M) (f : A → M) :
    selfIntersectionNumber (-oA) oM f = selfIntersectionNumber oA oM f := by
  unfold selfIntersectionNumber
  congr 1
  refine finsum_congr fun p => ?_
  rw [Manifold.intersectionSign_neg_left, Manifold.intersectionSign_neg_right, neg_neg]

end General

section Whitney

attribute [local instance] HalfSpaceModels.fact_finrank

theorem intersectionNumber_whitneySphere :
    Manifold.intersectionNumber (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
      halfSpaceOrientation whitneySphere whitneySphere = 2 := by
  classical
  rw [Manifold.intersectionNumber_eq_sum _ _ _ _ _
    {(northPole, southPole), (southPole, northPole)} fun p hp => ?_]
  · rw [Finset.sum_pair fun h => northPole_ne_southPole (Prod.mk.injEq .. ▸ h).1,
      intersectionSign_whitneySphere_poles.1, intersectionSign_whitneySphere_poles.2]
    rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    rw [intersectionSign_whitneySphere, if_neg hp.1, if_neg hp.2]

/-- Value: the Whitney sphere has one positive double point. -/
theorem selfIntersectionNumber_whitneySphere :
    selfIntersectionNumber (Manifold.sphereOrientation 2) halfSpaceOrientation whitneySphere =
      1 := by
  rw [selfIntersectionNumber_eq_intersectionNumber_div_two, intersectionNumber_whitneySphere]
  rfl

/-- Value: for the opposite orientation of the half-space the double point is negative. -/
theorem selfIntersectionNumber_whitneySphere_neg :
    selfIntersectionNumber (Manifold.sphereOrientation 2) (-halfSpaceOrientation) whitneySphere =
      -1 := by
  rw [selfIntersectionNumber_eq_intersectionNumber_div_two, Manifold.intersectionNumber_neg_target,
    intersectionNumber_whitneySphere]
  rfl

/-- Value: `λ(f, f) = 2 μ(f)` for the Whitney sphere. -/
theorem intersectionNumber_eq_two_mul_selfIntersectionNumber :
    Manifold.intersectionNumber (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
        halfSpaceOrientation whitneySphere whitneySphere =
      2 * selfIntersectionNumber (Manifold.sphereOrientation 2) halfSpaceOrientation
        whitneySphere := by
  rw [intersectionNumber_whitneySphere, selfIntersectionNumber_whitneySphere]
  rfl

end Whitney

end TopologicalFour.SelfIntersectionTests

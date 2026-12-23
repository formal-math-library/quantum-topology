/-
Ideal triangles of the Klein model.
-/
import Canon.Lemmas.Hyperbolic.KleinPointSphere
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Polygon
import Canon.ThreeDIndex.Invariance.Proofs.Transport.Cells
import Mathlib.Analysis.Convex.Combination

/-!
# Ideal triangles

The points at infinity lie on a strictly convex surface, so up to three of them are affinely
independent.  Hence the hulls of subsets of three or fewer meet in the hull of the common points.

## Main results

* `SpineCalculus.affineIndependent_kleinPoint`: three points at infinity span a triangle.
* `SpineCalculus.convexHull_kleinPoint_inter_subset`: sub-hulls of a triangle meet in a face.
* `SpineCalculus.exists_triangle_coord`: the barycentric coordinate of one vertex.
-/

noncomputable section

open Set Hyperbolic
open scoped Classical

namespace SpineCalculus

/-- Different points at infinity give different points of the sphere, of scalar product less than
one. -/
theorem sum_mul_kleinPoint_lt_one {p q : OnePoint ℂ} (h : kleinPoint p ≠ kleinPoint q) :
    ∑ i, kleinPoint p i * kleinPoint q i < 1 := by
  have hp := sum_sq_kleinPoint p
  have hq := sum_sq_kleinPoint q
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have hpos : 0 < ∑ i, (kleinPoint p i - kleinPoint q i) ^ 2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg _)
      ⟨j, Finset.mem_univ j, by positivity [sub_ne_zero.2 hj]⟩
  simp only [Fin.sum_univ_three] at hpos ⊢
  nlinarith

/-- The points at infinity are in convex position in the Klein model. -/
theorem isConvexPosition_kleinPoint (C : Finset (OnePoint ℂ)) :
    Regular.IsConvexPosition (C.image kleinPoint) := by
  intro x hx hmem
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
  have hlin : IsLinearMap ℝ fun y : Fin 3 → ℝ => ∑ i, kleinPoint p i * y i :=
    ⟨fun u w => by simp [mul_add, Finset.sum_add_distrib],
      fun c u => by simp [Finset.mul_sum, mul_left_comm]⟩
  have hlt := convexHull_min ?_ (convex_halfSpace_lt hlin 1) hmem
  · have hp := sum_sq_kleinPoint p
    simp only [mem_ofPred_eq, Fin.sum_univ_three] at hlt
    nlinarith
  · rintro y ⟨hy, hne⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact sum_mul_kleinPoint_lt_one (Ne.symm hne)

/-- **Three points at infinity span a triangle.** -/
theorem affineIndependent_kleinPoint {C : Finset (OnePoint ℂ)} (hC : C.card ≤ 3) :
    AffineIndependent ℝ ((↑) : C.image kleinPoint → Fin 3 → ℝ) :=
  (isConvexPosition_kleinPoint C).affineIndependent_of_card subset_rfl
    (Finset.card_image_le.trans hC)

/-- The coordinate of a vertex of an ideal triangle: one there, zero at the other vertices. -/
theorem exists_triangle_coord {G : Finset (OnePoint ℂ)} (hG : G.card ≤ 3)
    {r : OnePoint ℂ} (hr : r ∈ G) :
    ∃ f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ, f (kleinPoint r) = 1 ∧
      ∀ p ∈ G, p ≠ r → f (kleinPoint p) = 0 := by
  obtain ⟨f, hf⟩ := Regular.exists_affine_eqOn (affineIndependent_kleinPoint hG)
    fun y => if y = kleinPoint r then (1 : ℝ) else 0
  refine ⟨f, ?_, fun p hp hne => ?_⟩
  · rw [hf _ (Finset.mem_image_of_mem _ hr), if_pos rfl]
  · rw [hf _ (Finset.mem_image_of_mem _ hp), if_neg fun e => hne (kleinPoint_injective e)]

/-- **The hulls of subsets of a small set meet in that of the common points.** -/
theorem convexHull_kleinPoint_inter_subset {C A B : Set (OnePoint ℂ)} (hfin : C.Finite)
    (hcard : C.ncard ≤ 3) (hA : A ⊆ C) (hB : B ⊆ C) :
    convexHull ℝ (kleinPoint '' A) ∩ convexHull ℝ (kleinPoint '' B) ⊆
      convexHull ℝ (kleinPoint '' (A ∩ B)) := by
  lift C to Finset (OnePoint ℂ) using hfin
  lift A to Finset (OnePoint ℂ) using C.finite_toSet.subset hA
  lift B to Finset (OnePoint ℂ) using C.finite_toSet.subset hB
  rw [Set.ncard_coe_finset] at hcard
  have h := (affineIndependent_kleinPoint hcard).convexHull_inter
    (Finset.image_subset_image (Finset.coe_subset.1 hA) (f := kleinPoint))
    (Finset.image_subset_image (Finset.coe_subset.1 hB) (f := kleinPoint))
  rw [Finset.coe_image, Finset.coe_image] at h
  rw [image_inter kleinPoint_injective, ← h]

end SpineCalculus

end

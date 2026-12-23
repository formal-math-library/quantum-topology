import Canon.Published.Hyperbolic.Hyperboloid
import Canon.Lemmas.Links.Hyperbolic.Hyperboloid

/-!
# Tests for the isometry from the upper half-space to the hyperboloid

The map is a bijection from the upper half-space to the upper sheet of the hyperboloid that
preserves the hyperbolic distance. Its values are computed in the upper half-plane and at a point
of the upper half-space of dimension 3. It is the composite of the classical projections: the point
of the unit sphere above the central projection of the image of `x` has `x` as its stereographic
projection.
-/

noncomputable section

open Hyperbolic (HalfSpaceModel)
open Hyperboloid

namespace Published.Hyperbolic

namespace HyperboloidSanity

variable {n : ℕ}

/-- The standard map is a bijection from the upper half-space to the upper sheet of the
hyperboloid. -/
theorem bijOn_hyperboloidPoint :
    Set.BijOn (hyperboloidPoint (n := n)) Set.univ (upperSheet (n + 1)) :=
  ⟨fun x _ => hyperboloidPoint_mem_upperSheet x, injective_hyperboloidPoint.injOn, fun _ hX =>
    (exists_hyperboloidPoint_eq hX).imp fun _ hx => ⟨trivial, hx⟩⟩

/-- The standard map preserves the hyperbolic distance. -/
theorem hyperbolicDist_hyperboloidPoint (x y : HalfSpaceModel n) :
    hyperbolicDist (hyperboloidPoint x) (hyperboloidPoint y) = dist x y := by
  rw [hyperbolicDist, minkowskiForm_hyperboloidPoint, neg_neg, Real.arcosh_cosh dist_nonneg]

/-- The point `(a, t)` of the upper half-plane goes to
`((a² + t² + 1) / 2t, a / t, (a² + t² - 1) / 2t)`. -/
theorem hyperboloidPoint_plane (a t : ℝ) (ht : 0 < t) :
    hyperboloidPoint (⟨!₂[a, t], ht⟩ : HalfSpaceModel 1) =
      ![(a ^ 2 + t ^ 2 + 1) / (2 * t), a / t, (a ^ 2 + t ^ 2 - 1) / (2 * t)] := by
  have h : ‖!₂[a, t]‖ ^ 2 = a ^ 2 + t ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  rw [← h]
  funext i
  fin_cases i <;> rfl

/-- The point at height 2 above `(1, 3)` goes to `(15 / 4, 1 / 2, 3 / 2, 13 / 4)`. -/
theorem hyperboloidPoint_space :
    hyperboloidPoint (⟨!₂[1, 3, 2], two_pos⟩ : HalfSpaceModel 2) =
      ![15 / 4, 1 / 2, 3 / 2, 13 / 4] := by
  have h : ‖(!₂[1, 3, 2] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 14 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp
    norm_num
  have h0 : (15 / 4 : ℝ) = (‖(!₂[1, 3, 2] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + 1) / (2 * 2) := by
    rw [h]
    norm_num
  have h1 : (13 / 4 : ℝ) = (‖(!₂[1, 3, 2] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 - 1) / (2 * 2) := by
    rw [h]
    norm_num
  rw [h0, h1]
  funext i
  fin_cases i <;> rfl

/-- The standard map is the composite of the classical projections. Let `k` be the central
projection to the hyperplane `X₀ = 1` of the image of `x`, a point of the open unit ball, and let
`(k, s)` with `s > 0` be the point of the unit sphere above `k`. The stereographic projection of
`(k, s)` from the point `(0, …, 0, 1, 0)` of the sphere is the point `x`. -/
theorem stereographic_centralProjection (x : HalfSpaceModel n) (k : Fin (n + 1) → ℝ)
    (hk : ∀ i, k i = hyperboloidPoint x i.succ / hyperboloidPoint x 0) (s : ℝ) (hs : 0 < s)
    (h : ∑ i, k i ^ 2 + s ^ 2 = 1) :
    (∀ i : Fin n, x.1 i.castSucc = k i.castSucc / (1 - k (Fin.last n))) ∧
      x.height = s / (1 - k (Fin.last n)) := by
  have ht : 0 < x.height := x.2
  have hN : 0 < ‖x.1‖ ^ 2 + 1 := by positivity
  have h0 : hyperboloidPoint x 0 = (‖x.1‖ ^ 2 + 1) / (2 * x.height) := rfl
  have hi (i : Fin n) : k i.castSucc = 2 * x.1 i.castSucc / (‖x.1‖ ^ 2 + 1) := by
    rw [hk, h0, hyperboloidPoint, Fin.cons_succ, Fin.snoc_castSucc]
    field_simp
  have hl : k (Fin.last n) = (‖x.1‖ ^ 2 - 1) / (‖x.1‖ ^ 2 + 1) := by
    rw [hk, h0, hyperboloidPoint, Fin.cons_succ, Fin.snoc_last]
    field_simp
  have hd : 1 - k (Fin.last n) = 2 / (‖x.1‖ ^ 2 + 1) := by
    rw [hl]
    field_simp
    ring
  refine ⟨fun i => ?_, ?_⟩
  · rw [hd, hi]
    field_simp
  · have h2 : s ^ 2 = (2 * x.height / (‖x.1‖ ^ 2 + 1)) ^ 2 := by
      rw [Fin.sum_univ_castSucc, hl] at h
      simp only [hi, div_pow, mul_pow] at h
      rw [← Finset.sum_div, ← Finset.mul_sum,
        eq_sub_of_add_eq (norm_sq_eq_sum_add_height_sq x).symm] at h
      rw [eq_sub_of_add_eq' h]
      field_simp
      ring
    rw [hd, (sq_eq_sq₀ hs.le (by positivity)).1 h2]
    field_simp

end HyperboloidSanity

end Published.Hyperbolic

end

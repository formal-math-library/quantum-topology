/-
Points and isometries of the upper half-space model of hyperbolic space in coordinates.
-/
import Canon.Hyperbolic.HyperbolicManifold
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Coordinates of the upper half-space model

Hyperbolic space of dimension `n + 1` is the upper half-space `Hyperbolic.HalfSpaceModel n`. A
point of it is a pair `(a, r)`: it lies over the point `a` of the bounding plane `ℝⁿ` at the
height `r > 0`. This file gives the points by these coordinates, and with them the two kinds of
isometries from which all others are composed: the similarities, which fix the point at infinity,
and the inversions in hemispheres.

## Main definitions

* `Published.Hyperbolic.point a r`: the point over `a` at the height `r`.
* `Published.Hyperbolic.similarity s L b`: the isometry `(a, r) ↦ (s L a + b, s r)`.
* `Published.Hyperbolic.inversion c R`: the inversion in the hemisphere of radius `R` about the
  point `c` of the bounding plane.
-/

noncomputable section

open Hyperbolic

namespace Published.Hyperbolic

variable {n : ℕ}

/-- The vector `(a₀, …, aₙ₋₁, r)` of `ℝⁿ⁺¹`, for a vector `a` of `ℝⁿ` and a real number `r`. -/
def vector (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) a r)

theorem vector_last (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) : vector a r (Fin.last n) = r := by
  simp [vector]

theorem vector_castSucc (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) (i : Fin n) :
    vector a r i.castSucc = a i := by
  simp [vector]

/-- The square of the Euclidean distance of two vectors `(a, r)` and `(b, s)`. -/
theorem norm_vector_sub_sq (a b : EuclideanSpace ℝ (Fin n)) (r s : ℝ) :
    ‖vector a r - vector b s‖ ^ 2 = ‖a - b‖ ^ 2 + (r - s) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [PiLp.sub_apply, vector_last, vector_castSucc]

/-- The point of the bounding plane `ℝⁿ` below a point of the upper half-space: its coordinates
without the height. -/
def base (x : HalfSpaceModel n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => x.1 i.castSucc

/-- The coordinates of a point of the upper half-space: the point below it and its height. -/
theorem vector_base_height (x : HalfSpaceModel n) : vector (base x) x.height = x.1 := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [vector_last]; rfl
  · rw [vector_castSucc]; rfl

theorem base_mk (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) (h : 0 < vector a r (Fin.last n)) :
    base ⟨vector a r, h⟩ = a := by
  ext i
  exact vector_castSucc a r i

theorem height_mk (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) (h : 0 < vector a r (Fin.last n)) :
    HalfSpaceModel.height ⟨vector a r, h⟩ = r :=
  vector_last a r

/-- The point `(a, r)` of the upper half-space model of hyperbolic space: the point that lies over
the point `a` of the bounding plane `ℝⁿ` at the height `r > 0`. Each point of the model has this
form for exactly one `a` and one `r`.

See more: purcell-hyperbolic-knot-theory p.49 ; thurston-gt3m-notes p.22
Convention: the height is the last coordinate, and the dimension of the space is `n + 1` for every `n`. -/
def point (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r) : HalfSpaceModel n :=
  ⟨vector a r, by rwa [vector_last]⟩

/-- Two pairs of points have the same hyperbolic distance if the Euclidean distance of the second
pair is that of the first multiplied by `k * l`, and the heights of the points of the second pair
are those of the first multiplied by `k ^ 2` and `l ^ 2`. -/
theorem dist_eq_of_norm_eq {x y x' y' : HalfSpaceModel n} {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hx : x'.height = k ^ 2 * x.height) (hy : y'.height = l ^ 2 * y.height)
    (h : ‖x'.1 - y'.1‖ = k * l * ‖x.1 - y.1‖) : dist x' y' = dist x y := by
  change 2 * Real.arsinh (‖x'.1 - y'.1‖ / (2 * √(x'.height * y'.height))) =
    2 * Real.arsinh (‖x.1 - y.1‖ / (2 * √(x.height * y.height)))
  rw [hx, hy, h, show k ^ 2 * x.height * (l ^ 2 * y.height) =
    (k * l) ^ 2 * (x.height * y.height) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (mul_pos hk hl).le, mul_left_comm 2, mul_div_mul_left _ _ (mul_pos hk hl).ne']

/-- The isometry `(a, r) ↦ (s L a + b, s r)` of the upper half-space model of hyperbolic space,
for a number `s > 0`, a linear isometry `L` of the bounding plane `ℝⁿ` and a vector `b` of `ℝⁿ`.
It fixes the point at infinity of the model and acts on the bounding plane by the similarity
`a ↦ s L a + b`.

See more: thurston-gt3m-notes p.49
Convention: a similarity of `ℝⁿ` is given by its factor `s`, its linear part `L`, which may reverse the orientation, and the image `b` of the origin. -/
def similarity (s : ℝ) (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)) :
    HalfSpaceModel n ≃ᵢ HalfSpaceModel n where
  toFun x := ⟨vector (s • L (base x) + b) (s * x.height), by
    rw [vector_last]; exact mul_pos hs x.2⟩
  invFun x := ⟨vector (L.symm (s⁻¹ • (base x - b))) (s⁻¹ * x.height), by
    rw [vector_last]; exact mul_pos (inv_pos.2 hs) x.2⟩
  left_inv x := Subtype.ext (by simp [base_mk, height_mk, vector_base_height, hs.ne'])
  right_inv x := Subtype.ext (by simp [base_mk, height_mk, vector_base_height, hs.ne'])
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    have hL : ‖s • L (base x) - s • L (base y)‖ = s * ‖base x - base y‖ := by
      rw [← smul_sub, ← map_sub, norm_smul, L.norm_map, Real.norm_of_nonneg hs.le]
    refine dist_eq_of_norm_eq (Real.sqrt_pos.2 hs) (Real.sqrt_pos.2 hs)
      (by simp [height_mk, hs.le]) (by simp [height_mk, hs.le]) ?_
    rw [Real.mul_self_sqrt hs.le, ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hs.le (norm_nonneg _)),
      ← vector_base_height x, ← vector_base_height y, mul_pow s ‖_‖, norm_vector_sub_sq,
      norm_vector_sub_sq]
    simp [hL]
    ring

/-- No point of the upper half-space lies on the bounding plane. -/
theorem ne_vector_zero (x : HalfSpaceModel n) (c : EuclideanSpace ℝ (Fin n)) : x.1 ≠ vector c 0 :=
  fun h => x.2.ne' (by rw [h, vector_last])

/-- The height of the image of a point under the inversion about a point of the bounding plane. -/
theorem inversion_last (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) (x : HalfSpaceModel n) :
    EuclideanGeometry.inversion (vector c 0) R x.1 (Fin.last n) =
      (R / dist x.1 (vector c 0)) ^ 2 * x.height := by
  simp [EuclideanGeometry.inversion, vector_last, HalfSpaceModel.height]

/-- The inversion about a point of the bounding plane preserves the upper half-space. -/
theorem inversion_last_pos (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (x : HalfSpaceModel n) :
    0 < EuclideanGeometry.inversion (vector c 0) R x.1 (Fin.last n) := by
  rw [inversion_last]
  exact mul_pos (pow_pos (div_pos hR (dist_pos.2 (ne_vector_zero x c))) 2) x.2

/-- The inversion of the upper half-space model of hyperbolic space in the hemisphere of radius
`R > 0` about the point `c` of the bounding plane `ℝⁿ`: the isometry
`x ↦ c + R² (x - c) / |x - c|²`. It is the reflection of hyperbolic space in the hemisphere, a
hyperplane of the model, and exchanges `c` with the point at infinity.

See more: purcell-hyperbolic-knot-theory p.51
Convention: the reflection of the hyperbolic plane in a semicircle is the case `n = 1`; here the dimension is `n + 1` for every `n`. -/
def inversion (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0 < R) :
    HalfSpaceModel n ≃ᵢ HalfSpaceModel n where
  toFun x := ⟨EuclideanGeometry.inversion (vector c 0) R x.1, inversion_last_pos c hR x⟩
  invFun x := ⟨EuclideanGeometry.inversion (vector c 0) R x.1, inversion_last_pos c hR x⟩
  left_inv _ := Subtype.ext (EuclideanGeometry.inversion_inversion _ hR.ne' _)
  right_inv _ := Subtype.ext (EuclideanGeometry.inversion_inversion _ hR.ne' _)
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    refine dist_eq_of_norm_eq (div_pos hR (dist_pos.2 (ne_vector_zero x c)))
      (div_pos hR (dist_pos.2 (ne_vector_zero y c))) (inversion_last c R x)
      (inversion_last c R y) ?_
    change ‖EuclideanGeometry.inversion _ _ _ - EuclideanGeometry.inversion _ _ _‖ = _
    rw [← dist_eq_norm, EuclideanGeometry.dist_inversion_inversion (ne_vector_zero x c)
      (ne_vector_zero y c), dist_eq_norm x.1 y.1, div_mul_div_comm, sq]

end Published.Hyperbolic

end

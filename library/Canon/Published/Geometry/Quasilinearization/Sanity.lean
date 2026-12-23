import Canon.Published.Geometry.Quasilinearization
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Tests for the quasilinearization of a metric space

* In a Euclidean space the scalar product of the vectors from `a` to `b` and from `c` to `d` is the
  inner product of `b - a` and `d - c`.
* The scalar product is symmetric, changes sign when one vector is reversed, is additive when vectors
  are composed, and the square of a vector is the square of its length.
* For two vectors that start at the same point it is the value of the law of cosines.
* In the plane with the maximum metric four points at the corners of a square violate the
  Cauchy-Schwarz inequality: two vectors of length one have scalar product `3`.
-/

namespace Published.Geometry.QuasilinearizationSanity

/-- In a Euclidean affine space the quasilinearization is the inner product of the difference
vectors. -/
theorem quasiInner_eq_inner {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (a b c d : P) :
    quasiInner a b c d = inner ℝ (b -ᵥ a) (d -ᵥ c) := by
  have h1 : d -ᵥ a = (d -ᵥ c) + (c -ᵥ a) := (vsub_add_vsub_cancel d c a).symm
  have h2 : c -ᵥ b = (c -ᵥ a) - (b -ᵥ a) := (vsub_sub_vsub_cancel_right c b a).symm
  have h3 : d -ᵥ b = (d -ᵥ c) + (c -ᵥ a) - (b -ᵥ a) := by
    rw [← h1, vsub_sub_vsub_cancel_right]
  rw [quasiInner, dist_comm a d, dist_comm b c, dist_comm a c, dist_comm b d, dist_eq_norm_vsub V,
    dist_eq_norm_vsub V, dist_eq_norm_vsub V, dist_eq_norm_vsub V, h3, h1, h2, norm_sub_sq_real,
    norm_sub_sq_real, inner_add_left, real_inner_comm (b -ᵥ a) (d -ᵥ c)]
  ring

section General

variable {X : Type*} [PseudoMetricSpace X]

/-- The scalar product is symmetric. -/
theorem quasiInner_comm (a b c d : X) : quasiInner a b c d = quasiInner c d a b := by
  unfold quasiInner
  rw [dist_comm a d, dist_comm b c, dist_comm a c, dist_comm b d]
  ring

/-- The scalar product changes sign when a vector is reversed. -/
theorem quasiInner_swap (a b c d : X) : quasiInner b a c d = -quasiInner a b c d := by
  unfold quasiInner
  ring

/-- The scalar product is additive in the first vector. -/
theorem quasiInner_add (a b e c d : X) :
    quasiInner a b c d + quasiInner b e c d = quasiInner a e c d := by
  unfold quasiInner
  ring

/-- The scalar square of a vector is the square of its length. -/
theorem quasiInner_self (a b : X) : quasiInner a b a b = dist a b ^ 2 := by
  simp [quasiInner, dist_comm b a]

/-- The scalar product of two vectors with a common starting point is given by the law of cosines. -/
theorem quasiInner_origin (o x y : X) :
    quasiInner o x o y = (dist o x ^ 2 + dist o y ^ 2 - dist x y ^ 2) / 2 := by
  unfold quasiInner
  rw [dist_self, dist_comm x o]
  ring

/-- Isometries preserve the scalar product. -/
theorem quasiInner_map {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f)
    (a b c d : X) : quasiInner (f a) (f b) (f c) (f d) = quasiInner a b c d := by
  simp [quasiInner, hf.dist_eq]

end General

/-- **The Cauchy-Schwarz inequality can fail.**  In the plane with the maximum metric the vectors
from `(0, 0)` to `(1, 1)` and from `(-1, 1)` to `(0, 2)` have length one and scalar product `3`. -/
theorem quasiInner_prod :
    dist ((0 : ℝ), (0 : ℝ)) (1, 1) = 1 ∧ dist ((-1 : ℝ), (1 : ℝ)) (0, 2) = 1 ∧
      quasiInner ((0 : ℝ), (0 : ℝ)) (1, 1) (-1, 1) (0, 2) = 3 := by
  norm_num [quasiInner, Prod.dist_eq, Real.dist_eq]

end Published.Geometry.QuasilinearizationSanity

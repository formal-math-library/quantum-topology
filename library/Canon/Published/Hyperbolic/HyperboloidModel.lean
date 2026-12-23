import Canon.Geometry.Hyperbolic.ThickThin
import Canon.Lemmas.Hyperbolic.LorentzSums
import Mathlib.Topology.MetricSpace.Isometry

/-!
# The hyperboloid model as a metric space

Hyperbolic `n`-space is the upper sheet `Hⁿ` of the hyperboloid `-x₀² + x₁² + ⋯ + xₙ² = -1` in
`ℝⁿ⁺¹`. The hyperbolic distance `d(x, y)` of two points of the sheet is the number `≥ 0` with
`cosh d(x, y) = x₀ y₀ - x₁ y₁ - ⋯ - xₙ yₙ`. A metric space that is isometric to `Hⁿ` is described
by the coordinates in `ℝⁿ⁺¹` that an isometry gives to its points.

## Main definitions

* `Published.Hyperbolic.HyperboloidModel n`: the upper sheet, a metric space for the hyperbolic
  distance.
* `Published.Hyperbolic.IsHyperboloidCoordinates x`: the map `x : X → ℝⁿ⁺¹` gives the points of a
  metric space `X` their coordinates under an isometry of `X` with the hyperboloid model.
-/

noncomputable section

namespace Published.Hyperbolic

open Hyperboloid

variable {n : ℕ}

/-- The points of hyperbolic `n`-space in the hyperboloid model: the vectors `x` of `ℝⁿ⁺¹` with
`-x₀² + x₁² + ⋯ + xₙ² = -1` and `x₀ > 0`. -/
def HyperboloidModel (n : ℕ) : Type :=
  {x : Fin (n + 1) → ℝ // x ∈ upperSheet n}

namespace HyperboloidModel

/-- The point of the hyperboloid model given by a vector of the upper sheet. -/
def mk (x : Fin (n + 1) → ℝ) (hx : x ∈ upperSheet n) : HyperboloidModel n :=
  ⟨x, hx⟩

/-- The coordinates in `ℝⁿ⁺¹` of a point of the hyperboloid model. -/
def coord (x : HyperboloidModel n) : Fin (n + 1) → ℝ :=
  x.1

/-- The coordinates of the point given by a vector are that vector. -/
@[simp]
theorem coord_mk (x : Fin (n + 1) → ℝ) (hx : x ∈ upperSheet n) : (mk x hx).coord = x :=
  rfl

/-- A point of the hyperboloid model lies on the upper sheet of the hyperboloid. -/
theorem coord_mem (x : HyperboloidModel n) : x.coord ∈ upperSheet n :=
  x.2

/-- Two points with the same coordinates are equal. -/
@[ext]
theorem ext {x y : HyperboloidModel n} (h : x.coord = y.coord) : x = y :=
  Subtype.ext h

/-- Two points of the upper sheet satisfy `-⟨x, y⟩ ≥ 1`. -/
theorem one_le_neg_minkowskiForm (x y : HyperboloidModel n) :
    1 ≤ -minkowskiForm x.coord y.coord := by
  obtain ⟨hx1, hx0⟩ := x.coord_mem
  obtain ⟨hy1, hy0⟩ := y.coord_mem
  simp only [minkowskiForm] at hx1 hy1 ⊢
  have h := Finset.one_add_sum_mul_le_mul (s := Finset.univ) (f := fun i : Fin n => x.coord i.succ)
    (g := fun i : Fin n => y.coord i.succ) hx0 hy0 (by linarith) (by linarith)
  linarith

/-- Two points of the upper sheet with `-⟨x, y⟩ = 1` are equal. -/
theorem eq_of_neg_minkowskiForm_eq_one {x y : HyperboloidModel n}
    (h : -minkowskiForm x.coord y.coord = 1) : x = y := by
  obtain ⟨hx1, hx0⟩ := x.coord_mem
  obtain ⟨hy1, hy0⟩ := y.coord_mem
  simp only [minkowskiForm] at hx1 hy1 h
  obtain ⟨h0, h1⟩ := Finset.eq_of_one_add_sum_mul_eq_mul (s := Finset.univ)
    (f := fun i : Fin n => x.coord i.succ) (g := fun i : Fin n => y.coord i.succ) hx0 hy0
    (by linarith) (by linarith) (by linarith)
  exact HyperboloidModel.ext (funext fun j => Fin.cases h0 (fun i => h1 i (Finset.mem_univ i)) j)

/-- The form is symmetric. -/
theorem minkowskiForm_comm (v w : Fin (n + 1) → ℝ) : minkowskiForm v w = minkowskiForm w v := by
  simp only [minkowskiForm, mul_comm]

/-- The value of the form on two linear combinations. -/
theorem minkowskiForm_add_smul (a b : ℝ) (u v w z : Fin (n + 1) → ℝ) :
    minkowskiForm (u + a • v) (w + b • z) =
      minkowskiForm u w + b * minkowskiForm u z + a * minkowskiForm v w +
        a * b * minkowskiForm v z := by
  simp only [minkowskiForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add,
    mul_neg]
  have : ∀ i : Fin n, (u i.succ + a * v i.succ) * w i.succ + (u i.succ + a * v i.succ) *
      (b * z i.succ) = u i.succ * w i.succ + b * (u i.succ * z i.succ) +
      a * (v i.succ * w i.succ) + a * b * (v i.succ * z i.succ) := fun i => by ring
  simp only [this, Finset.sum_add_distrib]
  ring

/-- The form is positive semi-definite on the vectors orthogonal to a point of the sheet. -/
theorem minkowskiForm_self_nonneg (x : HyperboloidModel n) {v : Fin (n + 1) → ℝ}
    (hv : minkowskiForm x.coord v = 0) : 0 ≤ minkowskiForm v v := by
  obtain ⟨hx1, hx0⟩ := x.coord_mem
  simp only [minkowskiForm] at hx1 hv ⊢
  have h := Finset.sum_mul_self_le_mul_sub (s := Finset.univ) (f := fun i : Fin n => x.coord i.succ)
    (g := fun i : Fin n => v i.succ) (a := x.coord 0) (c := v 0) (by linarith) (by linarith)
  have hS : 0 ≤ ∑ i : Fin n, v i.succ * v i.succ :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have ha : 0 < x.coord 0 * x.coord 0 := mul_pos hx0 hx0
  by_contra hneg
  nlinarith

/-- The Cauchy–Schwarz inequality on the vectors orthogonal to a point of the sheet. -/
theorem minkowskiForm_sq_le (x : HyperboloidModel n) {u v : Fin (n + 1) → ℝ}
    (hu : minkowskiForm x.coord u = 0) (hv : minkowskiForm x.coord v = 0) :
    minkowskiForm u v ^ 2 ≤ minkowskiForm u u * minkowskiForm v v := by
  have h : ∀ t : ℝ, 0 ≤ minkowskiForm v v * (t * t) + 2 * minkowskiForm u v * t +
      minkowskiForm u u := by
    intro t
    have h0 : minkowskiForm x.coord (u + t • v) = 0 := by
      have := minkowskiForm_add_smul 0 t x.coord 0 u v
      simpa [hu, hv] using this
    have h1 := minkowskiForm_self_nonneg x h0
    rw [minkowskiForm_add_smul, minkowskiForm_comm v u] at h1
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

/-- The triangle inequality, for the numbers `cosh d = -⟨x, y⟩`. -/
theorem neg_minkowskiForm_le (x y z : HyperboloidModel n) :
    -minkowskiForm x.coord z.coord ≤
      minkowskiForm x.coord y.coord * minkowskiForm y.coord z.coord +
        √(minkowskiForm x.coord y.coord ^ 2 - 1) * √(minkowskiForm y.coord z.coord ^ 2 - 1) := by
  set a := minkowskiForm x.coord y.coord with ha
  set b := minkowskiForm y.coord z.coord with hb
  have hu : minkowskiForm y.coord (x.coord + a • y.coord) = 0 := by
    have h := minkowskiForm_add_smul 0 a y.coord 0 x.coord y.coord
    simp only [zero_smul, add_zero, zero_mul] at h
    rw [h, minkowskiForm_comm y.coord x.coord, y.coord_mem.1]
    ring
  have hw : minkowskiForm y.coord (z.coord + b • y.coord) = 0 := by
    have h := minkowskiForm_add_smul 0 b y.coord 0 z.coord y.coord
    simp only [zero_smul, add_zero, zero_mul] at h
    rw [h, y.coord_mem.1]
    ring
  have h := minkowskiForm_sq_le y hu hw
  rw [minkowskiForm_add_smul, minkowskiForm_add_smul, minkowskiForm_add_smul,
    minkowskiForm_comm y.coord x.coord, minkowskiForm_comm z.coord y.coord, x.coord_mem.1,
    y.coord_mem.1, z.coord_mem.1, ← ha, ← hb] at h
  have h1 : (-minkowskiForm x.coord z.coord - a * b) ^ 2 ≤ (a ^ 2 - 1) * (b ^ 2 - 1) := by
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_)) <;> ring
  have h2 := Real.le_sqrt_of_sq_le h1
  have h3 : 0 ≤ a ^ 2 - 1 := by
    have := one_le_neg_minkowskiForm x y
    nlinarith
  rw [Real.sqrt_mul h3] at h2
  linarith

/-- The triangle inequality for the hyperbolic distance. -/
theorem hyperbolicDist_triangle (x y z : HyperboloidModel n) :
    hyperbolicDist x.coord z.coord ≤
      hyperbolicDist x.coord y.coord + hyperbolicDist y.coord z.coord := by
  have hx := one_le_neg_minkowskiForm x y
  have hz := one_le_neg_minkowskiForm y z
  rw [hyperbolicDist, hyperbolicDist, hyperbolicDist,
    ← Real.arcosh_cosh (add_nonneg (Real.arcosh_nonneg hx) (Real.arcosh_nonneg hz)),
    Real.arcosh_le_arcosh (zero_lt_one.trans_le (one_le_neg_minkowskiForm x z)) (Real.cosh_pos _),
    Real.cosh_add, Real.cosh_arcosh hx, Real.cosh_arcosh hz, Real.sinh_arcosh hx,
    Real.sinh_arcosh hz, neg_mul_neg, neg_sq, neg_sq]
  exact neg_minkowskiForm_le x y z

/-- Two points of the upper sheet at hyperbolic distance zero are equal. -/
theorem eq_of_hyperbolicDist_eq_zero {x y : HyperboloidModel n}
    (h : hyperbolicDist x.coord y.coord = 0) : x = y :=
  eq_of_neg_minkowskiForm_eq_one ((Real.arcosh_eq_zero_iff (one_le_neg_minkowskiForm x y)).1 h)

/-- Hyperbolic `n`-space in the hyperboloid model, as a metric space. Its points are the vectors `x`
of `ℝⁿ⁺¹` with `-x₀² + x₁² + ⋯ + xₙ² = -1` and `x₀ > 0`, one sheet of a hyperboloid, and the
hyperbolic distance of two of them is the number `d(x, y) ≥ 0` with
`cosh d(x, y) = x₀ y₀ - x₁ y₁ - ⋯ - xₙ yₙ`.

See more: thurston-gt3m-notes p.25 ; thurston-gt3m-notes p.27 ; thurston-gt3m-notes p.28
Convention: the coordinate with the negative square is `x₀`; in the source it is the last one. -/
instance instMetricSpace : MetricSpace (HyperboloidModel n) where
  dist x y := hyperbolicDist x.coord y.coord
  dist_self x := by
    rw [hyperbolicDist, x.coord_mem.1, neg_neg, Real.arcosh_zero]
  dist_comm x y := by
    rw [hyperbolicDist, hyperbolicDist, minkowskiForm_comm]
  dist_triangle := hyperbolicDist_triangle
  eq_of_dist_eq_zero := eq_of_hyperbolicDist_eq_zero

/-- The hyperbolic cosine of the distance of two points is minus the value of the form on them. -/
theorem cosh_dist (x y : HyperboloidModel n) :
    Real.cosh (dist x y) = -minkowskiForm x.coord y.coord :=
  Real.cosh_arcosh (one_le_neg_minkowskiForm x y)

end HyperboloidModel

/-- Hyperboloid coordinates on a metric space `X`: a map `x : X → ℝⁿ⁺¹` that identifies `X` with
hyperbolic `n`-space in the hyperboloid model. It is an isometry of `X` onto the upper sheet: it
takes the points of `X` one to one onto the vectors of the sheet, and
`cosh d(p, q) = x₀(p) x₀(q) - x₁(p) x₁(q) - ⋯ - xₙ(p) xₙ(q)`.

See more: thurston-gt3m-notes p.27 ; thurston-gt3m-notes p.28
Convention: the coordinate with the negative square is `x₀`; in the source it is the last one. -/
def IsHyperboloidCoordinates {X : Type*} [MetricSpace X] (x : X → Fin (n + 1) → ℝ) : Prop :=
  ∃ e : X ≃ᵢ HyperboloidModel n, ∀ p, x p = (e p).coord

end Published.Hyperbolic

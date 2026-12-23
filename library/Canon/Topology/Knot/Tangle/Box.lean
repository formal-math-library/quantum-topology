import Canon.Topology.Knot.Tangle.Basic

/-!
# Tangles in an arbitrary box, their width and their height

`Tangle X` keeps a tangle in a box with a corner at the origin. Here the box
`{(x, y, z) | w₀ ≤ x ≤ w₁, -1 ≤ y ≤ 1, h₀ ≤ z ≤ h₁}` is arbitrary, and the width `w₁ - w₀` and
the height `h₁ - h₀` of the tangle are read off from it.

## Main definitions

* `BoxedTangle X`: a parametrized tangle with skeleton `X` together with the box it lies in.
* `BoxedTangle.widthHeight`: its width and its height.
* `BoxedTangle.ofTangle`, `BoxedTangle.translate`: a tangle of `Tangle X` in its own box, and the
  translation of a tangle with its box along the `x`- and the `z`-axis.
-/

open Function Set

/-- A parametrized tangle with skeleton `X` in the box
`B = {(x, y, z) | w₀ ≤ x ≤ w₁, -1 ≤ y ≤ 1, h₀ ≤ z ≤ h₁}`: four real numbers `w₀`, `w₁`, `h₀`,
`h₁` and a map `toFun` from the points of `X` (circles and intervals) to `ℝ³` which, moved by
`-(w₀, 0, h₀)`, is a tangle of `Tangle X` whose box `[0, w₁ - w₀] × [-1, 1] × [0, h₁ - h₀]` is
the box `B` moved in the same way. So `toFun` is a smooth embedding into `B`, the ends of the
intervals lie in the plane `y = 0` on the open top face `z = h₁` and the open bottom face
`z = h₀`, and everything else lies in the interior of `B`.

See more: cdm-vassiliev-book p.28 -/
@[ext]
structure BoxedTangle (X : TangleSkeleton) where
  /-- The least `x`-coordinate of the box. -/
  w₀ : ℝ
  /-- The greatest `x`-coordinate of the box. -/
  w₁ : ℝ
  /-- The `z`-coordinate of the bottom face of the box. -/
  h₀ : ℝ
  /-- The `z`-coordinate of the top face of the box. -/
  h₁ : ℝ
  /-- The embedding of the skeleton. -/
  toFun : X.Point → EuclideanSpace ℝ (Fin 3)
  /-- Moved to the origin, the embedding is a tangle in the box moved to the origin. -/
  exists_tangle :
    ∃ T : Tangle X, T.width = w₁ - w₀ ∧ T.height = h₁ - h₀ ∧
      ∀ p, toFun p = T.toFun p + !₂[w₀, 0, h₀]

namespace BoxedTangle

variable {X : TangleSkeleton}

/-- The width `w₁ - w₀` and the height `h₁ - h₀` of a tangle `T` given in the box
`{(x, y, z) | w₀ ≤ x ≤ w₁, -1 ≤ y ≤ 1, h₀ ≤ z ≤ h₁}`, as the pair `(width, height)`. Both are
read off from the box in which the tangle is given.

See more: cdm-vassiliev-book p.28 -/
def widthHeight (T : BoxedTangle X) : ℝ × ℝ :=
  (T.w₁ - T.w₀, T.h₁ - T.h₀)

/-- A tangle of `Tangle X` lies in its own box `[0, width] × [-1, 1] × [0, height]`. -/
theorem exists_tangle_self (T : Tangle X) :
    ∃ T' : Tangle X, T'.width = T.width - 0 ∧ T'.height = T.height - 0 ∧
      ∀ p, T.toFun p = T'.toFun p + !₂[0, 0, 0] := by
  refine ⟨T, (sub_zero _).symm, (sub_zero _).symm, fun p => ?_⟩
  have h0 : (!₂[(0 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i
    fin_cases i <;> rfl
  rw [h0, add_zero]

/-- A tangle of `Tangle X` with its own box `[0, width] × [-1, 1] × [0, height]`. -/
def ofTangle (T : Tangle X) : BoxedTangle X where
  w₀ := 0
  w₁ := T.width
  h₀ := 0
  h₁ := T.height
  toFun := T.toFun
  exists_tangle := exists_tangle_self T

/-- A tangle in a box, moved by `a` along the `x`-axis and by `b` along the `z`-axis, lies in
the box moved in the same way. -/
theorem exists_tangle_add (T : BoxedTangle X) (a b : ℝ) :
    ∃ T' : Tangle X, T'.width = T.w₁ + a - (T.w₀ + a) ∧ T'.height = T.h₁ + b - (T.h₀ + b) ∧
      ∀ p, T.toFun p + !₂[a, 0, b] = T'.toFun p + !₂[T.w₀ + a, 0, T.h₀ + b] := by
  obtain ⟨T', hw, hh, hf⟩ := T.exists_tangle
  refine ⟨T', by rw [hw]; ring, by rw [hh]; ring, fun p => ?_⟩
  have hv : (!₂[T.w₀, 0, T.h₀] : EuclideanSpace ℝ (Fin 3)) + !₂[a, 0, b] =
      !₂[T.w₀ + a, 0, T.h₀ + b] := by
    ext i
    fin_cases i
    · rfl
    · exact add_zero (0 : ℝ)
    · rfl
  rw [hf p, add_assoc, hv]

/-- The tangle `T` and its box moved by `a` along the `x`-axis and by `b` along the `z`-axis. -/
def translate (T : BoxedTangle X) (a b : ℝ) : BoxedTangle X where
  w₀ := T.w₀ + a
  w₁ := T.w₁ + a
  h₀ := T.h₀ + b
  h₁ := T.h₁ + b
  toFun p := T.toFun p + !₂[a, 0, b]
  exists_tangle := exists_tangle_add T a b

end BoxedTangle

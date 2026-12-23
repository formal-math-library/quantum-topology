/-
Singular string links and their complete resolutions, after Chmutov–Duzhin–Mostovoy, Introduction
to Vassiliev knot invariants, §3.1.2 and §3.8, for the string links of `Canon.Tangle.StringLink`.

Main declarations: `TangleB.SingularStringLink`, `TangleB.SingularStringLink.IsResolution`.
-/
import Canon.Tangle.StringLink
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Notation

open Set
open scoped ContDiff

namespace TangleB

/-- The determinant of three vectors `a`, `b`, `c` of `ℝ³`, that is, the scalar triple product
`(a × b) · c`. It is positive exactly when `(a, b, c)` is a basis with the orientation of the
standard basis. -/
def tripleProduct (a b c : ℝ × ℝ × ℝ) : ℝ :=
  Matrix.det !![a.1, a.2.1, a.2.2; b.1, b.2.1, b.2.2; c.1, c.2.1, c.2.2]

/-- A singular string link on `n` strings over the points `p 0, …, p (n - 1)`, with `k` double
points: a smooth immersion of `n` intervals `[0, 1]` into the box `[0, 1] × [-1, 1] × [0, height]`
whose `i`-th string runs from the point `(p i, 0, height)` of the top face to the point
`(p i, 0, 0)` of the bottom face and otherwise stays in the open box, and which is injective except
that, for each `j < k`, the two distinct parameter points `branch j true` and `branch j false` have
the same image, the `j`-th double point, where the two branches have linearly independent
velocities. The `2k` parameter points `branch j b` are pairwise distinct and lie in the interiors
of the intervals, so a double point has exactly two preimages and lies inside the box.

See more: cdm-vassiliev-book p.72
See more: cdm-vassiliev-book p.93
Convention: strings are parametrised by the closed unit interval, as restrictions of smooth maps on the line, and run downwards as in `TangleB.IsStringLink`; the double points are numbered and the two preimages of each are ordered; `k = 0`, a string link, is allowed.
-/
structure SingularStringLink {n : ℕ} (p : Fin n → ℝ) (k : ℕ) where
  /-- The height `h > 0` of the box. -/
  height : ℝ
  /-- The strings; only the restriction of `strand i` to `[0, 1]` matters. -/
  strand (i : Fin n) (t : ℝ) : ℝ × ℝ × ℝ
  /-- The two parameter points `branch j true` and `branch j false` that are mapped to the `j`-th
  double point. -/
  branch (j : Fin k) (b : Bool) : Fin n × ℝ
  height_pos : 0 < height
  strand_zero : ∀ i, strand i 0 = (p i, 0, height)
  strand_one : ∀ i, strand i 1 = (p i, 0, 0)
  point_mem : ∀ i, p i ∈ Ioo (0 : ℝ) 1
  strand_contDiff : ∀ i, ContDiff ℝ ∞ (strand i)
  strand_deriv_ne_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (strand i) t ≠ 0
  strand_mem_openBox : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, strand i t ∈ TangleB.openBox 1 height
  branch_mem : ∀ j b, (branch j b).2 ∈ Ioo (0 : ℝ) 1
  strand_eq_iff : ∀ q q' : Fin n × ℝ, q.2 ∈ Icc (0 : ℝ) 1 → q'.2 ∈ Icc (0 : ℝ) 1 →
    (strand q.1 q.2 = strand q'.1 q'.2 ↔ q = q' ∨ ∃ j b, q = branch j b ∧ q' = branch j !b)
  branch_injective : ∀ j b j' b', branch j b = branch j' b' → j = j' ∧ b = b'
  transversal : ∀ j, LinearIndependent ℝ
    ![deriv (strand (branch j true).1) (branch j true).2,
      deriv (strand (branch j false).1) (branch j false).2]

namespace SingularStringLink

variable {n k : ℕ} {p : Fin n → ℝ}

/-- A family `F u` of `n` curves, depending smoothly on `u ∈ ℝ ^ k`, unfolds the singular string
link `K` with `k` double points if `F 0` is `K`, every `F u` is an immersion of `n` intervals with
the end points of `K` that otherwise stays in the open box of `K`, and the `j`-th coordinate of
`u` controls the `j`-th double point alone: two parameter points have the same image under `F u`
exactly when they are equal or are the two preimages of a double point of `K` whose coordinate
`u j` vanishes; and wherever `u j = 0`, the velocity `a` of the branch of `F u` through
`branch j true`, the velocity `b` of the branch through `branch j false` and the velocity `w` at
which the first branch moves away from the second one as `u j` increases form a positively
oriented basis `(a, b, w)` of `ℝ³`. So for `u j > 0` the two branches form a positive crossing
and for `u j < 0` a negative one, and the `F u` with all `u j ≠ 0` are string links. -/
def IsUnfolding (K : SingularStringLink p k) (F : (Fin k → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => F x.1 i x.2) ∧
  (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, F 0 i t = K.strand i t) ∧
  (∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (F u i) t ≠ 0) ∧
  (∀ u i, F u i 0 = (p i, 0, K.height) ∧ F u i 1 = (p i, 0, 0)) ∧
  (∀ u i, ∀ t ∈ Ioo (0 : ℝ) 1, F u i t ∈ TangleB.openBox 1 K.height) ∧
  (∀ (u : Fin k → ℝ) (q q' : Fin n × ℝ), q.2 ∈ Icc (0 : ℝ) 1 → q'.2 ∈ Icc (0 : ℝ) 1 →
    (F u q.1 q.2 = F u q'.1 q'.2 ↔
      q = q' ∨ ∃ j b, u j = 0 ∧ q = K.branch j b ∧ q' = K.branch j !b)) ∧
  ∀ (u : Fin k → ℝ) (j : Fin k), u j = 0 → 0 < tripleProduct
    (deriv (F u (K.branch j true).1) (K.branch j true).2)
    (deriv (F u (K.branch j false).1) (K.branch j false).2)
    (deriv (fun s => F (Function.update u j s) (K.branch j true).1 (K.branch j true).2) 0 -
      deriv (fun s => F (Function.update u j s) (K.branch j false).1 (K.branch j false).2) 0)

/-- A family `T` of `2 ^ k` string links, indexed by the sequences `ε` of `k` truth values, is a
complete resolution of the singular string link `K` with `k` double points: there is a family of
curves unfolding `K` (`TangleB.SingularStringLink.IsUnfolding`) whose member at the corner
`u j = ± 1`, with the sign `+` where `ε j` is true and `-` where it is false, gives the strings
of `T ε`, a string link over the same points in the box of `K`. Thus `T ε` is `K` with the `j`-th
double point replaced by a positive crossing if `ε j` is true and by a negative crossing if `ε j`
is false.

See more: cdm-vassiliev-book p.73
See more: cdm-vassiliev-book p.72
Convention: a crossing is positive when the velocity of the upper branch, the velocity of the lower branch and a vector pointing from the lower to the upper branch form a positively oriented basis of `ℝ³` with coordinates `(x, y, z)`; this does not depend on which branch is called upper.
-/
def IsResolution (K : SingularStringLink p k) (T : (Fin k → Bool) → TangleB n 0) : Prop :=
  ∃ F : (Fin k → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ, K.IsUnfolding F ∧
    ∀ ε, (T ε).IsStringLink p ∧ (T ε).height = K.height ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T ε).arc i t = F (fun j => if ε j then 1 else -1) i t

end SingularStringLink

end TangleB

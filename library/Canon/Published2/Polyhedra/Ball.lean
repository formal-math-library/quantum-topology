/-
The standard piecewise-linear balls and spheres.
-/
import Canon.StatementNotions.PLHomeo

/-!
# Piecewise-linear balls and spheres

The cube `[-1, 1]ⁿ` is the model of a piecewise-linear ball, its boundary the model of a
piecewise-linear sphere.  The maps are the piecewise-linear homeomorphisms `PLBlob.PLHomeo`.

## Main definitions

* `Published2.Polyhedra.ball n`: the cube `[-1, 1]ⁿ`.
* `Published2.Polyhedra.sphere n`: the boundary of the cube `[-1, 1]ⁿ⁺¹`.
* `Published2.Polyhedra.IsBall n B S`: the set `B` is a piecewise-linear `n`-ball with boundary `S`.
-/

open Set

namespace Published2.Polyhedra

/-- The *standard piecewise-linear `n`-ball*: the cube `[-1, 1]ⁿ` in `ℝⁿ`.

See more: standard textbooks -/
def ball (n : ℕ) : Set (Fin n → ℝ) :=
  Icc (-1) 1

/-- The *standard piecewise-linear `n`-sphere*: the boundary of the cube `[-1, 1]ⁿ⁺¹` in `ℝⁿ⁺¹`.

See more: standard textbooks -/
def sphere (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  frontier (ball (n + 1))

/-- The subset `B` of a real normed space is a *piecewise-linear `n`-ball*, or `n`-cell, with
*boundary* `S`: some piecewise-linear homeomorphism from the cube `[-1, 1]ⁿ` onto `B` carries the
boundary of the cube onto `S`.  For positive `n` the boundary is a piecewise-linear sphere of
dimension `n - 1`; a ball of dimension `0` is a point and has empty boundary.

See more: standard textbooks -/
def IsBall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) (B S : Set V) : Prop :=
  ∃ e : PLBlob.PLHomeo (ball n) B, (fun x => (e x : V)) '' {x | ↑x ∈ frontier (ball n)} = S

end Published2.Polyhedra

/-
Ideal prisms in hyperbolic 3-space and their sectors.
-/
import Canon.Hyperbolic.PoincareExtension
import Canon.Published2.Hyperbolic.Hull

/-!
# Ideal prisms

Two regular polygons with their vertices at infinity, one the translate of the other along their
common axis, span a polyhedron whose remaining faces are quadrilaterals. Its dihedral angles, `α` at
the edges of the two polygons and `β = π - 2α` at the other edges, determine the distance of the
polygons. To compute its volume it is cut into sectors, and each sector is exchanged for an infinite
cone over one of the quadrilaterals.

## Main definitions

* `Published2.Hyperbolic.prismHeight n α`: the distance of the planes of the two polygons.
* `Published2.Hyperbolic.idealPrism n α`: the polyhedron `N_{α, β}`.
* `Published2.Hyperbolic.sectorTriangle n s`: the vertices of the triangles that bound a sector.
* `Published2.Hyperbolic.prismSector n α`: the sector `S_{α, β}`.
* `Published2.Hyperbolic.quadrilateralCone n α`: the infinite cone `Q` over a quadrilateral.
-/

open Hyperbolic Real
open scoped OnePoint

noncomputable section

namespace Published2.Hyperbolic

/-- The distance between the two base planes of the polyhedron `N_{α, β}` with `n`-gonal bases: the
number `d > 0` with `tanh (d / 2) tan α = tan (π / n)`. It grows from `0` to `∞` as the angle `α` at
the bases falls from `π / 2` to `π / n`.

See more: thurston-gt3m-notes p.181
Convention: for `n ≥ 3` and `π / n < α < π / 2`, where `β = π - 2α` lies between `0` and `(n - 2)π / n`; for other numbers the same formula has no geometric meaning. -/
def prismHeight (n : ℕ) (α : ℝ) : ℝ :=
  log (sin (α + π / n) / sin (α - π / n))

/-- Thurston's polyhedron **`N_{α, β}`**: two regular `n`-gons with their vertices at infinity lie
symmetrically in two planes, and corresponding vertices are joined by geodesics. The quadrilateral
sides meet one another at the angle `β` and the two bases at the angle `α`, where `2α + β = π`.

See more: thurston-gt3m-notes p.179
Convention: `n ≥ 3` and `π / n < α < π / 2`, and `β` is not an argument, being `π - 2α`. The polyhedron is determined up to isometry; here the vertical line over `0` is its axis, and its vertices are the `n`-th roots of unity and their multiples by `exp d`, for `d` the distance of the planes. -/
def idealPrism (n : ℕ) (α : ℝ) : Set UpperHalfSpace :=
  hull {x | ∃ v : ℂ, v ^ n = 1 ∧
    (x = Sum.inr (v : OnePoint ℂ) ∨ x = Sum.inr ((exp (prismHeight n α) * v : ℂ) : OnePoint ℂ))}

/-- The vertices of the triangle of a regular ideal `n`-gon that joins the centre of the polygon to
one of its sides, where the polygon lies at the signed distance `s` from the unit hemisphere: the
centre, which is a point of hyperbolic space, and two consecutive vertices, which are at infinity.
For `s = 0` and `s = prismHeight n α` these are the lower and the upper triangle `T₁` and `T₂` of
the sector `S_{α, β}`.

See more: thurston-gt3m-notes p.180
Convention: the centre lies over `0`, and the vertices on the rays of the angles `0` and `2π / n`. -/
def sectorTriangle (n : ℕ) (s : ℝ) : Set (UpperHalfSpace ⊕ OnePoint ℂ) :=
  {Sum.inl (.mk 0 (exp s) (exp_pos s)), Sum.inr ((exp s : ℂ) : OnePoint ℂ),
    Sum.inr ((exp s * Complex.exp (2 * π * Complex.I / n) : ℂ) : OnePoint ℂ)}

/-- The sector **`S_{α, β}`** of the polyhedron `N_{α, β}`, one of `n` congruent pieces: the bases
are divided into `n` congruent triangles, and corresponding triangles `T₁` and `T₂` are joined by
geodesics.

See more: thurston-gt3m-notes p.180
Convention: of the `n` sectors it is the one between the angles `0` and `2π / n`. -/
def prismSector (n : ℕ) (α : ℝ) : Set UpperHalfSpace :=
  hull (sectorTriangle n 0 ∪ sectorTriangle n (prismHeight n α))

/-- The region **`Q = (S_{α, β} ∪ C₂) - C₁`**, where `C₁` and `C₂` are the infinite cones over the
triangles `T₁` and `T₂` that bound the sector `S_{α, β}` below and above. As the two cones are
isometric it has the volume of the sector, and it is the infinite cone over an ideal quadrilateral,
a side of `N_{α, β}`.

See more: thurston-gt3m-notes p.180
Convention: the cones have their apex at `∞`; the face of `C₁` that it shares with the cone over the quadrilateral is removed too. -/
def quadrilateralCone (n : ℕ) (α : ℝ) : Set UpperHalfSpace :=
  (prismSector n α ∪ hull (insert (Sum.inr ∞) (sectorTriangle n (prismHeight n α)))) \
    hull (insert (Sum.inr ∞) (sectorTriangle n 0))

end Published2.Hyperbolic

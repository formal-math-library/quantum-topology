/-
The elementary cubes of the integer lattice, their cells and the open stars of points.
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic

/-!
# Elementary cubes

The hyperplanes on which a coordinate is an integer cut the space `ℝᵈ` into unit cubes.  The faces
of these cubes, of all dimensions, are the elementary cubes; without their proper faces they are the
cells of a cell decomposition of `ℝᵈ`.

## Main definitions

* `Published3.ElementaryCube d`: the elementary cubes of `ℝᵈ`, with their dimension `dim`.
* `Published3.ElementaryCube.toSet`, `Published3.ElementaryCube.cell`: the closed cube and the open
  cell as sets of points.
* `Published3.cubicalStar x`: the open star of the point `x`.
-/

namespace Published3

variable {d : ℕ}

/-- An **elementary cube** of `ℝᵈ`: a product of `d` intervals, each of which is either a point
`[l]` or an interval `[l, l + 1]`, for an integer `l`. It is recorded by its lowest vertex and by
the set of the coordinates in which it has length one. The elementary cubes of `ℝ³` with two such
coordinates are the unit squares of the lattice `ℤ³`, each parallel to one of the three coordinate
planes.

Original citation: Kaczynski, Mischaikow, Mrozek, Computational Homology.
See more: Hiraoka, Tsunoda, Limit theorems for random cubical homology, arXiv:1612.08485, Section 2.1;
Wang and Wei, Objective-oriented persistent homology, arXiv:1412.2368
Convention: the coordinates are numbered from 0; the set of points of the cube is `ElementaryCube.toSet`. -/
@[ext]
structure ElementaryCube (d : ℕ) where
  /-- The lowest vertex of the cube. -/
  corner : Fin d → ℤ
  /-- The coordinates in which the cube has length one. -/
  directions : Finset (Fin d)
deriving DecidableEq

namespace ElementaryCube

/-- The elementary cube `Q` as a set of points of `ℝᵈ`, the product of its intervals: it is
`[l, l + 1]` in the coordinates in which the cube has length one and the point `l` in the others,
where `l` is the coordinate of the lowest vertex.

Original citation: Kaczynski, Mischaikow, Mrozek, Computational Homology.
See more: Hiraoka, Tsunoda, Limit theorems for random cubical homology, arXiv:1612.08485, Section 2.1;
Wang and Wei, Objective-oriented persistent homology, arXiv:1412.2368 -/
def toSet (Q : ElementaryCube d) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i =>
    if i ∈ Q.directions then Set.Icc (Q.corner i : ℝ) (Q.corner i + 1) else {(Q.corner i : ℝ)}

/-- The **elementary cell** of the elementary cube `Q`, the cube without its proper faces: it is the
open interval between `l` and `l + 1` in the coordinates in which the cube has length one and the
point `l` in the others.

Original citation: Kaczynski, Mischaikow, Mrozek, Computational Homology.
See more: Wang and Wei, Objective-oriented persistent homology, arXiv:1412.2368 -/
def cell (Q : ElementaryCube d) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i =>
    if i ∈ Q.directions then Set.Ioo (Q.corner i : ℝ) (Q.corner i + 1) else {(Q.corner i : ℝ)}

/-- The **dimension** of an elementary cube: the number of the coordinates in which it has length
one.

Original citation: Kaczynski, Mischaikow, Mrozek, Computational Homology.
See more: Hiraoka, Tsunoda, Limit theorems for random cubical homology, arXiv:1612.08485, Section 2.1;
Wang and Wei, Objective-oriented persistent homology, arXiv:1412.2368 -/
def dim (Q : ElementaryCube d) : ℕ :=
  Q.directions.card

end ElementaryCube

/-- The **open star** of the point `x` of `ℝᵈ` in the decomposition of the space into elementary
cells: the union of the cells of the elementary cubes that contain `x`.

See more: standard textbooks -/
def cubicalStar (x : Fin d → ℝ) : Set (Fin d → ℝ) :=
  ⋃ (Q : ElementaryCube d) (_ : x ∈ Q.toSet), Q.cell

end Published3

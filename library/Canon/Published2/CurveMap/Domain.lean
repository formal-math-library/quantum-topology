/-
Domains of a combinatorial Heegaard diagram, nice diagrams, and the Maslov index.
-/
import Canon.Published2.CurveMap
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.Rat

/-!
# Domains of a combinatorial Heegaard diagram

A Heegaard diagram whose regions are discs is recorded by a combinatorial map with two families of
circles.  The domains that connect two generators, the nice diagrams, in which the Floer complex can
be read off, and the Maslov index of a domain are then matters of counting.  As in
`Published2.CurveMap`, a formal sum of regions is given by the integer of the region at every
corner.

## Main definitions

* `Published2.CurveMap.IsNice M w`: every region of `M` that is not in `w` is a bigon or a square.
* `Published2.CurveMap.IsConnectingDomain M w x y f`: `f` is a domain from `x` to `y` that avoids
  `w`.
* `Published2.CurveMap.eulerMeasure M f`, `Published2.CurveMap.pointMeasure M x f`: the Euler
  measure and the point measure of a domain.
* `Published2.CurveMap.maslovIndex M x y f`: the Maslov index of a domain from `x` to `y`.
-/

namespace Published2.CurveMap

variable {D V E F : Type*} [Finite D] (M : CurveMap D V E F)

/-- The diagram is **nice** with respect to the set `w` of regions, those that contain a basepoint:
every other region is a bigon or a square, that is, it has two or four corners.

See more: sarkar-wang-algorithm-heegaard-floer p.5 -/
def IsNice (w : Set F) : Prop :=
  ∀ d, M.face d ∉ w → Nat.card {d' // M.face d' = M.face d} = 2 ∨ M.IsSquareAt d

open scoped Classical in
/-- The integers `f` on the corners are the coefficients of a **domain from `x` to `y`**, for two
sets `x` and `y` of crossings, that avoids the set `w` of regions: they are constant on the regions,
they are zero on the regions of `w`, and the part of the boundary of the domain that runs along the
circles of the first family has the boundary `y - x`.

See more: sarkar-wang-algorithm-heegaard-floer p.3
Convention: in the source `x` and `y` are generators, with one crossing on every circle, which is not asked here; for `w` the regions of the basepoints these are the domains of `π₂⁰(x, y)`, for `w` empty those of `π₂(x, y)`. -/
structure IsConnectingDomain (w : Set F) (x y : Set V) (f : D → ℤ) : Prop where
  /-- The integers are constant on the regions. -/
  isRegionConstant : M.IsRegionConstant f
  /-- The integers are zero on the regions of `w`. -/
  eq_zero : ∀ d, M.face d ∈ w → f d = 0
  /-- The boundary along the first family goes from `x` to `y`. -/
  boundary : ∀ v, M.firstBoundary f v = (if v ∈ y then 1 else 0) - if v ∈ x then 1 else 0

/-- The **Euler measure** of the domain with the coefficients `f`: it is additive, and that of a
region with `n` corners is `1 - n / 4`.

See more: sarkar-wang-algorithm-heegaard-floer p.4
Convention: a region with `2n` corners is the source's `2n`-gon, of measure `1 - n / 2`; written as a sum over corners, each of which carries its part of the measure of its region. -/
noncomputable def eulerMeasure (f : D → ℤ) : ℚ :=
  ∑ᶠ d, (f d : ℚ) * (1 / Nat.card {d' // M.face d' = M.face d} - 1 / 4)

/-- The **point measure** of the domain with the coefficients `f` at the set `x` of crossings: the
sum, over the crossings in `x`, of the average of the coefficients of the four corners there.

See more: sarkar-wang-algorithm-heegaard-floer p.4 -/
noncomputable def pointMeasure (x : Set V) (f : D → ℤ) : ℚ :=
  ∑ᶠ (d) (_ : M.vert d ∈ x), (f d : ℚ) / 4

/-- The **Maslov index** of the domain with the coefficients `f` from `x` to `y`, by Lipshitz's
formula: its Euler measure plus its point measures at `x` and at `y`.

See more: sarkar-wang-algorithm-heegaard-floer p.4
Convention: defined by the formula, which the source states as a proposition on the expected dimension of the space of holomorphic curves. -/
noncomputable def maslovIndex (x y : Set V) (f : D → ℤ) : ℚ :=
  M.eulerMeasure f + M.pointMeasure x f + M.pointMeasure y f

end Published2.CurveMap

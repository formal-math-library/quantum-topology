/-
The combinatorial map of two transverse families of circles on a surface.
-/
import Canon.CombinatorialMap.Basic
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Two families of circles as a combinatorial map

Two families of circles on a closed oriented surface, such as the `α`- and the `β`-circles of a
Heegaard diagram, where circles of one family are disjoint and circles of different families cross
transversally, form a graph with four edges at each crossing.  When its complement consists of
discs, the surface with the circles is recorded by the combinatorial map of this graph and the
family of every edge.  The four quarters around the crossings are the corners of the regions; the
quarter between a dart and the next one counterclockwise is named by the first of the two, and it
lies in the face to the left of this dart.

## Main definitions

* `Published2.CurveMap D V E F`: a combinatorial map with four darts at every vertex, whose edges
  belong alternately to two families.
* `Published2.CurveMap.IsSquareAt`: the region of a corner is a square.
* `Published2.CurveMap.IsRegionConstant`: a function on the corners comes from a formal sum of
  regions, a 2-chain.
* `Published2.CurveMap.firstBoundary`: the boundary of the part of the boundary of a 2-chain that
  runs along the circles of the first family.
* `Published2.CurveMap.IsBalancedAt`: a 2-chain is balanced at a crossing.
-/

namespace Published2

/-- The *combinatorial map of two transverse families of circles* on a closed oriented surface: a
combinatorial map with four darts at every vertex and a set `first` of edges, those that lie on
circles of the first family, such that of two neighbouring darts at a vertex exactly one belongs
to the first family.  The circles are found by going straight on at each vertex.

See more: standard textbooks
Convention: circles without crossings do not appear, and the regions are discs, as the faces of every combinatorial map. -/
structure CurveMap (D V E F : Type*) [Finite D] extends CombinatorialMapB D V E F where
  /-- The edges on the circles of the first family. -/
  first : Set E
  /-- Four turns around a vertex lead back to the same dart. -/
  rot_four : ∀ d, rot (rot (rot (rot d))) = d
  /-- Two turns do not. -/
  rot_two_ne : ∀ d, rot (rot d) ≠ d
  /-- Neighbouring darts at a vertex belong to different families. -/
  edge_rot_mem_iff : ∀ d, edge (rot d) ∈ first ↔ edge d ∉ first

namespace CurveMap

variable {D V E F : Type*} [Finite D] (M : CurveMap D V E F)

/-- The region that has the corner `d` is a *square*: it has exactly four corners.

See more: sarkar-wang-algorithm-heegaard-floer p.5 ; sarkar-wang-algorithm-heegaard-floer p.4 -/
def IsSquareAt (d : D) : Prop :=
  Nat.card {d' // M.face d' = M.face d} = 4

/-- The integers `f` on the corners are *constant on the regions*: two corners of the same region
have the same integer.  So they are the coefficients of a 2-chain, a formal sum of regions.

See more: sarkar-wang-algorithm-heegaard-floer p.3 -/
def IsRegionConstant (f : D → ℤ) : Prop :=
  ∀ d d', M.face d = M.face d' → f d = f d'

/-- The integers `f` on the corners are the coefficients of a 2-chain `φ`.  Its boundary `∂φ` has a
part `(∂φ)|α` that runs along the circles of the first family, and this is the coefficient at the
crossing `v` of the 0-chain `∂((∂φ)|α)`.

Along a dart `d` that leaves `v` the boundary `∂φ` has the coefficient `f d - f (M.rot.symm d)`,
that of the region on the left minus that of the region on the right.  The boundary of the dart has
the coefficient `-1` at `v`, where it starts.

See more: sarkar-wang-algorithm-heegaard-floer p.3 -/
noncomputable def firstBoundary (f : D → ℤ) (v : V) : ℤ :=
  ∑ᶠ (d) (_ : M.vert d = v ∧ M.edge d ∈ M.first), -(f d - f (M.rot.symm d))

/-- The integers `f` on the corners, the coefficients of a 2-chain `φ`, are *balanced* at the
crossing `v`: the coefficient of `∂((∂φ)|α)` at `v` is zero.  For a domain, a 2-chain that connects
the generator `x` to the generator `y`, this says that the crossing belongs to both or to neither of
`x` and `y`.

See more: sarkar-wang-algorithm-heegaard-floer p.3 -/
def IsBalancedAt (f : D → ℤ) (v : V) : Prop :=
  M.firstBoundary f v = 0

end CurveMap

end Published2

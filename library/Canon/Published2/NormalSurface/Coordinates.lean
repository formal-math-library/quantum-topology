/-
Normal coordinates on the tetrahedra of a simplicial complex.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Card

/-!
# Normal coordinates

A normal surface meets each tetrahedron of a triangulation in triangles and quadrilaterals of seven
types. The numbers of these discs are the normal coordinates of the surface. Here the triangulation
is an abstract simplicial complex with linearly ordered vertices, its tetrahedra are the faces with
four vertices, and `v s P` is the number of discs of the type `P` in the tetrahedron `s`.

## Main definitions

* `discTypes s`: the seven disc types in a tetrahedron.
* `cornerArcs x s F u`: the number of normal arcs at a corner of a face of a tetrahedron.
* `edgePoints x s e`: the number of points on an edge of a tetrahedron.
* `SatisfiesConditions K v`: the nonnegativity, matching and quadrilateral conditions.
* `edgeWeight K v e`: the number of points on an edge of the complex.
-/

namespace Published2.NormalSurface

open Finset

variable {V : Type*} [LinearOrder V]

/-- The **normal disc types** in the tetrahedron with vertex set `s`, each given by the vertices on
one side of the disc: a triangle by the vertex that it cuts off, a quadrilateral by the pair that
contains the least vertex.

See more: schleimer-sphere-recognition-lies p.6
See more: hass-lagarias-pippenger-complexity p.11
Convention: the vertices are linearly ordered, and of the two sides of a quadrilateral the one with the least vertex names it; the formula is the same for a set that does not have four vertices. -/
def discTypes (s : Finset V) : Finset (Finset V) :=
  {P ∈ s.powerset | P.card = 1 ∨ P.card = 2 ∧ ∃ a ∈ P, ∀ b ∈ s, a ≤ b}

/-- The **number of normal arcs at the corner** `u` of the triangle `F` that are left on this face
of the tetrahedron `s` by the discs in `s`, `x P` of each type `P`. These are the discs that
separate `u` from the other two vertices of `F`.

See more: hass-lagarias-pippenger-complexity p.11 -/
def cornerArcs {R : Type*} [AddCommMonoid R] (x : Finset V → R) (s F : Finset V) (u : V) : R :=
  ∑ P ∈ discTypes s with P ∩ F = {u} ∨ F \ P = {u}, x P

/-- The **number of points on the edge** `e` of the tetrahedron `s` in which it meets the discs in
`s`, `x P` of each type `P`. These are the discs that separate the ends of `e`.

See more: schleimer-sphere-recognition-lies p.7 -/
def edgePoints {R : Type*} [AddCommMonoid R] (x : Finset V → R) (s e : Finset V) : R :=
  ∑ P ∈ discTypes s with (P ∩ e).card = 1, x P

/-- The integral vector `v` of disc numbers in the tetrahedra of the complex `K` satisfies the
**three conditions on normal coordinates**, nonnegativity, matching and quadrilaterals. By a theorem
of Haken the vectors that satisfy them in a triangulated 3-manifold are the normal coordinates of
its normal surfaces.

See more: hass-lagarias-pippenger-complexity p.11
See more: hass-lagarias-pippenger-complexity p.12
See more: lackenby-algorithms-3-manifold-theory p.13
Convention: `v s P` counts only when `s` is a tetrahedron of `K`, that is a face with four vertices, and `P` one of its disc types. -/
structure SatisfiesConditions (K : PreAbstractSimplicialComplex V) (v : Finset V → Finset V → ℤ) :
    Prop where
  /-- Nonnegativity: no number of discs is negative. -/
  nonneg : ∀ s ∈ K, s.card = 4 → ∀ P ∈ discTypes s, 0 ≤ v s P
  /-- Matching: on a common face of two tetrahedra the discs of both leave equally many arcs at each
  corner. -/
  matching : ∀ s ∈ K, s.card = 4 → ∀ t ∈ K, t.card = 4 → ∀ F, F.card = 3 → F ⊆ s → F ⊆ t →
    ∀ u ∈ F, cornerArcs (v s) s F u = cornerArcs (v t) t F u
  /-- Quadrilaterals: at most one of the three types occurs in a tetrahedron. -/
  quadrilateral : ∀ s ∈ K, s.card = 4 → ∀ P ∈ discTypes s, ∀ Q ∈ discTypes s, P.card = 2 →
    Q.card = 2 → v s P ≠ 0 → v s Q ≠ 0 → P = Q

/-- The **weight of the edge** `e` for the vector `v` of disc numbers in the tetrahedra of the
complex `K`: the number of points in which a normal surface with these coordinates meets `e`. It is
the number of discs that meet `e`, divided by the valency of `e`, that is the number of triangles at
`e`.

See more: schleimer-sphere-recognition-lies p.7
Convention: for normal surfaces and an edge that is not on the boundary of the triangulated 3-manifold `K`; `0` if there are no triangles or infinitely many tetrahedra at `e`. -/
noncomputable def edgeWeight (K : PreAbstractSimplicialComplex V) (v : Finset V → Finset V → ℤ)
    (e : Finset V) : ℚ :=
  (∑ᶠ s ∈ {s ∈ K.faces | s.card = 4 ∧ e ⊆ s}, edgePoints (v s) s e : ℤ) /
    {F ∈ K.faces | F.card = 3 ∧ e ⊆ F}.ncard

end Published2.NormalSurface

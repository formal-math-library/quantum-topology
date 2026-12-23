/-
Flips between triangulations of a point configuration.
-/
import Canon.Geometry.RegularTriangulation
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Order.Minimal

/-!
# Almost-triangulations and flips

A point configuration is a finite set `A` of points of a real vector space. Its subdivisions are
given by their cells of the dimension of `A`. A subdivision that is not a triangulation, but whose
cells are simplices or have one affine dependence, the same for all of them, has exactly two
refinements, which are triangulations; one comes from the other by a flip. For the regular
subdivisions these flips are the edges of the secondary polytope of `A`.

## Main definitions

* `Published3.RegularFlip.IsSubdivision A S`: the sets `S` are the cells of a subdivision of `A`.
* `Published3.RegularFlip.IsTriangulation A T`: a subdivision into simplices.
* `Published3.RegularFlip.simplices A h`: the simplices of the regular subdivision given by the
  heights `h`.
* `Published3.RegularFlip.corank C`: the corank of a set of points.
* `Published3.RegularFlip.IsAlmostTriangulation A S`: the subdivision `S` is an
  almost-triangulation.
* `Published3.RegularFlip.refineAlong S P`: the refinement of an almost-triangulation along one
  part of its circuit.
* `Published3.RegularFlip.IsFlipOn A S T T'`: a flip from `T` to `T'` supported on `S`.
* `Published3.RegularFlip.IsRegularFlip A T T'`: a flip supported on a regular subdivision.
-/

noncomputable section

namespace Published3.RegularFlip

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The sets `S` are the cells of a polyhedral subdivision of the configuration `A`: they consist of
points of `A` and have the affine span of `A`, their convex hulls cover the convex hull of `A`, and
two of them meet in a common face. That is, the common points of two cells `C` and `D` span the
intersection of the convex hulls, and they are the points of `C` where some affine function takes
its greatest value, unless there are none.

See more: ghrs-1-efficient-triangulations p.33
Convention: `S` consists of the cells of the dimension of `A`, their faces being understood; each point of `A` is its own label; `A` is finite in the source, and any set here. -/
def IsSubdivision (A : Set E) (S : Set (Set E)) : Prop :=
  (∀ C ∈ S, C ⊆ A ∧ affineSpan ℝ C = affineSpan ℝ A) ∧
    convexHull ℝ A ⊆ ⋃ C ∈ S, convexHull ℝ C ∧
    ∀ C ∈ S, ∀ D ∈ S, convexHull ℝ C ∩ convexHull ℝ D ⊆ convexHull ℝ (C ∩ D) ∧
      ∃ f : E →ᵃ[ℝ] ℝ, ∀ x ∈ C, f x ≤ 0 ∧ (f x = 0 ↔ x ∈ D)

/-- The sets `T` are the vertex sets of the simplices of a triangulation of the configuration `A`: a
subdivision of `A` whose cells are all simplices.

See more: ghrs-1-efficient-triangulations p.34
Convention: `T` consists of the simplices of the dimension of `A`, their faces being understood. -/
def IsTriangulation (A : Set E) (T : Set (Set E)) : Prop :=
  IsSubdivision A T ∧ ∀ C ∈ T, AffineIndependent ℝ ((↑) : C → E)

/-- The simplices among the cells of the regular subdivision of the configuration `A` that the
heights `h` produce: the vertex sets of the lower facets of the lifted configuration that are
simplices. If all facets are simplices, this is a regular triangulation.

See more: standard textbooks -/
def simplices (A : Set E) (h : E → ℝ) : Set (Set E) :=
  {F | Geometry.IsLowerFacet A h F ∧ AffineIndependent ℝ ((↑) : F → E)}

/-- The corank of a finite set of points: `n - d - 1` for `n` points of dimension `d`. It is zero
for the vertices of a simplex, and one if there is one affine dependence up to scaling.

See more: ghrs-1-efficient-triangulations p.35
Convention: the source has finite sets only; an infinite set gets corank zero here. -/
def corank (C : Set E) : ℕ :=
  C.ncard - (Module.finrank ℝ (vectorSpan ℝ C) + 1)

/-- The subdivision `S` of the configuration `A` is an almost-triangulation: it is not a
triangulation, all its cells have corank at most one, and all cells of corank one contain the same
circuit `Z`, a minimal affinely dependent set of points.

See more: ghrs-1-efficient-triangulations p.36 -/
def IsAlmostTriangulation (A : Set E) (S : Set (Set E)) : Prop :=
  IsSubdivision A S ∧ ¬ IsTriangulation A S ∧ (∀ C ∈ S, corank C ≤ 1) ∧
    ∃ Z, Minimal (fun D : Set E => ¬ AffineIndependent ℝ ((↑) : D → E)) Z ∧
      ∀ C ∈ S, corank C = 1 → Z ⊆ C

/-- The refinement of an almost-triangulation `S` along a set `P` of points, one of the two parts of
its circuit: the simplices of `S` are kept, and every other cell `C` is divided into the simplices
`C \ {x}`, `x ∈ P`. The points of the circuit that have positive coefficients in its affine
dependence form one part, those with negative coefficients the other.

See more: standard textbooks -/
def refineAlong (S : Set (Set E)) (P : Set E) : Set (Set E) :=
  {C ∈ S | AffineIndependent ℝ ((↑) : C → E)} ∪
    {F | ∃ C ∈ S, ¬ AffineIndependent ℝ ((↑) : C → E) ∧ ∃ x ∈ P, F = C \ {x}}

/-- The triangulations `T` and `T'` of the configuration `A` are connected by a flip supported on
the almost-triangulation `S`: they are the only two triangulations of `A` that refine `S`, every
simplex lying in a cell of `S`.

See more: ghrs-1-efficient-triangulations p.37 -/
def IsFlipOn (A : Set E) (S T T' : Set (Set E)) : Prop :=
  IsAlmostTriangulation A S ∧ T ≠ T' ∧
    ∀ U, IsTriangulation A U ∧ (∀ C ∈ U, ∃ D ∈ S, C ⊆ D) ↔ U = T ∨ U = T'

/-- The triangulations `T` and `T'` of the finite set `A` are connected by a flip supported on a
regular subdivision. They are then regular triangulations, vertices of the secondary polytope of
`A`, and the flips of this kind are its edges.

See more: standard textbooks -/
def IsRegularFlip (A : Set E) (T T' : Set (Set E)) : Prop :=
  A.Finite ∧ ∃ h : E → ℝ, IsFlipOn A {F | Geometry.IsLowerFacet A h F} T T'

end Published3.RegularFlip

end

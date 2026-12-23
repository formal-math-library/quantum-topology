/-
Circuits of a point configuration, and flips of its triangulations.
-/
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Flips of triangulations

A configuration `p : J → E` of labelled points of a real vector space is given.  A triangulation of
it is described by the sets of labels of its maximal simplices.  A circuit is a minimal affinely
dependent set `Z` of labels; it has two parts `P` and `N`, the labels with positive and with
negative coefficient in the affine dependence of its points.  The convex hull of `Z` has two
triangulations without further vertices: one consists of the simplices `Z \ {x}` with `x ∈ P`, the
other one of those with `x ∈ N`.  A flip replaces the first one by the second one inside a larger
triangulation.

## Main definitions

* `Published3.PointConfiguration.IsCircuit p P N`: `P` and `N` are the parts of a circuit.
* `Published3.PointConfiguration.IsFlip p P N T T'`: `T'` arises from `T` by the flip on this
  circuit.
* `Published3.PointConfiguration.IsTwoThreeFlip p T T'`: a flip that replaces two simplices by
  three.
* `Published3.PointConfiguration.IsTwoTwoFlip p T T'`: a flip that exchanges the diagonal of a
  quadrilateral.
-/

namespace Published3.PointConfiguration

variable {J E : Type*} [AddCommGroup E] [Module ℝ E] (p : J → E)

/-- The sets of labels `P` and `N` are the two parts of a **circuit** `P ∪ N` of the configuration
`p`, a minimal affinely dependent set: they are disjoint, the convex hulls of their points meet, and
the points of `P ∪ N` become affinely independent when any one of them is left out.  In the affine
dependence of the points of the circuit, which is unique up to a factor, the coefficients have one
sign on `P` and the other one on `N`.

See more: ghrs-1-efficient-triangulations p.35
Convention: the pair `(P, N)` is the source's `(Z₊, Z₋)` or `(Z₋, Z₊)`, which differ by the sign of the dependence. -/
structure IsCircuit (P N : Set J) : Prop where
  disjoint : Disjoint P N
  nonempty_inter : (convexHull ℝ (p '' P) ∩ convexHull ℝ (p '' N)).Nonempty
  affineIndependent : ∀ x ∈ P ∪ N, AffineIndependent ℝ fun y : ↥((P ∪ N) \ {x}) => p y

/-- The triangulation `T'` arises from the triangulation `T` by the **flip** on the circuit with the
parts `P` and `N`.  Put `Z = P ∪ N`.  The simplices `Z \ {x}` with `x ∈ P` belong to `T` and have
the same link in it: for some non-empty set `L` of sets of labels outside `Z`, the maximal simplices
of `T` that contain `Z \ {x}` are the sets `(Z \ {x}) ∪ τ` with `τ ∈ L`, for every `x ∈ P`.  In `T'`
they are replaced by the sets `(Z \ {x}) ∪ τ` with `x ∈ N` and `τ ∈ L`, and the other maximal
simplices are kept.

See more: ghrs-1-efficient-triangulations p.37
Convention: a triangulation is given by the label sets of its maximal simplices, and `T` may be any collection of sets of labels; for a triangulation `T` of the configuration, the source's almost-triangulation has the cells `Z ∪ τ` in place of the simplices that change, and `T`, `T'` are its two refinements. -/
def IsFlip (P N : Set J) (T T' : Set (Set J)) : Prop :=
  IsCircuit p P N ∧ ∃ L : Set (Set J), L.Nonempty ∧ (∀ τ ∈ L, Disjoint τ (P ∪ N)) ∧
    (∀ x ∈ P, {σ ∈ T | (P ∪ N) \ {x} ⊆ σ} = {σ | ∃ τ ∈ L, σ = (P ∪ N) \ {x} ∪ τ}) ∧
    T' = {σ ∈ T | ∀ x ∈ P, ¬(P ∪ N) \ {x} ⊆ σ} ∪ {σ | ∃ x ∈ N, ∃ τ ∈ L, σ = (P ∪ N) \ {x} ∪ τ}

/-- The triangulation `T'` arises from the triangulation `T` by a **2–3 flip**, the flip on a
circuit with a part `P` of two points and a part `N` of three points.  In dimension three, two
tetrahedra of `T` with the common triangle `N` and the apexes `P` are replaced by the three
tetrahedra around the segment that joins the apexes, a segment which meets the triangle.

See more: ghrs-1-efficient-triangulations p.37
Convention: the relation is directed, from the two simplices to the three; the source's flip leads both ways. The configuration may have any dimension; in dimension three the maximal simplices that change are the tetrahedra with four vertices in the circuit. -/
def IsTwoThreeFlip (T T' : Set (Set J)) : Prop :=
  ∃ P N : Set J, P.ncard = 2 ∧ N.ncard = 3 ∧ IsFlip p P N T T'

/-- The triangulation `T'` arises from the triangulation `T` by a **2–2 flip**, the flip on a
circuit of four points with two parts of two points each.  These are the corners of a convex
quadrilateral in a plane; `T` divides it into two triangles by the diagonal `N`, and `T'` by the
diagonal `P`.  In dimension two this is all that changes.  In dimension three the triangles are
sides of two or four tetrahedra with one further vertex, on one side of the plane of the
quadrilateral (external flip), or two further vertices, on both sides of it (internal flip).

See more: ghrs-1-efficient-triangulations p.37
Convention: the configuration may have any dimension; the source has dimension three. -/
def IsTwoTwoFlip (T T' : Set (Set J)) : Prop :=
  ∃ P N : Set J, P.ncard = 2 ∧ N.ncard = 2 ∧ IsFlip p P N T T'

end Published3.PointConfiguration

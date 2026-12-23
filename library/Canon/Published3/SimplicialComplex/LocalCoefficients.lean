/-
Simplicial cochains with local coefficients.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Finset.Max

/-!
# Simplicial cochains with local coefficients

A system of local coefficients on a simplicial complex has a group `A v` at every vertex `v`, and
the coefficients at one end of an edge are carried to those at the other end. When the vertices are
linearly ordered, the value of a cochain on a simplex can be taken in the group at its greatest
vertex.

## Main definitions

* `Published3.LocalCoefficients K A`: the systems of local coefficients with the groups `A v`.
* `Published3.greatestVertex K s`, `Published3.faceOpposite K s v h`: the greatest vertex of a
  simplex and its face opposite a vertex.
* `Published3.localCoboundary L c`: the coboundary of a cochain with local coefficients.
-/

namespace Published3

variable {V : Type*} [LinearOrder V]

/-- A **system of local coefficients** on the simplicial complex `K`, with the abelian group `A v`
of coefficients at every vertex `v`.  A homomorphism carries the coefficients at one end of an edge
to those at the other end.  Along two sides of a triangle the coefficients are carried as along its
third side.

Original citation: Steenrod, Homology with local coefficients.
See more: standard notion (Miller, Lectures on Algebraic Topology (after Steenrod, 1943))
Convention: the system is given on the edges of the complex, of which the two ends may agree, in place of all paths in a space. -/
structure LocalCoefficients (K : PreAbstractSimplicialComplex V) (A : V → Type*)
    [∀ v, AddCommGroup (A v)] where
  /-- The coefficients at the vertex `w` are carried to the vertex `v`. -/
  carry {v w : V} (h : {v, w} ∈ K.faces) : A w →+ A v
  /-- The coefficients that stay at their vertex do not change. -/
  carry_self {v : V} (h : {v, v} ∈ K.faces) (a : A v) : carry h a = a
  /-- Two sides of a triangle carry the coefficients as the third side does. -/
  carry_carry {v w x : V} (hvw : {v, w} ∈ K.faces) (hwx : {w, x} ∈ K.faces)
    (hvx : {v, x} ∈ K.faces) (h : {v, w, x} ∈ K.faces) (a : A x) :
    carry hvw (carry hwx a) = carry hvx a

/-- The greatest vertex of the simplex `s` of the simplicial complex `K`. -/
def greatestVertex (K : PreAbstractSimplicialComplex V) (s : K.faces) : V :=
  s.1.max' (K.isRelLowerSet_faces s.2).1

/-- The face of the simplex `s` opposite its vertex `v`, if it is not empty. -/
def faceOpposite (K : PreAbstractSimplicialComplex V) (s : K.faces) (v : V)
    (h : (s.1.erase v).Nonempty) : K.faces :=
  ⟨s.1.erase v, (K.isRelLowerSet_faces s.2).2 (s.1.erase_subset v) h⟩

/-- The greatest vertices of a simplex and of one of its faces are the ends of an edge. -/
theorem pair_greatestVertex_mem (K : PreAbstractSimplicialComplex V) (s : K.faces) (v : V)
    (h : (s.1.erase v).Nonempty) :
    {greatestVertex K s, greatestVertex K (faceOpposite K s v h)} ∈ K.faces :=
  (K.isRelLowerSet_faces s.2).2 (Finset.insert_subset (s.1.max'_mem _)
    (Finset.singleton_subset_iff.2 (s.1.erase_subset v (Finset.max'_mem _ h))))
    (Finset.insert_nonempty _ _)

variable {K : PreAbstractSimplicialComplex V} {A : V → Type*} [∀ v, AddCommGroup (A v)]

/-- The **coboundary with local coefficients** of the simplicial cochain `c` of the complex `K`, for
the system `L` of local coefficients.  The value of the cochain on a simplex lies in the group at
the greatest vertex of the simplex.  The value of the coboundary on `s` is the alternating sum of
the values of `c` on the faces opposite the vertices of `s`, each carried to the greatest vertex of
`s`.

Original citation: Steenrod, Homology with local coefficients.
See more: standard notion (Miller, Lectures on Algebraic Topology (after Steenrod, 1943))
Convention: the vertices are ordered, the sign of the face opposite the `i`-th vertex is `(-1) ^ i`, counted from `0`, and the coboundary is zero on vertices. -/
def localCoboundary (L : LocalCoefficients K A) (c : ∀ s : K.faces, A (greatestVertex K s))
    (s : K.faces) : A (greatestVertex K s) :=
  ∑ v ∈ s.1, if h : (s.1.erase v).Nonempty then (-1 : ℤ) ^ (s.1.filter (· < v)).card •
    L.carry (pair_greatestVertex_mem K s v h) (c (faceOpposite K s v h)) else 0

end Published3

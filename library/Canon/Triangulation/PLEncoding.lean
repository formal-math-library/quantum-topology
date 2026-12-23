/-
Piecewise linear homeomorphisms of finite simplicial complexes as finite data.
-/
import Canon.Manifold3.SphereRecognition
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Topology.Homeomorph.Defs

/-!
# Encodings of piecewise linear homeomorphisms

A finite simplicial complex is given, as elsewhere, by a number `n` and a list of simplices on the
labels `0, …, n`; its space is `Manifold3.tetrahedraSpace`.  A point with rational barycentric
coordinates is given by the list of their numerators over a common denominator, and a subdivision
by a list of such points and a list of simplices on the numbers of these points.  A piecewise
linear homeomorphism is given by two subdivisions with one list of simplices.

## Main definitions

* `PLEncoding.IsRationalSubdivision c P L`: the points `P` and simplices `L` subdivide the
  complex `c`.
* `PLEncoding.IsEncodingOf c e f`: the data `e` encode the homeomorphism `f`.
-/

namespace PLEncoding

open AbstractSimplicialComplex Manifold3

/-- The point whose barycentric coordinates with respect to the labels `0, …, n` are the entries
of the list `a` divided by their sum. -/
noncomputable def ratPoint (n : ℕ) (a : List ℕ) : Fin (n + 1) → ℝ :=
  fun i => (a.getD i 0 : ℝ) / a.sum

/-- The point with the number `j` in the list `P`. -/
noncomputable def point (n : ℕ) (P : List (List ℕ)) (j : ℕ) : Fin (n + 1) → ℝ :=
  ratPoint n (P.getD j [])

/-- The list `P` of points and the list `L` of simplices form a *rational subdivision* of the
complex that `c = (n, L₀)` writes: every member of `P` gives the `n + 1` numerators, not all
zero, of the barycentric coordinates of a point; different numbers used in `L` give different
points; and the nonempty subsets of the sets of points of the members of `L` are the simplices of
a simplicial complex whose space is that of `c` and each of whose simplices lies in a simplex of
`c`.

See more: standard textbooks
Convention: barycentric coordinates are given by natural numerators over their sum; a simplex is a list of positions in `P`, counted from 0; order and repetition are immaterial, faces may be left out. -/
def IsRationalSubdivision (c : ℕ × List (List ℕ)) (P L : List (List ℕ)) : Prop :=
  (∀ a ∈ P, a.length = c.1 + 1 ∧ a.sum ≠ 0) ∧ (∀ l ∈ L, ∀ j ∈ l, j < P.length) ∧
    Set.InjOn (point c.1 P) {j | ∃ l ∈ L, j ∈ l} ∧
    ∃ K : Geometry.SimplicialComplex ℝ (Fin (c.1 + 1) → ℝ),
      (∀ s : Finset (Fin (c.1 + 1) → ℝ), s ∈ K.faces ↔
        s.Nonempty ∧ ∃ l ∈ L, (s : Set (Fin (c.1 + 1) → ℝ)) ⊆ point c.1 P '' {j | j ∈ l}) ∧
      K.space = tetrahedraSpace c ∧
      ∀ s ∈ K.faces, ∃ l ∈ c.2, convexHull ℝ (s : Set (Fin (c.1 + 1) → ℝ)) ⊆
        closedFace (Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ l)

/-- The data `e = (P, Q, L)` encode the self-homeomorphism `f` of the space of the complex `c`:
`(P, L)` and `(Q, L)` are rational subdivisions of `c`, and `f` is linear on every simplex of the
first and carries the point with number `j` in `P` to the one with number `j` in `Q`; it is thus
the piecewise linear map of the simplicial isomorphism of the two subdivisions.

See more: standard textbooks
Convention: the isomorphism is given by numbering corresponding vertices alike, so that the two subdivisions share one list of simplices. -/
def IsEncodingOf (c : ℕ × List (List ℕ)) (e : List (List ℕ) × List (List ℕ) × List (List ℕ))
    (f : tetrahedraSpace c ≃ₜ tetrahedraSpace c) : Prop :=
  IsRationalSubdivision c e.1 e.2.2 ∧ IsRationalSubdivision c e.2.1 e.2.2 ∧
    ∀ l ∈ e.2.2, ∀ w : ℕ → ℝ, (∀ j, 0 ≤ w j) → ∑ j ∈ l.toFinset, w j = 1 →
      ∀ x : tetrahedraSpace c,
        (x : Fin (c.1 + 1) → ℝ) = ∑ j ∈ l.toFinset, w j • point c.1 e.1 j →
        (f x : Fin (c.1 + 1) → ℝ) = ∑ j ∈ l.toFinset, w j • point c.1 e.2.1 j

end PLEncoding

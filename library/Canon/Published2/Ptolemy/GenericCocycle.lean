/-
The cocycle on a truncated simplex that a generic tuple of cosets determines.
-/
import Canon.Published2.CounterDiagonal.Decomposition
import Canon.Published2.Ptolemy.Coordinates
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Generic cocycles on a truncated simplex

Let `N` be the group of upper triangular matrices with ones on the diagonal. A simplex with
truncated vertices has long edges, which come from the edges of the simplex, and short edges, one
at each corner of its faces. A `(G, N)`-cocycle labels the edges by matrices, the short ones by
elements of `N`, so that the product around each face is `1`. Such a labelling consists of the
quotients `(F a)⁻¹ * F b` of matrices `F a` at the vertices `a` of the truncated simplex. A generic
tuple of cosets of `N` determines one whose long edges have counter-diagonal labels.

## Main definitions

* `Published2.Ptolemy.IsGenericCocycle F`: the quotients of the matrices `F` are a generic cocycle.
-/

namespace Published2.Ptolemy

/-- The matrices `F i j` at the vertices of a truncated `k`-simplex, where `(i, j)` is the end at
`i` of the long edge between the vertices `i` and `j` of the simplex, define a **generic
`(G, N)`-cocycle**: the labels `(F i j)⁻¹ * F i l` of the short edges lie in the group `N` of upper
triangular matrices with ones on the diagonal, the labels `(F i j)⁻¹ * F j i` of the long edges are
counter-diagonal, and the tuple of the cosets `F i j * N`, one for each `i`, is generic, which means
that its Ptolemy coordinates are units.

See more: gtz-complex-volume-sl p.30
See more: gtz-complex-volume-sl p.17
Convention: the cocycle is given by matrices at the vertices, which it determines up to a common factor on the left; the entries `F i i` play no role; the entries lie in any commutative ring, in the source they are complex and the determinants are one. -/
structure IsGenericCocycle {k n : ℕ} {R : Type*} [CommRing R]
    (F : Fin (k + 1) → Fin (k + 1) → Matrix (Fin n) (Fin n) R) : Prop where
  /-- The short edges have labels in `N`. -/
  exists_unipotent : ∀ i j l, j ≠ i → l ≠ i → ∃ u : Matrix (Fin n) (Fin n) R,
    u.IsUpperTriangular ∧ (∀ r, u r r = 1) ∧ F i l = F i j * u
  /-- The long edges have counter-diagonal labels. -/
  exists_isCounterDiagonal : ∀ i j, j ≠ i → ∃ q : Matrix (Fin n) (Fin n) R,
    CounterDiagonal.IsCounterDiagonal q ∧ F j i = F i j * q
  /-- The Ptolemy coordinates are units. -/
  isUnit_minor : ∀ s : Fin (k + 1) → Fin (k + 1), (∀ i, s i ≠ i) →
    ∀ (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n), IsUnit (minor (fun i => F i (s i)) t ht)

end Published2.Ptolemy

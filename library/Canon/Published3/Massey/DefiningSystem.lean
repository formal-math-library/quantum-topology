import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.SingularCohomology
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Defining systems of Massey products

The Massey product of classes of degree one is formed from a triangular array of 1-cochains
`a i j`, `0 ≤ i < j ≤ n`, whose coboundaries are the sums `∑_{i<l<j} a i l ⌣ a l j`. The entries
next to the diagonal are cocycles, and they represent the classes that are multiplied. The equation
for the corner `(0, n)` is left out: its right-hand side is the cocycle that represents the product.

With signs, the array is a matrix-valued function on paths: the upper triangular matrix with ones on
the diagonal and the values of `-a i j` above it. The equations say that this function is
multiplicative on triangles.

## Main definitions

* `Published3.Massey.cupSum a i j`: the sum of cup products on the right of the equation for
  `(i, j)`.
* `Published3.Massey.IsDefiningSystem n d a`: the equations hold for the pairs with `j - i ≤ d`.
* `Published3.Massey.pathMatrix n a σ`: the matrix of the path `σ`.
-/

universe u v

open AlgebraicTopology Simplicial

namespace Published3.Massey

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

/-- For a family `a` of singular 1-cochains, the 2-cochain `∑_{i<l<j} a i l ⌣ a l j`, a sum of
`j - i - 1` cup products. It is the right-hand side of the equation for `a i j` in a defining system
of a Massey product, and for the last pair `(0, n)` it represents the Massey product itself.

See more: garoufalidis-levine-tree-level-invariants p.20 -/
noncomputable def cupSum (a : ℕ → ℕ → singularCochain X R 1) (i j : ℕ) : singularCochain X R 2 :=
  ∑ l ∈ Finset.Ioo i j, cochainCup (LinearMap.mul R R) 1 1 (a i l) (a l j)

/-- The family `a` of singular 1-cochains is a **defining system** up to the distance `d` from the
diagonal: `δ (a i j) = ∑_{i<l<j} a i l ⌣ a l j` whenever `i < j ≤ n` and `j - i ≤ d`. For `d ≥ 1`
this makes the cochains `a i (i + 1)` cocycles. For `d = n - 1` all pairs except `(0, n)` count, and
`a` is a defining system of the Massey product of the `n` classes that these cocycles represent.

See more: garoufalidis-levine-tree-level-invariants p.20
Convention: indices run from 0 to n instead of from 1 to n + 1, and the equations are required for the pairs with j - i ≤ d only; the source's array, which serves two products of length m at once, is the case n = m + 1 and d = m - 1. -/
def IsDefiningSystem (n d : ℕ) (a : ℕ → ℕ → singularCochain X R 1) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ n → j - i ≤ d → singularCoboundary R X R 1 (a i j) = cupSum a i j

/-- The upper unitriangular matrix that a family `a` of singular 1-cochains assigns to a path `σ`, a
singular 1-simplex. It has `n + 1` rows and columns, numbered from `0`, with the entries
`-a i j σ` above the diagonal, `1` on the diagonal and `0` below it.

See more: standard notion (Dwyer, Homology, Massey products and maps between groups, 1975) -/
def pathMatrix (n : ℕ) (a : ℕ → ℕ → singularCochain X R 1)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j => if i < j then -a i j σ else if i = j then 1 else 0

end Published3.Massey

/-
The matrix of the algebraic intersection numbers of two families of curves on a surface.
-/
import Canon.Skein.Surface.SimpleDiagram
import Mathlib.Data.Matrix.Basis

/-!
# The intersection matrix of two families of curves

Let two finite families of oriented curves on an oriented surface cross transversally in finitely
many points, such as the lower and the upper circles of a Heegaard diagram.  The algebraic
intersection numbers of the curves of the first family with those of the second form a matrix.  For
a Heegaard diagram of a closed 3-manifold it presents the first homology of the manifold.

## Main definitions

* `Published2.intersectionMatrix a b v w`: the matrix, from the list of the crossings.
-/

noncomputable section

namespace Published2

variable {X ι κ : Type*} [Fintype X] [DecidableEq ι] [DecidableEq κ]

/-- The **intersection matrix** of two families of oriented curves on an oriented surface, indexed
by `ι` and `κ`, which cross transversally in the points of a finite set `X`.  The crossing `x` lies
on the curve `a x` of the first family and on the curve `b x` of the second one, and `v x` and `w x`
are the tangent vectors of these two curves there, read in positively oriented coordinates.

The entry at `(i, j)` is the algebraic intersection number of the curve `i` with the curve `j`: the
sum of the signs of their crossings.

See more: kuperberg-noninvolutory-hopf p.34
See more: fkl-unicity p.13
Convention: the rows belong to the first family; the source has the lower and the upper circles of a Heegaard diagram, given here by their crossings. -/
def intersectionMatrix (a : X → ι) (b : X → κ) (v w : X → ℂ) : Matrix ι κ ℤ :=
  ∑ x, Matrix.single (a x) (b x) (FiniteTypeSurface.crossingSign (v x) (w x))

end Published2

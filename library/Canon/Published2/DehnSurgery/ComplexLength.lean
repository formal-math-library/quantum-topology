/-
The complex length of a matrix of `SL(2, ℂ)` in triangular form.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The complex length of a matrix in triangular form

The holonomies of the meridian and the longitude of a torus end of a hyperbolic 3-manifold commute,
so that one matrix `g` puts both in upper triangular form.  Their complex lengths are the logarithms
of the numbers by which they multiply the complex plane, the squares of the diagonal entries.

## Main definition

* `Published2.DehnSurgery.complexLength g A`: the complex length of the matrix `A`, which `g` puts
  in upper triangular form.
-/

open scoped MatrixGroups

namespace Published2.DehnSurgery

/-- The **complex length** of the holonomy `A` of a curve on a torus end of a hyperbolic 3-manifold:
if `g` is a matrix such that `g⁻¹ A g` is upper triangular, this matrix acts on the complex plane as
the multiplication by `exp u` and a translation, and the complex length is `u`.  For a cusp it is `0`.

See more: murakami-intro-volume-conjecture p.35 ; thurston-gt3m-notes p.117
Convention: `u` is the principal logarithm of the square of the diagonal entry, so its imaginary part lies between `-π` and `π`, and `A` and `-A`, which are the same motion, have the same complex length; the matrix `g` carries the vector `(1, 0)` to the eigenvector of `A` that is used, and for other matrices `g` the value has no meaning. -/
noncomputable def complexLength (g A : SL(2, ℂ)) : ℂ :=
  Complex.log ((g⁻¹ * A * g) 0 0 ^ 2)

end Published2.DehnSurgery

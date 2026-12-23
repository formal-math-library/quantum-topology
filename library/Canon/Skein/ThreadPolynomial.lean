/-
Threading one polynomial along a framed link of a thickened surface.
-/
import Canon.Skein.Algebra
import Canon.Skein.Threading

/-!
# Threading a polynomial along a framed link of a thickened surface

For an oriented surface `F`, a commutative ring `R` and a unit `A` of `R`, threading a polynomial
`P = a_0 + a_1 x + ⋯ + a_n x ^ n` over `R` along a framed link `K` of the thickened surface gives
an element `[K^P]` of the skein algebra of `F`: for a framed knot it is the sum of the `a_i` times
the classes of `i` parallel copies of the knot, and for a framed link every component is treated
in this way and the results are multiplied out.

## Main definitions

* `Skein.threadPolynomial o A P b`: the element `[K^P]` for the framed link `K` swept out by the
  bands `b`.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {R : Type*} [CommRing R]

/-- The result `[K^P]` of threading the polynomial `P` along a framed link `K` of the thickened
surface `F × ℝ` of an oriented surface `F`, an element of the skein algebra of `F` over the
commutative ring `R` at the unit `A`.  The maps `b j : ℝ × ℝ → F × ℝ` parametrise the bands of
`K` as in `Skein.IsBandFamily`, one band for each of the `l` components `K_1, …, K_l`.  Write
`a_i` for the coefficient of `x ^ i` in `P`.  Then `[K^P]` is the sum over all `l`-tuples
`(i_1, …, i_l)` of natural numbers of the product `a_(i_1) ⋯ a_(i_l)` times the class of the
framed link in which each component `K_j` is replaced by `i_j` parallel copies of itself, pushed
off in the direction of its framing inside its own band; only the tuples whose entries are at
most the degree of `P` contribute.  For a framed knot this is the sum of the `a_i` times the
classes of `i` parallel copies of the knot.

See more: bonahon-wong-representations-I p.7
See more: bonahon-wong-representations-I p.8
Convention: `F` may be an oriented manifold of any dimension, the source's oriented surfaces being the case of dimension 2; the thickened surface is `F × ℝ`, as for `Skein.SkeinAlgebra.mul`; a framed link is given by a parametrisation of its bands, the parallel copies are the sub-bands of `Skein.cable`, and the sum is `Skein.thread` with the polynomial `P` on every component; along maps that do not parametrise a framed link the value is that of `Skein.thread`. -/
def threadPolynomial [T2Space F] (o : Manifold.Orientation I F) (A : Rˣ) (P : R[X]) {l : ℕ}
    (b : Fin l → ℝ × ℝ → F × ℝ) : SkeinAlgebra o R A :=
  thread (thickenedOrientation o) A P b

end Skein

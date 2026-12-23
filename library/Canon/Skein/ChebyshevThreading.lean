/-
Threading the Chebyshev polynomial `T_n` along a framed link.
-/
import Canon.Skein.Threading
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Chebyshev threading

For a framed link `L` in an oriented 3-manifold and an integer `n ≥ 0`, the Chebyshev threading
`T_n(L)` is the element of the Kauffman bracket skein module obtained by threading the Chebyshev
polynomial `T_n` along every component of `L`.  Here `T_n` is the polynomial of the first kind in
the normalisation of skein theory, `T_0 = 2`, `T_1 = z` and `T_n = z T_(n-1) - T_(n-2)`, which is
Mathlib's `Polynomial.Chebyshev.C`.

## Main definitions

* `Skein.chebyshevThread o A n b`: the Chebyshev threading `T_n(L)` of the framed link `L` swept
  out by the bands `b`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {R : Type*} [CommRing R]

/-- The Chebyshev threading `T_n(L)` of a framed link `L` with `l` components in the oriented
manifold `M`, an element of the Kauffman bracket skein module of `M` over `R` at the unit `A`.
The maps `b j : ℝ × ℝ → M` parametrise the bands of `L` as in `Skein.IsBandFamily`, one band
for each component.  Write the Chebyshev polynomial `T_n`, with `T_0 = 2`, `T_1 = z` and
`T_n = z T_(n-1) - T_(n-2)`, as the sum of the monomials `c i * z ^ i`.  Then `T_n(L)` is the sum
over all multiplicities `i 1, …, i l` of the product of the coefficients `c (i j)` times the
class of the framed link in which the `j`-th component is replaced by `i j` parallel copies of
itself, pushed off along its framing inside its own band: every component is threaded by `T_n`
on its own and the results are multiplied out.  For a link without components it is the class
of the empty link, and for a knot it is the sum of the `c i` times the classes of `i` parallel
copies of the knot.

See more: bonahon-wong-representations-I p.7
See more: bonahon-wong-representations-I p.8
Convention: a framed link is given by a parametrisation of its bands, the parallel copies are the sub-bands of `Skein.cable`, and the sum is `Skein.thread` with the polynomial `Polynomial.Chebyshev.C R n` on every component; the ground ring is any commutative ring and `A` any unit; along maps that do not parametrise a framed link the value is that of `Skein.thread`. -/
def chebyshevThread [T2Space M] (o : Manifold.Orientation I M) (A : Rˣ) (n : ℕ) {l : ℕ}
    (b : Fin l → ℝ × ℝ → M) : SkeinModule o R A :=
  thread o A (Polynomial.Chebyshev.C R n) b

end Skein

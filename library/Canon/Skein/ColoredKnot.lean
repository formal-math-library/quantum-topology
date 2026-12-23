/-
A framed knot coloured by a natural number, in the Kauffman bracket skein module.
-/
import Canon.Skein.Threading
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# A framed knot coloured by a natural number

Stacking makes the Kauffman bracket skein module of the solid torus the polynomial ring in the
core `z` of the solid torus, and the elements `e_i` with `e_0 = ∅`, `e_1 = z` and
`e_(i+1) = z e_i - e_(i-1)` are a basis of it.  For a framed knot `α` of a 3-manifold `M`, whose
framing identifies a neighbourhood of `α` with the solid torus, the knot `α` coloured `i` is the
element of the skein module of `M` obtained by replacing `α` with `e_i` in this neighbourhood.
The powers of `z` are the parallel copies of `α` inside its band, so this is the threading of the
polynomial `e_i`, the Chebyshev polynomial `S_i`, along `α`.

## Main definitions

* `Skein.coloredKnot o A i β`: the framed knot with band `β` coloured `i`, an element of the
  skein module `Skein.SkeinModule o R A`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {R : Type*} [CommRing R]

/-- The framed knot `α` **coloured `i`**, an element of the Kauffman bracket skein module of the
oriented manifold `M` over `R` at the unit `A`.  The map `β : ℝ × ℝ → M` parametrises the band of
`α` as in `Skein.IsBandFamily`.  Let `e_i` be the polynomials in `z` with `e_0 = 1`, `e_1 = z`
and `e_(i+1) = z e_i - e_(i-1)`, and write `e_i` as the sum of the monomials `c j * z ^ j`.  Then
`α` coloured `i` is the sum of the `c j` times the classes of `j` parallel copies of `α`, pushed
off along its framing inside its band: the knot `α` is replaced by `e_i` in the solid torus
around it, where `z` is the core and the empty link is `1`.  Coloured `0` it is the class of the
empty link, coloured `1` the class of `α`, and coloured `2` the class of two parallel copies of
`α` minus the class of the empty link.

See more: gilmer-masbaum-skein-surface-times-circle p.6
Convention: the framed curve is given by a parametrisation `β` of its band and the element is `Skein.thread` of the Chebyshev polynomial `Polynomial.Chebyshev.S R i`, which is `e_i`, along `β`; any commutative ring with a unit `A`, the field `ℚ(A)` being one case; any oriented smooth manifold. -/
def coloredKnot [T2Space M] (o : Manifold.Orientation I M) (A : Rˣ) (i : ℕ) (β : ℝ × ℝ → M) :
    SkeinModule o R A :=
  thread o A (Polynomial.Chebyshev.S R i) fun _ : Fin 1 => β

end Skein

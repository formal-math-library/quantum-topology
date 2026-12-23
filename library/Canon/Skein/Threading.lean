/-
Threading polynomials along framed links.
-/
import Canon.Skein.Cable
import Canon.Skein.Module
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Threading a polynomial along a framed link

For a framed link whose bands are parametrised, and a polynomial `p`, threading `p` along the link
gives an element `p(L)` of the Kauffman bracket skein module: along each component the monomial
`X ^ j` stands for `j` parallel copies of that component, and the combinations at the components
are multiplied out.  The same sum makes sense with a polynomial of its own at each component,
and is then linear in each of them; this is used to thread two components differently.

## Main definitions

* `Skein.threadFamily o A P b`: the sum for a family of polynomials, one for each component.
* `Skein.thread o A p b`: the element `p(L)`, for the link `L` swept out by the bands `b`.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {R : Type*} [CommRing R]

/-- The multilinear extension of cabling to polynomials: for bands `b i` and a polynomial `P i`
for each `i`, the sum over the multidegrees `k` of the product of the coefficients of `X ^ k i` in
`P i` times the class of the cable `cable I b k`, with `k i` parallel copies of the `i`-th band. -/
def threadFamily [T2Space M] (o : Manifold.Orientation I M) (A : Rˣ) {n : ℕ} (P : Fin n → R[X])
    (b : Fin n → ℝ × ℝ → M) : SkeinModule o R A :=
  ∑ k ∈ Fintype.piFinset fun i => (P i).support,
    (∏ i, (P i).coeff (k i)) • SkeinModule.mk o R A (cable I b k)

/-- Threading the polynomial `p` along a framed link `L` with `n` components: the element `p(L)`,
also written `[L^p]`, of the Kauffman bracket skein module of `M`.  The maps `b i : ℝ × ℝ → M`
parametrise the bands of `L` as in `Skein.IsBandFamily`, one for each component.  With `a j` the
coefficient of `X ^ j` in `p`, the element is the sum, over all multidegrees `(j₁, …, jₙ)`, of
`a j₁ ⋯ a jₙ` times the class of the framed link made of `jᵢ` parallel copies of the `i`-th
component, pushed off along the framing inside its band.  For a knot it is the sum of the `a j`
times the classes of `j` parallel copies of the knot, and for the link with no component it is
the class of the empty link.

See more: le-roots-of-unity p.2
See more: abdiel-frohman-frobenius p.5
Convention: a framed link is given by a parametrisation of its bands; the parallel copies are the sub-bands of `Skein.cable`; any commutative ring with a unit `A` and any oriented smooth manifold; maps `b` that are not a framed link contribute the default values of `Skein.cable`. -/
def thread [T2Space M] (o : Manifold.Orientation I M) (A : Rˣ) {n : ℕ} (p : R[X])
    (b : Fin n → ℝ × ℝ → M) : SkeinModule o R A :=
  threadFamily o A (fun _ => p) b

end Skein

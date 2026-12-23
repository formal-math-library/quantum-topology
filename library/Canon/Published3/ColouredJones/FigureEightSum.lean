import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

/-!
# The formula of Habiro and Lê for the figure-eight knot

The normalised coloured Jones polynomials of the figure-eight knot are given by one finite sum of
products of quantum integers.

## Main definitions

* `Published3.figureEightSum s N`: the sum for the colour `N`, for the unit `s = q^{1/2}`.
-/

namespace Published3

/-- The **formula of Habiro and Lê** for the coloured Jones polynomial of the figure-eight knot, for
the `N`-dimensional representation and with the value `1` on the unknot: the sum over `j < N` of the
products `{N - 1} {N + 1} {N - 2} {N + 2} ⋯ {N - j} {N + j}`, where `{m} = q^{m/2} - q^{-m/2}`.

See more: murakami-intro-volume-conjecture p.18
See more: murakami-intro-volume-conjecture p.16
Convention: `s` is any unit of a commutative ring, for the source's `q^{1/2}`. -/
def figureEightSum {R : Type*} [CommRing R] (s : Rˣ) (N : ℕ) : R :=
  ∑ j ∈ Finset.range N, ∏ k ∈ Finset.Icc 1 j, balancedNum s (N - k) * balancedNum s (N + k)

end Published3

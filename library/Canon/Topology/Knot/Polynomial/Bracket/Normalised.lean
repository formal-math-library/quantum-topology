import Canon.Topology.Knot.Polynomial.Jones

open LaurentPolynomial

noncomputable section

namespace Khovanov.PlaneDiagram

variable (D : PlaneDiagram)

/-- The writhe (total writhe) `w(D) = n₊ - n₋` of the oriented link diagram `D`: the sum over the
crossings of their local writhes, `+1` at a positive and `-1` at a negative crossing, that is the
number of positive crossings minus the number of negative ones. The crossing sign is
`Khovanov.PlaneDiagram.crossingSign` (right-handed crossings are positive), so the standard
positive trefoil diagram has writhe `3` and its mirror `-3`.
See more: cdm-vassiliev-book, §2.1, p. 22, prose.
Catalogue: qt-def-writhe-of-a-plane-diagram. -/
def writhe : ℤ := D.numPos - D.numNeg

/-- The Kauffman bracket of `D` normalised by `⟨○⟩ = 1`, with its orientation forgotten: the state
sum `⟨D⟩ = Σ_{L ⊆ I} A^{a(L) - b(L)} δ^{c(L) - 1}` over the states of `D`, where a state
`A`-smooths the crossings off `L` (`a(L) = |I| - |L|` of them, weight `A`) and `B`-smooths those
in `L` (`b(L) = |L|`, weight `A⁻¹`), `c(L)` is the number of circles of the state, and
`δ = -A² - A⁻²` is the loop value (`A = T 1`). One circle gives `1`, two disjoint circles give
`δ`, and `δ ⟨D⟩` is `kauffmanBracket D` (normalised by `⟨∅⟩ = 1`) when every state has a circle.
The empty diagram gets `1` (truncated `c - 1`); statements are for non-empty diagrams.
See more: cdm-vassiliev-book, §2.4, p. 48, prose.
Catalogue: qt-con-kauffman-bracket-normalised-on-the-circle. -/
def unitKauffmanBracket : ℤ[T;T⁻¹] :=
  ∑ L ∈ D.crossingFinset.powerset,
    T ((D.crossingFinset.card : ℤ) - 2 * L.card) * (-T 2 - T (-2)) ^ (D.numCircles L - 1)

/-- Kauffman's writhe-normalised bracket `f[D] = (-A³)^{-w(D)} ⟨D⟩` of the oriented diagram `D`,
with `⟨D⟩` the bracket normalised by `⟨○⟩ = 1` (`unitKauffmanBracket`) and `w(D)` the writhe;
written `(-1)^{n₊ + n₋} A^{-3 w(D)} ⟨D⟩`, the sign `(-1)^{-w}` having the parity of `n₊ + n₋`
(CDM's `(-a)^{-3w}` is `(-a³)^{-w}`). At `A = t^{-1/4}` it is the Jones polynomial; the source
works this out on the positive trefoil. The empty diagram gets `1`; statements are for non-empty
diagrams.
See more: Chmutov–Duzhin–Mostovoy (CDM), §2.4, p. 48.
Catalogue: qt-def-kauffman-f-polynomial-of-a-diagram. -/
def fPolynomial : ℤ[T;T⁻¹] :=
  (-1) ^ (D.numPos + D.numNeg) * T (-3 * D.writhe) * D.unitKauffmanBracket

end Khovanov.PlaneDiagram

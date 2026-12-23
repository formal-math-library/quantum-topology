import Canon.RingTheory.Localization.FractionRing.Elementary
import Canon.RingTheory.Polynomial.QuotientAlgebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.LaurentSeries

noncomputable section

open scoped Polynomial

/-- **The ring `R((X⁻¹))` of reversed Laurent series over `R`.** Formal series
`g = Σ_{i=-∞}^{m} a_i X^i` with `m ∈ ℤ`: infinitely many negative-power terms are allowed, only
finitely many positive-power ones. Realised as Mathlib's Hahn series over the order dual `ℤᵒᵈ`,
whose supports are exactly the subsets of `ℤ` bounded above; the coefficient of `X^i` sits at
`toDual i`. Addition and multiplication are Mathlib's, i.e. the Laurent-series formulas.
See more: shoup-computational-intro, §16.8.3, unnumbered, prose (p. 448).
Catalogue: nt-def-reversed-laurent-series-laurent-series-in-powers-of-1-x. -/
abbrev ReversedLaurentSeries (R : Type*) [Zero R] : Type _ :=
  HahnSeries ℤᵒᵈ R

namespace ReversedLaurentSeries

variable {R : Type*}

/-- **The coefficient `a_i` of `X^i` in a reversed Laurent series**, for `i ∈ ℤ`: the Hahn
coefficient at `toDual i`.
See more: shoup-computational-intro, §16.8.3, unnumbered, prose (p. 448).
Catalogue: nt-def-reversed-laurent-series-laurent-series-in-powers-of-1-x. -/
def coeff [Zero R] (g : ReversedLaurentSeries R) (i : ℤ) : R :=
  HahnSeries.coeff g (OrderDual.toDual i)

/-- **The indeterminate `X` in `R((X⁻¹))`**: the series whose only nonzero coefficient is
`a_1 = 1`. Its inverse (over a field) is `X⁻¹ = single (toDual (-1)) 1`.
See more: shoup-computational-intro, §16.8.3, unnumbered, prose (p. 448).
Catalogue: nt-def-reversed-laurent-series-laurent-series-in-powers-of-1-x. -/
def X [Zero R] [One R] : ReversedLaurentSeries R :=
  HahnSeries.single (OrderDual.toDual (1 : ℤ)) 1

/-- **`R[X]` as a subring of `R((X⁻¹))`**: the `R`-algebra map sending a polynomial `f` to the
reversed Laurent series `f(X)`, whose coefficient of `X^i` is that of `f` (`0` for `i < 0`).
See more: shoup-computational-intro, §16.8.3, unnumbered, prose (p. 448).
Catalogue: nt-def-reversed-laurent-series-laurent-series-in-powers-of-1-x. -/
def ofPolynomial [CommSemiring R] : R[X] →ₐ[R] ReversedLaurentSeries R :=
  Polynomial.aeval ReversedLaurentSeries.X

/-- **The degree of a reversed Laurent series.** For `g = Σ_{i ≤ m} a_i X^i` with `a_m ≠ 0`,
`deg g = m`; `deg 0 = ⊥` (Shoup's `-∞`). It is the `orderTop` of `g` over `ℤᵒᵈ` (the least
index of the support in the reversed order, the greatest in `ℤ`) read in `WithBot ℤ`. The leading
coefficient `lc g = a_m`, `lc 0 = 0`, is Mathlib's `HahnSeries.leadingCoeff g`.
See more: shoup-computational-intro, §16.8.3, unnumbered, prose (p. 449).
Catalogue: nt-def-degree-and-leading-coefficient-of-a-reversed-laurent-series. -/
def degree [Zero R] (g : ReversedLaurentSeries R) : WithBot ℤ :=
  WithTop.ofDual (HahnSeries.orderTop g)

/-- **The floor `⌊g⌋ ∈ R[X]` of a reversed Laurent series**: `Σ_{i=0}^{m} a_i X^i` for
`g = Σ_{i ≤ m} a_i X^i`, i.e. `g` with all negative-power terms discarded. The sum runs up to
`m = deg g` (read as `0` for `g = 0`); it is `0` when `deg g < 0`.
See more: shoup-computational-intro, §16.8.3, unnumbered, prose (p. 449).
Catalogue: nt-def-floor-function-for-reversed-laurent-series. -/
def floor [Semiring R] (g : ReversedLaurentSeries R) : R[X] :=
  ∑ i ∈ Finset.range ((WithBot.unbotD 0 g.degree).toNat + 1),
    Polynomial.monomial i (g.coeff (i : ℤ))

/-- The `ℤ`-indexed coefficient is the Hahn coefficient at `toDual i`.
See more: shoup-computational-intro, §16.8.3, unnumbered, prose (p. 448).
Catalogue: nt-def-reversed-laurent-series-laurent-series-in-powers-of-1-x. -/
@[simp]
theorem coeff_def [Zero R] (g : ReversedLaurentSeries R) (i : ℤ) :
    g.coeff i = HahnSeries.coeff g (OrderDual.toDual i) :=
  rfl

end ReversedLaurentSeries

end

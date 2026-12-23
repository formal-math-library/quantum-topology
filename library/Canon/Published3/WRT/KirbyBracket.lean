/-
The Kauffman bracket of a link diagram all of whose components carry the Kirby colour.
-/
import Canon.Export.Invariant.EvenKirbyColouring
import Canon.LinkPoly.ColoredJonesRatio
import Canon.LinkPoly.MultiBracket

/-!
# Kirby-coloured brackets of a link diagram

The surgery formulas of Lickorish, of Blanchet, Habegger, Masbaum and Vogel, and of Reshetikhin
and Turaev colour every component of a framed link by one element of the skein module of the solid
torus and evaluate the link so coloured.  The framed link is given here by a diagram with its
blackboard framing, and the result is a Laurent polynomial; a ring with a distinguished unit, for
instance the complex numbers with a root of unity, receives its value by sending the variable to
that unit.

## Main definitions

* `Published3.WRT.colouredUnknot i`: the bracket `⟨e_i⟩` of the unknot coloured by the `i`-th
  Chebyshev polynomial.
* `Published3.WRT.kirbyBracket r D`: the bracket `⟨ω_r, …, ω_r⟩_D`.
* `Published3.WRT.evenKirbyBracket r D`: the bracket `⟨ω'_r, …, ω'_r⟩_D`.
* `Published3.WRT.kirbyJones r D`: the framed coloured Jones polynomial `J_D(Ω_r, …, Ω_r)`.
-/

open Polynomial
open scoped LaurentPolynomial

noncomputable section

namespace Published3.WRT

/-- The bracket `⟨e_i⟩` of the unknot with framing `0` coloured by the `i`-th Chebyshev polynomial
`e_i`, a Laurent polynomial in the variable `A` of the Kauffman bracket.  Here `e_0 = 1`,
`e_1 = z` and `z e_j = e_{j+1} + e_{j-1}`, the variable `z` standing for the core of the solid
torus, and the unknot is drawn as a round circle.

See more: detcherry-kalfagianni-yang-tv-volume p.6
See more: gilmer-masbaum-skein-surface-times-circle p.6 -/
def colouredUnknot (i : ℕ) : ℤ[T;T⁻¹] :=
  LinkPoly.multiBracket LinkPoly.roundCircle fun _ => Chebyshev.S ℤ[T;T⁻¹] i

/-- The Kauffman bracket `⟨ω_r, …, ω_r⟩_D` of a link diagram `D`, taken with its blackboard
framing, in which every component carries the Kirby colour `ω_r = ∑_{i=0}^{r-2} ⟨e_i⟩ e_i`: a
Laurent polynomial in the variable `A`.  Its value at a root of unity is the main factor of the
Reshetikhin–Turaev invariant `⟨M⟩_r` of the 3-manifold `M` obtained by surgery on the framed link.

See more: detcherry-kalfagianni-yang-tv-volume p.7
Convention: the framed link is given by a diagram with its blackboard framing; `A` is kept as a variable, the source's value being that at a root of unity; formed for every `r`, the colour being `0` for `r ≤ 1`. -/
def kirbyBracket (r : ℕ) (D : Diagram.PD) : ℤ[T;T⁻¹] :=
  LinkPoly.multiBracket D fun _ => _root_.WRT.kirbyColoring r

/-- The Kauffman bracket `⟨ω'_r, …, ω'_r⟩_D` of a link diagram `D`, taken with its blackboard
framing, in which every component carries the even Kirby colour
`ω'_r = ∑_{i=0}^{m-1} ⟨e_{2i}⟩ e_{2i}` of the odd level `r = 2 m + 1`: a Laurent polynomial in the
variable `A`.  Its value at a root of unity is the main factor of the `SO(3)` invariant `⟨M⟩'_r`
of the 3-manifold `M` obtained by surgery on the framed link.

See more: detcherry-kalfagianni-yang-tv-volume p.7
Convention: the framed link is given by a diagram with its blackboard framing; `A` is kept as a variable, the source's value being that at a root of unity; formed for every `r`, with `m` the integer part of `(r - 1) / 2`. -/
def evenKirbyBracket (r : ℕ) (D : Diagram.PD) : ℤ[T;T⁻¹] :=
  LinkPoly.multiBracket D fun _ => Export.evenKirbyColouring r

/-- The framed coloured Jones polynomial `J_D(Ω_r, …, Ω_r)` of a link diagram `D`, taken with its
blackboard framing, in which every component carries the colour `Ω_r = ∑_{i=0}^{r-2} [i+1] V_i`:
a Laurent polynomial in `q^{1/4}`.  It is expanded linearly in each colour, so that it is the sum
over all colourings `i` of the components by `0, …, r - 2` of the numbers
`∏_c [i_c + 1] · J_D(V_{i_1}, …, V_{i_m})`.  Here `V_i` is the irreducible representation of
quantum `sl₂` of dimension `i + 1` and `[n] = ∑_{j=0}^{n-1} q^{(n-1-2j)/2}`, and
`J_D(V_{i_1}, …, V_{i_m})` is the bracket of `D` at `A = -q^{1/4}` with the component `c` coloured
by `(-1)^{i_c} e_{i_c}`.

See more: habiro-unified-wrt p.37
Convention: the framed link is given by a diagram with its blackboard framing; the variable is `q^{1/4}`, and the Kauffman bracket is taken at `A = -q^{1/4}`, for which a positive curl multiplies the value at `V_n` by `q^{n(n+2)/4}`; formed for every `r`, the source asking `r ≥ 2`. -/
def kirbyJones (r : ℕ) (D : Diagram.PD) : ℤ[T;T⁻¹] :=
  ∑ i ∈ Fintype.piFinset fun _ : D.Component => Finset.range (r - 1),
    (∏ c, ∑ j ∈ Finset.range (i c + 1), LaurentPolynomial.T (2 * (i c : ℤ) - 4 * j)) *
      LinkPoly.multiBracketAt (-_root_.WRT.laurentVariable) D fun c =>
        (-1) ^ i c * Chebyshev.S ℤ[T;T⁻¹] (i c)

end Published3.WRT

end

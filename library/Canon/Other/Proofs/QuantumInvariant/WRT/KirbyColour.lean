import Canon.Other.Proofs.KnotPolynomial.ColoredJones
import Mathlib.Analysis.Complex.Basic

/-!
# The Kauffman bracket coloured by the Kirby colour

The Kirby colour with `N` colours is `ω = ∑ ⟨e_i⟩ e_i`, summed over `i < N`, with `e_i` the
Chebyshev elements of the skein algebra of the solid torus. Colouring every component of a diagram
by `ω`, or by its even part `ω'`, gives by multilinearity a Laurent polynomial in `A`, which is
then evaluated at a complex number.
-/

noncomputable section

namespace Canon

open LaurentPolynomial

/-- Evaluation of a Laurent polynomial in `A` at a non-zero complex number. -/
def bracketEval (a : ℂˣ) : ℤ[T;T⁻¹] →+* ℂ := LaurentPolynomial.eval₂ (Int.castRingHom ℂ) a

/-- The bracket `⟨e_i⟩` of the unknot with framing zero coloured by the `i`-th Chebyshev element,
that is the Chebyshev polynomial at the value of a circle.

-/
def unknotColourValue (i : ℕ) : ℤ[T;T⁻¹] :=
  (Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i : ℤ)).eval circleValue

namespace LinkDiagram

/-- The Kauffman multi-bracket `⟨ω, …, ω⟩` of a diagram with every component coloured by the
Kirby colour `ω = ∑_{i<N} ⟨e_i⟩ e_i`, expanded multilinearly over the colourings.

-/
def kirbyBracket (D : LinkDiagram) (N : ℕ) : ℤ[T;T⁻¹] :=
  ∑ c : D.Component → Fin N,
    (∏ i, unknotColourValue (c i)) * D.coloredBracket fun i => ((c i : ℕ) : ℤ)

/-- The Kauffman multi-bracket `⟨ω'_r, …, ω'_r⟩` of a diagram with every component coloured by the
Kirby colour `ω'_r = ∑_{i<m} ⟨e_{2i}⟩ e_{2i}` of even colours, where `r = 2m + 1`.

-/
def evenKirbyBracket (D : LinkDiagram) (r : ℕ) : ℤ[T;T⁻¹] :=
  ∑ c : D.Component → Fin ((r - 1) / 2),
    (∏ i, unknotColourValue (2 * c i)) * D.coloredBracket fun i => 2 * ((c i : ℕ) : ℤ)

/-- The value `J_D(Ω_r, …, Ω_r)` of a diagram with every component coloured by
`Ω_r = ∑_{i ≤ r-2} [i+1] V_i`, expanded multilinearly over the colourings; `V_i` is the
`(i+1)`-dimensional representation of `sl₂`.

-/
def kirbyJones (D : LinkDiagram) (r : ℕ) : ℤ[T;T⁻¹] :=
  ∑ c : D.Component → Fin (r - 1),
    (∏ i, bracketQInt ((c i : ℕ) + 1)) * D.framedColoredJones fun i => (c i : ℕ) + 1

end LinkDiagram

end Canon

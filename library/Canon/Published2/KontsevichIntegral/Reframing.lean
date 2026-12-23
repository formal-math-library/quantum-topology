import Canon.ChordDiagram.ExpTheta
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Lemmas.ChordDiagram.Completion

/-!
# The Kontsevich integral at other framings

The Kontsevich integral of a framed oriented link is a series of chord diagrams on its components.
Raising the framing of a component by one multiplies the series by `exp (Θ / 2)` along the circle of
that component, where `Θ` is the chord diagram with one chord.  So the integral of the link with all
framings zero is found from any diagram of the link.

## Main definitions

* `Published2.KontsevichIntegral.reframe n x`: the series `x` at framings changed by `n`.
* `Published2.KontsevichIntegral.zeroFramedIntegral D Φ`: the integral at framing zero of the link
  with the diagram `D`, by the associator `Φ`.
-/

noncomputable section

namespace Published2.KontsevichIntegral

open ChordDiagram (Space expTheta)
open Kontsevich (ParenthesizedDiagram)
open StrandChord (CompletedChordAlgebra)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}

/-- The **change of framings** of a series `x` of chord diagrams on `k` circles by integers `n c`:
for every circle `c`, one after another, the connected sum with the series `exp (n c Θ / 2)` along
`c`, where `Θ` is the chord diagram with one chord.  The order of the circles does not matter.

If `x` is the Kontsevich integral of a framed oriented link with `k` components, the result is the
integral of the same link with the framing of every component `c` raised by `n c`.

See more: le-murakami-universal-vk p.11
See more: bar-natan-lawrence-rational-surgery-formula p.43
Convention: `x` is any series of chord diagrams modulo the four-term relations, over any commutative `ℚ`-algebra; the framings of the second source are integers here. -/
def reframe (n : Fin k → ℤ) (x : Space.Completed R k) : Space.Completed R k :=
  (List.finRange k).foldr (fun c => Space.Completed.connectedSum c
    (Space.Completed.equivGradedCompletion.symm (expTheta R (algebraMap ℚ R (n c / 2))))) x

/-- The **combinatorial Kontsevich integral at framing zero** of an oriented link with a decomposed
parenthesised diagram `D`: the framings of the components of `D`, their self-writhes `w c`, are
changed to zero, so that `exp (-w c Θ / 2)` is joined to every circle `c` of the normalised integral
`Ẑ_Φ(D)`.  For an associator `Φ` this is the integral `Z(L⁰)` of the link `L` with all framings
replaced by zero, and does not depend on the diagram.

See more: bar-natan-lawrence-rational-surgery-formula p.43
Convention: `Φ` is any series on three strands, as for the normalised integral. -/
def zeroFramedIntegral (D : ParenthesizedDiagram k) (Φ : CompletedChordAlgebra R (Fin 3)) :
    Space.Completed R k :=
  reframe (fun c => -D.selfWrithe c) (D.normalizedCombinatorialIntegral Φ)

end Published2.KontsevichIntegral

end

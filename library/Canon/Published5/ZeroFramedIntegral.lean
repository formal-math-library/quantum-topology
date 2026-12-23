/-
The combinatorial Kontsevich integral of a diagram, corrected to framing zero.
-/
import Canon.ChordDiagram.ExpTheta
import Canon.Kontsevich.Combinatorial.Integral

/-!
# The combinatorial Kontsevich integral with framing zero

A planar diagram of a link gives every component its blackboard framing, the self-writhe of the
component, and the combinatorial Kontsevich integral computed from the diagram is that of the link
with this framing.  A change of the framing of a component by `n` multiplies the integral by
`exp(n Θ / 2)` on the circle of this component, `Θ` being the chord diagram with one chord.
Multiplied on every component by `exp(-w Θ / 2)`, with `w` the self-writhe of the component, it
becomes the integral of the link with all framings `0`.

## Main definitions

* `Published5.zeroFramedIntegral D Φ`: the integral of the diagram `D` with all framings `0`.
-/

noncomputable section

namespace Published5

open ChordDiagram Kontsevich

variable {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}

/-- The **zero-framed combinatorial integral** of a decomposed parenthesised diagram `D`: the
normalised combinatorial integral `Ẑ_Φ(D)` of the link with all framings replaced by `0`.  The
integral of `D` is that of the link with the blackboard framing; on the circle of each component it
is multiplied, by connected sum, with the series `exp(-w Θ / 2)`, where `w` is the self-writhe of
the component and `Θ` the diagram with one chord.

See more: le-murakami-universal-vk p.11
See more: bar-natan-lawrence-rational-surgery-formula p.43
Convention: `Φ` is any element on three strands, over any commutative `ℚ`-algebra, as for the normalised integral; the value is an invariant of the link when `Φ` is an associator. -/
def zeroFramedIntegral (D : ParenthesizedDiagram k)
    (Φ : StrandChord.CompletedChordAlgebra R (Fin 3)) : Space.Completed R k :=
  (List.finRange k).foldr
    (fun c x => Space.Completed.connectedSum c
      (Space.Completed.equivGradedCompletion.symm
        (expTheta R (algebraMap ℚ R (-(D.selfWrithe c : ℚ) / 2)))) x)
    (D.normalizedCombinatorialIntegral Φ)

end Published5

end

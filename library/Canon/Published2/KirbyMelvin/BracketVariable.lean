/-
The variable of the Kauffman bracket in the invariants of Kirby and Melvin.
-/
import Canon.WRT.WittenRoot

/-!
# The bracket variable of Kirby and Melvin

The quantum `SU(2)` invariant `τ_r` in the normalisation of Kirby and Melvin can be computed from
Kauffman brackets of the links of a surgery diagram.  The variable of the bracket is then the number
`A = -exp(πi/(2r))`.  For `τ₄`, which splits into spin invariants, this is `-exp(πi/8)`.

## Main definitions

* `Published2.KirbyMelvin.bracketVariable r`: the variable of the bracket at the level `r`.
-/

noncomputable section

namespace Published2.KirbyMelvin

/-- The **bracket variable of Kirby and Melvin** at the level `r`: the value `A = -exp(πi/(2r))` of
the variable of the Kauffman bracket at which brackets of surgery diagrams give the quantum `SU(2)`
invariant `τ_r` at `q = exp(2πi/r)`.

See more: R. Kirby and P. Melvin, The 3-manifold invariants of Witten and Reshetikhin–Turaev for sl(2,C), §1
Convention: `-A` is the root `q^(1/4) = exp(πi/(2r))`, so that a positive kink, which multiplies the bracket by `-A³`, gives the twist `q^(3/4)` of the two-dimensional module; meant for `r ≥ 3`. -/
def bracketVariable (r : ℕ) : ℂˣ :=
  WRT.wittenRoot r

end Published2.KirbyMelvin

end

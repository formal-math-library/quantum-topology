import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Knot.LinkingNumber.DiagramMatrix
import Canon.Other.Proofs.Lemmas.Knot.DiagramExamples
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyColour
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Witten–Reshetikhin–Turaev invariants of framed links

The surgery invariants of a diagram with its blackboard framing: `θ_p` in the Kauffman bracket
form, Habiro's `τ_ζ` for `sl₂`, and the `SO(3)` Reshetikhin–Turaev invariant `⟨M⟩'_r` of
Blanchet, Habegger, Masbaum and Vogel, at a primitive `2r`-th root of unity `A` for odd `r`.
A framed link takes the value of any diagram that represents it; that this does not depend on
the diagram is a theorem, so the values of framed links are relations.
-/

noncomputable section

namespace Canon

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The invariant `θ_p` of a diagram at `A = a`: its bracket coloured by the Kirby colour with
`⌊(p-1)/2⌋` colours, divided by the same bracket of the `+1`-framed unknot for each positive
eigenvalue of the linking matrix and of the `-1`-framed one for each negative eigenvalue.

-/
def thetaValue (p : ℕ) (a : ℂˣ) : ℂ :=
  bracketEval a (D.kirbyBracket ((p - 1) / 2)) /
    (bracketEval a (curl.kirbyBracket ((p - 1) / 2)) ^ D.positiveIndex *
      bracketEval a (curl.mirror.kirbyBracket ((p - 1) / 2)) ^ D.negativeIndex)

/-- The `sl₂` invariant `τ_ζ` of a diagram at a root of unity `ζ` of order `r`, for a chosen
quarter root `z = ζ^(1/4)`: each component is coloured by `∑_{i ≤ r-2} [i+1] V_i` and the value
is divided by those of the `±1`-framed unknots to the powers of the two inertia indices.

-/
def wrtValue (r : ℕ) (z : ℂˣ) : ℂ :=
  if r = 1 then 1
  else bracketEval z (D.kirbyJones r) /
    (bracketEval z (curl.kirbyJones r) ^ D.positiveIndex *
      bracketEval z (curl.mirror.kirbyJones r) ^ D.negativeIndex)

/-- The constant `η'_r = (A² - A⁻²) / √(-r)` at `A = a`, with `√(-r) = i √r`; at `a = exp (πi/r)`
it is `2 sin (2π/r) / √r`. -/
def so3Eta (r : ℕ) (a : ℂˣ) : ℂ :=
  ((a : ℂ) ^ 2 - ((a : ℂ) ^ 2)⁻¹) / (Complex.I * Real.sqrt r)

/-- The `SO(3)` Reshetikhin–Turaev invariant `⟨·⟩'_r` of a diagram `D` of `n` components at
`A = a`: `η'_r ^ (1+n) κ'_r ^ (-σ) ⟨ω'_r, …, ω'_r⟩_D`, where `ω'_r` is the Kirby colour of even
colours, `κ'_r = η'_r ⟨ω'_r⟩_(U₊)` for the `+1`-framed unknot `U₊` and `σ` is the signature of the
linking matrix.

-/
def so3RTValue (r : ℕ) (a : ℂˣ) : ℂ :=
  so3Eta r a ^ (1 + D.numComponents) *
    (so3Eta r a * bracketEval a (curl.evenKirbyBracket r)) ^
      (-((D.positiveIndex : ℤ) - D.negativeIndex)) *
    bracketEval a (D.evenKirbyBracket r)

end LinkDiagram

namespace SpatialFramedLink

variable (L : SpatialFramedLink)

/-- `x` is the value `θ_p` of a framed link at `A = a`, computed from some diagram of it.

-/
def IsThetaValue (p : ℕ) (a : ℂˣ) (x : ℂ) : Prop :=
  ∃ D : LinkDiagram, D.RepresentsFramed L ∧ x = D.thetaValue p a

/-- `x` is the value `τ_ζ` of a framed link, for the quarter root `z` of `ζ`, computed from some
diagram of it.

-/
def IsWRTValue (r : ℕ) (z : ℂˣ) (x : ℂ) : Prop :=
  ∃ D : LinkDiagram, D.RepresentsFramed L ∧ x = D.wrtValue r z

/-- `x` is the `SO(3)` Reshetikhin–Turaev value `⟨·⟩'_r` at `A = a` of a framed link, computed
from some diagram of it.

-/
def IsSO3RTValue (r : ℕ) (a : ℂˣ) (x : ℂ) : Prop :=
  ∃ D : LinkDiagram, D.RepresentsFramed L ∧ x = D.so3RTValue r a

end SpatialFramedLink

end Canon

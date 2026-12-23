/-
The rational Euler number of a Seifert fibration.
-/
import Canon.Manifold3.SeifertInvariants
import Mathlib.Algebra.Field.Rat

/-!
# The Euler number of a Seifert fibration

The Euler number of a Seifert fibration of a closed 3-manifold is a rational number, the obstruction
to a section.  It can be read off the Seifert invariants.

## Main definition

* `Published3.Seifert.symbolEulerNumber I`: the Euler number of a fibration with the invariants `I`.
-/

namespace Published3.Seifert

/-- The **rational Euler number** `e = -(b + β₁ / α₁ + ⋯ + β_r / α_r)` of a Seifert fibration with
the invariants `(b, Σ; (α₁, β₁), …, (α_r, β_r))`.

See more: wilkes-profinite-rigidity-seifert p.24 -/
def symbolEulerNumber (I : Manifold3.SeifertSymbol) : ℚ :=
  -(I.b + (I.pairs.map fun p => (p.2 : ℚ) / p.1).sum)

end Published3.Seifert

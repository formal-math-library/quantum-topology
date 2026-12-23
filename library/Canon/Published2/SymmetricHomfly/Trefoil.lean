import Canon.Algebra.BigOperators.QPochhammerSymbol
import Canon.Homfly.SymmetricColoured

/-!
# The symmetrically coloured HOMFLY-PT invariants of the trefoil

The invariants of the trefoil coloured by the symmetric powers have a closed formula, a finite sum
of products of `q`-Pochhammer symbols, due to Fuji, Gukov and Sułkowski.

## Main definition

* `Published2.SymmetricHomfly.trefoilValue r`: the unreduced invariant of the right-handed trefoil
  coloured by the `r`-th symmetric power.
-/

noncomputable section

namespace Published2.SymmetricHomfly

open Homfly

/-- The **HOMFLY-PT invariant of the right-handed trefoil coloured by the `r`-th symmetric power**,
unreduced, in closed form.  It is the invariant of the unknot with this colour times the reduced
invariant `(α x⁻¹) ^ r ∑_k [r; k] x ^ (k (r + 1)) (α x⁻¹; x)_k`, a sum over `0 ≤ k ≤ r` with
`α = a⁻²`, `x = q⁻²` and the Gaussian binomials `[r; k] = (x; x)_r / ((x; x)_k (x; x)_(r - k))`.

See more: krss-knots-quivers-correspondence p.9
See more: krss-knots-quivers-correspondence p.20
Convention: the source has the formula with `α = a²` and `x = q²`; with positive powers of `a` its trefoil is the left-handed one in the conventions of `Homfly.IsSymmetricColouredHomfly`, and the mirror image has the invariant at `a⁻¹`, `q⁻¹`. -/
def trefoilValue (r : ℕ) : AQField :=
  let α : AQField := ((AQField.a : AQField) ^ 2)⁻¹
  let x : AQField := ((AQField.q : AQField) ^ 2)⁻¹
  symmetricUnknotValue r * ((α / x) ^ r * ∑ k ∈ Finset.range (r + 1),
    Ring.qPochhammer x x r / (Ring.qPochhammer x x k * Ring.qPochhammer x x (r - k)) *
      x ^ (k * (r + 1)) * Ring.qPochhammer (α / x) x k)

end Published2.SymmetricHomfly

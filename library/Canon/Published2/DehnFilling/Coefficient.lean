/-
The primitive Dehn surgery coefficients.
-/
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Primitive Dehn surgery coefficients

Let `M` be the interior of a compact 3-manifold whose boundary consists of tori, each with two
generators `a`, `b` of its fundamental group.  In a Dehn surgery each torus gets a coefficient: a
primitive element `(α, β)` of `ℤ ⊕ ℤ`, if a solid torus is glued in whose meridian goes to
`α a + β b`, or the symbol `∞`, if nothing is glued in.

## Main definition

* `Published2.DehnFilling.primitiveCoefficients`: the set of these coefficients.
-/

namespace Published2.DehnFilling

open scoped OnePoint

/-- The set of **primitive Dehn surgery coefficients** of a boundary torus with two generators `a`
and `b` of its fundamental group: the symbol `∞` and the primitive elements `(α, β)` of `ℤ ⊕ ℤ`,
that is the pairs of coprime integers.  The coefficient `(α, β)` means that a solid torus is glued
in so that its meridian goes to `α a + β b`; the coefficient `∞` means that nothing is glued in near
the torus.

See more: thurston-gt3m-notes p.68
Convention: `(α, β)` and `(-α, -β)` are different coefficients, although they name the same slope. -/
def primitiveCoefficients : Set (OnePoint (ℤ × ℤ)) :=
  {d | d = ∞ ∨ ∃ α β : ℤ, IsCoprime α β ∧ d = ((α, β) : ℤ × ℤ)}

end Published2.DehnFilling

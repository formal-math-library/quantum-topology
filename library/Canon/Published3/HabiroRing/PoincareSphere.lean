/-
Habiro's series of the Poincaré homology sphere.
-/
import Canon.Lemmas.WRT.PoincareElement

/-!
# The series of the Poincaré homology sphere in the Habiro ring

The Habiro ring is the inverse limit of the rings `ℤ[q]/((q)_n)`, where
`(q)_n = (1 - q)(1 - q²) ⋯ (1 - qⁿ)`.  Habiro's unified Witten–Reshetikhin–Turaev invariant of an
integral homology sphere is an element of it.  Formula (16.1) of his paper gives a series whose sum
is this invariant for the Poincaré homology sphere `Σ(2, 3, 5)`.

## Main definition

* `Published3.poincareSphereSeries`: the sum of this series.
-/

namespace Published3

/-- The **series of the Poincaré homology sphere**, the right side of Habiro's formula (16.1): the
sum `∑ₙ qⁿ (1 - qⁿ⁺¹)(1 - qⁿ⁺²) ⋯ (1 - q²ⁿ⁺¹) / (1 - q)` in the Habiro ring, where `n` runs through
the natural numbers from zero.  It converges because the term of index `n` is a multiple of `(q)_n`.
That the unified invariant of `Σ(2, 3, 5)` is this sum is a theorem and no part of the definition.

See more: habiro-unified-wrt p.61
Convention: the series is taken as the definition; the source has it as the value of the invariant. -/
noncomputable def poincareSphereSeries : HabiroRingB :=
  HabiroRingB.poincareSphereSeries

end Published3

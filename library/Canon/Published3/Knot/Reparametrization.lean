/-
Changes of parametrization of links, after Chmutov, Duzhin and Mostovoy, Introduction to Vassiliev
knot invariants, §1.1.
-/
import Canon.Lemmas.Knot.Reparam

/-!
# Changes of parametrization

Two parametrized knots that differ by an orientation-preserving diffeomorphism of the
parametrizing circle are the same oriented knot.

## Main definition

* `Published3.reparametrizedLink L φ`: the parametrized link `L` with its `i`-th component
  precomposed with the orientation-preserving diffeomorphism `φ i` of the circle.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The link `L` after a change of parametrization: its `i`-th component is the curve
`t ↦ L i (φ i t)`, the `i`-th component of `L` precomposed with an orientation-preserving
diffeomorphism of the parametrizing circle `ℝ / 2πℤ`.  This diffeomorphism is given by a lift to the
line, a smooth map `φ i : ℝ → ℝ` with positive derivative and `φ i (t + 2π) = φ i t + 2π`.  The case
`n = 1` is the reparametrized knot.

See more: cdm-vassiliev-book p.18
Convention: a diffeomorphism of the circle `ℝ / 2πℤ` is given by one of its lifts to the line; in a link every component has a diffeomorphism of its own. -/
def reparametrizedLink (L : Knot.Link I M n) (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) : Knot.Link I M n :=
  L.reparam φ hφ hpos hper

end Published3

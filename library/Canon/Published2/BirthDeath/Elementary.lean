import Canon.Manifold.Morse
import Canon.Published2.BirthDeath.Unfolding
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Elementary paths of death

In an elementary path of functions one pair of critical points is cancelled, inside a ball and by
the standard family; outside the ball nothing moves.  Run backwards, the path is an elementary
birth.

## Main definitions

* `Published2.BirthDeath.IsElementaryDeath I n k a b F`: the path `F s`, `a ≤ s ≤ b`, cancels two
  critical points of the indices `k` and `k + 1`.
-/

open Metric Set
open scoped Manifold ContDiff

namespace Published2.BirthDeath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The smooth family `F s`, `a ≤ s ≤ b`, of functions on the manifold `M` of dimension `n + 1` is
an **elementary path of death** of a pair of critical points of the indices `k` and `k + 1`.  Here
`a < 0 < b`, and there are a ball in `M`, outside of which `F s` does not depend on `s`, and
coordinates `φ` about a point `p` of the ball in which `F s` is the sum of the constant `F 0 p` and
of the standard family with the parameter `s`; the domain of `φ` contains all critical points of
`F s` in the ball.

See more: juhasz-tqft-via-surgery p.23
See more: juhasz-tqft-via-surgery p.17
Convention: the ball is the closed unit ball of some coordinates of `M`. -/
def IsElementaryDeath [IsManifold I ∞ M] (n k : ℕ) (a b : ℝ) (F : ℝ → M → ℝ) : Prop :=
  k ≤ n ∧ a < 0 ∧ 0 < b ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => F q.1 q.2) (Icc a b ×ˢ univ) ∧
    ∃ φ ψ : PartialDiffeomorph I (𝓡 (n + 1)) M (EuclideanSpace ℝ (Fin (n + 1))) ∞,
      0 ∈ φ.target ∧ closedBall 0 1 ⊆ ψ.target ∧ φ.source ⊆ ψ.symm '' closedBall 0 1 ∧
      ∀ s ∈ Icc a b, (∀ x ∉ ψ.symm '' closedBall 0 1, F s x = F 0 x) ∧
        (∀ x ∈ φ.source, F s x = F 0 (φ.symm 0) + unfolding n k s (φ x)) ∧
        ∀ x ∈ ψ.symm '' closedBall 0 1, Manifold.IsCriticalPoint I (F s) x → x ∈ φ.source

end Published2.BirthDeath

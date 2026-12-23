/-
Riemannian metrics that are close together with their derivatives.
-/
import Canon.Lemmas.Riemannian.Coordinate.Comp

/-!
# Closeness of Riemannian metrics

* `Published5.RicciSurgery.IsCloseOn ε g h U`: on `U` the metric `h` is within `ε` of the metric `g`
  in the `C^[1/ε]`-topology.
-/

namespace Published5.RicciSurgery

open Riemannian.Coord

/-- On the subset `U` of `ℝⁿ` the metric `h` is within `ε` of the metric `g` in the `C^N`-topology,
where `ε` is positive and `N` is the integral part of `1 / ε`: the supremum over `U` of
`|h - g|² + |∇h|² + … + |∇^N h|²` is less than `ε²`, with the norms and the covariant derivatives of
the metric `g`. As `∇g = 0`, this is the sum of the `|∇^k (h - g)|²` for `k ≤ N`.

See more: Morgan, Tian (2007), Ricci Flow and the Poincaré Conjecture, 2.2
Convention: both metrics are given in coordinates; where the matrix of g is not invertible, its inverse is taken to be zero. -/
def IsCloseOn {n : ℕ} (ε : ℝ) (g h : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (U : Set (Space n)) :
    Prop :=
  0 < ε ∧ ∃ c < ε ^ 2, ∀ y ∈ U, ∑ k ∈ Finset.range (⌊ε⁻¹⌋₊ + 1),
    compSq g (covIter g k fun a z => gram h z (a 0) (a 1) - gram g z (a 0) (a 1) : Comp n (2 + k)) y ≤
      c

end Published5.RicciSurgery

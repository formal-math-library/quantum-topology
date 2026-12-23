import Canon.Tangle.Higher.TangSimplex

/-!
# The elementary minimum and the elementary maximum

A curve in `ℝ^r × ℝ^e × ℝ` has a height, its last coordinate.  Two of the elementary tangles are a
single arc that the height does not order: the minimum, or cup, which goes down and up again, and
the maximum, or cap, which goes up and down again.  They are described here for families of framed
one-dimensional tangles over a simplex.

## Main definition

* `Published2.HigherTangle.IsExtremum ε σ`: the tangles of the family `σ` are elementary minima
  (`ε = 1`) or elementary maxima (`ε = -1`).
-/

open scoped ContDiff

namespace Published2.HigherTangle

open _root_.HigherTangle

variable {r e l : ℕ} {k : Fin (e + 1) → ℕ}

/-- A family `σ` of framed one-dimensional tangles over a simplex consists of **elementary minima**
(cups, `ε = 1`) or of **elementary maxima** (caps, `ε = -1`) when each of its tangles is one smooth
arc `γ` with a single local minimum, or a single local maximum, of the height, which is the last
coordinate: the height decreases up to some time `t₀` and increases after it, or the other way
round.

See more: cdm-vassiliev-book p.31
See more: cdm-vassiliev-book p.31
Convention: the tangles are curves in an open box of ℝ^r × ℝ^e × ℝ for any r and e, the source's case being r + e = 2, so that the arc is the image of an open interval, or of ℝ, and leaves the box at its top or bottom; being an extremum does not depend on the framing. -/
def IsExtremum (ε : ℤˣ) (σ : TangSimplex r e 1 k l) : Prop :=
  ∀ s, ∃ γ : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin (e + 1)), ContDiff ℝ ∞ γ ∧
    Topology.IsEmbedding γ ∧ (∀ t, deriv γ t ≠ 0) ∧ Set.range γ = fibre σ.M s ∧
    ∃ t₀, StrictAntiOn (fun t => (ε : ℤ) * γ t (Sum.inr (Fin.last e))) (Set.Iic t₀) ∧
      StrictMonoOn (fun t => (ε : ℤ) * γ t (Sum.inr (Fin.last e))) (Set.Ici t₀)

end Published2.HigherTangle

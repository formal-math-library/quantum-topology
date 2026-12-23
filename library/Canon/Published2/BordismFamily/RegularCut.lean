import Canon.Bordism.Higher.VerticalSpace

/-!
# Regular cuts of a family of embedded bordisms

A bordism embedded in `ℝ^r × ℝ^d` is cut along some of the `d` directions of the second factor.
Each cut is a time, or an interval of times from which the time may be chosen.  The pieces are
bordisms again when the projection of the bordism to the directions of the cut has no critical
value among these times.

## Main definitions

* `Published2.BordismFamily.IsRegularCut M S J`: the cut `J` in the directions `S` is regular for
  the family `M` of embedded bordisms.
-/

open HigherBord

namespace Published2.BordismFamily

/-- Let `M ⊆ ℝ^r × ℝ^d × |Δ^l|_e` be a family of embedded bordisms over the extended simplex, `S`
a set of directions of `ℝ^d`, and `J i s` for each `i` in `S` and each parameter `s` a set of times,
such as a closed interval or a single time.  The cut `J` is **regular** for `M` when the projection
`M ⟶ ℝ^S` has no critical value in it: at every point `x` of `M` whose `i`-th time lies in `J i s`
for each `i` in `S`, where `s` is the parameter of `x`, the projection maps the tangent space at `x`
of the member of the family through `x` onto `ℝ^S`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.48
See more: calaque-scheimbauer-infinity-n-cobordisms p.47
Convention: the source states the condition for a single bordism; for a family it is asked of each member, with times that may depend on the parameter. -/
def IsRegularCut {r d l : ℕ} (M : Set (Total r d l)) (S : Set (Fin d))
    (J : S → ExtSimplex l → Set ℝ) : Prop :=
  ∀ x ∈ M, (∀ i : S, x.2.1 i ∈ J i x.2.2) →
    ∀ t : S → ℝ, ∃ v ∈ verticalSpace M x, ∀ i : S, v.2 i = t i

end Published2.BordismFamily

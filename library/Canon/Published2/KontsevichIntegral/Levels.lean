import Canon.Knot.Morse

/-!
# The domain of integration of the Kontsevich integral

The part of degree `m` of the Kontsevich integral of a link in `ℝ³ = ℂ × ℝ` is an integral over
`m` decreasing heights, none of which is a critical value of the height on the link.

## Main definitions

* `Published2.KontsevichIntegral.levels L`: the heights reached by the link that are no critical
  values.
* `Published2.KontsevichIntegral.domain L m`: the strictly decreasing sequences of `m` such
  heights, the domain of integration in degree `m`.
-/

open scoped Manifold

namespace Published2.KontsevichIntegral

variable {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-- The **noncritical levels** of a link in `ℝ³ = ℂ × ℝ`, the admissible levels of the Kontsevich
integral: the heights `t` that are reached by a point of the link and at which no point of the
link is a critical point of the height. For a knot these are the noncritical heights strictly
between its least and its greatest height.

See more: cdm-vassiliev-book p.231
See more: chmutov-duzhin-kontsevich-integral p.4
Convention: for any link in `ℝ³`, the sources' case being Morse knots; a height at which there is no point of the link, such as one between two components, is no level. -/
def levels : Set ℝ :=
  {t | (∃ i s, L.height i s = t) ∧ ∀ i s, L.height i s = t → deriv (L.height i) s ≠ 0}

/-- The **domain of integration** of the part of degree `m` of the Kontsevich integral: the points
`(t₁, …, t_m)` of the simplex `t_min < t_m < ⋯ < t₁ < t_max` none of whose coordinates is a
critical value of the height on the link.

See more: cdm-vassiliev-book p.231
See more: chmutov-duzhin-kontsevich-integral p.4
Convention: the heights are numbered downwards, `t₁ > ⋯ > t_m`, as in the sources (Bar-Natan numbers them upwards); for `m = 0` the domain is a single point. -/
def domain (m : ℕ) : Set (Fin m → ℝ) :=
  {t | StrictAnti t ∧ ∀ j, t j ∈ levels L}

end Published2.KontsevichIntegral

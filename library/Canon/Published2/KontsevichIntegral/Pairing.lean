import Canon.Kontsevich.Integral

/-!
# Horizontal chords and the integrand of the Kontsevich integral

A pairing of a link in `ℝ³ = ℂ × ℝ` chooses at each of `m` heights `t₁ > ⋯ > t_m` a horizontal
chord, that is an unordered pair of distinct points `(z_j, t_j)`, `(z_j', t_j)` of the link. In the
Kontsevich integral it contributes, with the class of its chord diagram, the number
`(-1)^↓ ∏ (dz_j - dz_j') / (z_j - z_j')`, as a function of the heights.

A point of a link is given by the number `i` of its component and its parameter `s`.

## Main definitions

* `Published2.KontsevichIntegral.horizontalChords L t`: the horizontal chords at the height `t`.
* `Published2.KontsevichIntegral.descentSign L p`: the sign `-1` where the link runs downwards.
* `Published2.KontsevichIntegral.logForm L q`: the coefficient of `dt` in
  `(dz - dz') / (z - z')` along a horizontal chord.
* `Published2.KontsevichIntegral.pairingWeight L P`: the integrand of a pairing.
-/

open scoped Manifold
open Kontsevich.integral (planar)

noncomputable section

namespace Published2.KontsevichIntegral

variable {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-- The **horizontal chords** of a link at the height `t`: the unordered pairs of distinct points
of the link at this height, between which a pairing chooses. Each point is given by the number of
its component and its parameter in `[0, 2π)`, and each pair is listed once, the smaller point
first: components are compared first, and parameters on one component.

See more: cdm-vassiliev-book p.231
See more: bar-natan-vassiliev-invariants p.23
Convention: an unordered pair is listed as an ordered one, with its smaller point first in the lexicographic order of component and parameter. -/
def horizontalChords (t : ℝ) : Set ((Fin n × ℝ) × (Fin n × ℝ)) :=
  {q | (q.1.2 ∈ Set.Ico 0 (2 * Real.pi) ∧ L.height q.1.1 q.1.2 = t) ∧
    (q.2.2 ∈ Set.Ico 0 (2 * Real.pi) ∧ L.height q.2.1 q.2.2 = t) ∧ toLex q.1 < toLex q.2}

/-- The **sign of a point** of a link in the Kontsevich integral: `-1` where the height decreases
along the link, and `1` elsewhere. The product of the signs of the end points of the chords of a
pairing `P` is `(-1)^↓`, where `↓` is the number of these points at which the height decreases.

See more: cdm-vassiliev-book p.232
See more: chmutov-duzhin-kontsevich-integral p.4 -/
def descentSign (p : Fin n × ℝ) : ℂ :=
  if deriv (L.height p.1) p.2 < 0 then -1 else 1

/-- The coefficient of `dt` in the form `(dz - dz') / (z - z') = d log (z - z')` along a horizontal
chord of a link, when the two end points `(z, t)` and `(z', t)` follow their branches of the link
as the height `t` varies. Along a branch with parameter `s` we have
`dz / dt = (dz / ds) / (dt / ds)`.

See more: cdm-vassiliev-book p.232
Convention: neither end point is a critical point of the height, as in the source; division by zero gives zero. -/
def logForm (q : (Fin n × ℝ) × (Fin n × ℝ)) : ℂ :=
  (deriv (planar L q.1.1) q.1.2 / deriv (L.height q.1.1) q.1.2 -
      deriv (planar L q.2.1) q.2.2 / deriv (L.height q.2.1) q.2.2) /
    (planar L q.1.1 q.1.2 - planar L q.2.1 q.2.2)

/-- The **integrand of a pairing** in the Kontsevich integral: for a pairing `P`, which chooses the
horizontal chord with the end points `(z_j, t_j)` and `(z_j', t_j)` at the height `t_j`, the
coefficient of `dt₁ ∧ ⋯ ∧ dt_m` in `(-1)^↓ ∏ (dz_j - dz_j') / (z_j - z_j')`, where `↓` is the number
of end points at which the height decreases along the link.

See more: cdm-vassiliev-book p.230
See more: chmutov-duzhin-kontsevich-integral p.4
Convention: the factor `(2πi)⁻ᵐ` and the chord diagram of the pairing are not part of it; it is `1` for the empty pairing. -/
def pairingWeight {m : ℕ} (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) : ℂ :=
  ∏ j, descentSign L (P j).1 * descentSign L (P j).2 * logForm L (P j)

end Published2.KontsevichIntegral

end

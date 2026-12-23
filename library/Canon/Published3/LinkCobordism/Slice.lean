/-
Slices of link cobordisms, and the parts of a movie in which the slices move by an isotopy.
-/
import Canon.Knot.Cobordism

/-!
# Slices of link cobordisms

The last coordinate of `ℝ³ × [0, 1]` is the time.  At most times the slice of a link cobordism is
an oriented link, a still of the movie that the surface makes, and as long as this goes on the
stills form an isotopy of links.

## Main definitions

* `Published3.LinkCobordism.IsSliceAt`: the slice of a link cobordism at a time is a given
  oriented link.
* `Published3.LinkCobordism.IsIsotopyPiece`: between two times the slices are a given moving link.
-/

open scoped Manifold ContDiff

namespace Published3.LinkCobordism

variable {n₀ n₁ n : ℕ} {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The slice of the link cobordism `S` at the time `t` is the oriented link `L`.

* The points `x` of `ℝ³` for which `(x, t)` lies on the surface are the points of `L`.
* `L` has the direction that the orientation of the surface gives to its slices: near each point
  of `L` the surface has a positive parametrization whose first partial derivative there is the
  velocity of `L` and whose second one points to later times.  In particular the surface is
  transverse to the level `t`.

The components of `L` may be numbered in any way.

See more: rasmussen-slice-genus p.9
Convention: (velocity of the slice, vector to later times) is a positive frame of the surface, as at both ends of a `Knot.LinkCobordism`; before the time 0 and after the time 1 the surface is prolonged by cylinders, so the slices there are the two ends. -/
def IsSliceAt (S : Knot.LinkCobordism L₀ L₁) (t : ℝ)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  (∀ x, (x, t) ∈ S.carrier ↔ x ∈ L.carrier) ∧
    ∀ i s, ∃ V φ, Knot.IsPositiveChart S.carrier S.coframe V φ ∧ ∃ q ∈ V, φ q = (L i s, t) ∧
      fderiv ℝ φ q (1, 0) = (deriv (L i) s, 0) ∧ 0 < (fderiv ℝ φ q (0, 1)).2

/-- Between the times `a` and `b` the slices of the link cobordism `S` form the isotopy `Φ`: at
each of these times `t` the slice is the oriented link `Φ t`, and the point and the velocity of
`Φ t` at the parameter `s` of the `i`-th component depend continuously on `t` and `s`.  So each
component of the first slice is followed to a component of the last one.

See more: standard textbooks
Convention: the isotopy is a family of smooth links that is continuous in the time together with its velocity; a smooth family is one. The family outside the times from `a` to `b` does not matter. -/
def IsIsotopyPiece (S : Knot.LinkCobordism L₀ L₁) (a b : ℝ)
    (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  a ≤ b ∧
    (∀ i, ContinuousOn (fun p : ℝ × ℝ => (Φ p.1 i p.2, deriv (Φ p.1 i) p.2))
      (Set.Icc a b ×ˢ Set.univ)) ∧
    ∀ t ∈ Set.Icc a b, IsSliceAt S t (Φ t)

end Published3.LinkCobordism

/-
The events in the movie of a link cobordism, and general position.
-/
import Canon.Published3.Knot.GenericHomotopy
import Canon.Published3.Knot.LinkFamily
import Canon.Published3.LinkCobordism.CriticalPoint
import Canon.Published3.LinkCobordism.RegularSlice

/-!
# Link cobordisms in general position

The slices of a link cobordism at increasing times form a movie.  After a small isotopy of the
surface all but finitely many slices are links with a regular projection to the plane, and at each
of the exceptional times only one thing happens: either a circle is born or dies, or two arcs are
joined the other way at a saddle, or the diagram changes by one Reidemeister move.

## Main definitions

* `Published3.LinkCobordism.IsMovie S a b F`: between the times `a` and `b` the slices of `S` are
  the moving link `F`.
* `Published3.LinkCobordism.IsMorseEvent S e x`: at the time `e` the only thing that happens is a
  nondegenerate critical point of the time, at the point `x`.
* `Published3.LinkCobordism.IsEventTime S e`: at the time `e` exactly one elementary event happens.
* `Published3.LinkCobordism.IsInGeneralPosition S`: the surface is in general position.
-/

open scoped Manifold

namespace Published3.LinkCobordism

variable {n₀ n₁ : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  (S : Knot.LinkCobordism L₀ L₁)

/-- Between the times `a` and `b` the movie of the link cobordism `S` is the moving link `F`, a
smooth isotopy of links with its own time from `0` to `1`: the slice of `S` at the time
`a + u (b - a)` is the link `F` at the time `u`.

See more: standard textbooks
Convention: slices and links are compared as sets of points, so that the components of `F` may have any directions. -/
def IsMovie (a b : ℝ) {n : ℕ}
    (F : LinkFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  a < b ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, timeSlice S (a + u * (b - a)) = ⋃ i, Set.range (F.toFun u i)

/-- At the time `e` the movie of the link cobordism `S` passes through a Morse event at the point
`x`: `x` is a nondegenerate critical point of the time, where a circle is born or dies or two arcs
are joined the other way, and nothing else happens at this time.

See more: rasmussen-slice-genus p.9 -/
structure IsMorseEvent (e : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The point `x` of the slice is a nondegenerate critical point of the time. -/
  exists_hasMorseIndex : ∃ k, HasMorseIndex S (x, e) k
  /-- The tangent plane of the surface at `x`, a plane of `ℝ³`, contains no vertical vector. -/
  vertProj_ne_zero : ∀ v ∈ sliceTangent S e x, v ≠ 0 → Diagram.vertProj v ≠ 0
  /-- No other point of the slice lies above or below `x`. -/
  eq_of_vertProj_eq : ∀ y ∈ timeSlice S e, Diagram.vertProj y = Diagram.vertProj x → y = x
  /-- Everywhere else the slice has a regular projection. -/
  hasRegularProjectionOver : HasRegularProjectionOver S e {Diagram.vertProj x}ᶜ

/-- At the time `e` the movie of the link cobordism `S` passes through a Reidemeister event: near
this time the slices are a moving link, whose projection passes through a single cusp, a single
tangency or a single triple point at the time `e`.

See more: rasmussen-slice-genus p.9 -/
def IsReidemeisterEvent (e : ℝ) : Prop :=
  ∃ (n : ℕ) (F : LinkFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (a b u : ℝ), IsMovie S a b F ∧ u ∈ Set.Ioo (0 : ℝ) 1 ∧ a + u * (b - a) = e ∧
      (PlaneHomotopy.IsCuspAt (fun u i s => Diagram.vertProj (F.toFun u i s)) u ∨
        PlaneHomotopy.IsTangencyAt (fun u i s => Diagram.vertProj (F.toFun u i s)) u ∨
        PlaneHomotopy.IsTripleAt (fun u i s => Diagram.vertProj (F.toFun u i s)) u)

/-- The time `e` is an event time of the link cobordism `S`: exactly one elementary event happens in
the movie of `S` at this time, a Morse event or a Reidemeister event.

See more: rasmussen-slice-genus p.9
See more: clark-morrison-walker-functoriality p.10 -/
def IsEventTime (e : ℝ) : Prop :=
  (∃ x, IsMorseEvent S e x) ∨ IsReidemeisterEvent S e

/-- The link cobordism `S` is in general position with respect to the time and to the projection to
the plane: its slice is a link with a regular projection at all but finitely many times, and each of
these exceptional times is an event time.

See more: rasmussen-slice-genus p.9 -/
def IsInGeneralPosition : Prop :=
  ∃ T : Finset ℝ, (∀ e ∈ T, IsEventTime S e) ∧ ∀ t ∉ T, HasRegularProjectionOver S t Set.univ

end Published3.LinkCobordism

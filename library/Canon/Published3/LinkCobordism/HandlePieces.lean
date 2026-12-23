/-
Pieces of movies: births, deaths and saddles.
-/
import Canon.Knot.Movie
import Canon.Published3.LinkCobordism.CriticalPoint

/-!
# Handle pieces of movies

The slices of a link cobordism between two times are seen in the plane, by the vertical
projection.  In a handle piece everything happens over a small round disc of the plane: there the
time has one critical point on the surface, and elsewhere nothing moves.  By the index of that
point, a circle is born, two arcs are joined the other way, or a circle dies.

## Main definitions

* `Published3.LinkCobordism.partOver`: the part of the surface over a disc, between two times.
* `Published3.LinkCobordism.IsHandlePiece`: between two times one handle is added over a disc.
* `Published3.LinkCobordism.IsCirclePiece`: between two times a circle is born or dies.
* `Published3.LinkCobordism.IsSaddlePiece`: between two times two arcs are joined the other way.
-/

open scoped Manifold ContDiff

namespace Published3.LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The part of the surface of the link cobordism `S` between the times `a` and `b` that lies over
the closed round disc of the plane with centre `c` and radius `r`. -/
def partOver (S : Knot.LinkCobordism L₀ L₁) (a b : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {p ∈ S.carrier | p.2 ∈ Set.Icc a b ∧ p.1 ∈ Knot.vertCylinder (Metric.closedBall c r)}

/-- Between the times `a` and `b` the link cobordism `S` adds one handle, of index `k`, over the
round disc of the plane with centre `c` and radius `r > 0`.

* Outside the vertical cylinder over the open disc all the slices have the same points.
* Over the closed disc the surface is a disc.
* That disc is the graph of a smooth height over a part of the plane times the time.  So no
  crossing of the link diagrams lies over the closed disc.
* The time has one critical point on that disc.  It lies strictly between the times `a` and `b`,
  and it is non-degenerate of index `k`.

See more: standard textbooks
Convention: the handle is added to the part of the surface up to a given time; index 0 is a birth, index 1 a saddle and index 2 a death. -/
def IsHandlePiece (S : Knot.LinkCobordism L₀ L₁) (a b : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (k : ℕ) : Prop :=
  0 < r ∧
    (∀ t ∈ Set.Icc a b, ∀ x ∉ Knot.vertCylinder (Metric.ball c r),
      (x, t) ∈ S.carrier ↔ (x, a) ∈ S.carrier) ∧
    Nonempty (partOver S a b c r ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    (∃ h : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ, ContDiff ℝ ∞ h ∧
      ∀ p ∈ partOver S a b c r, p.1 2 = h (Diagram.vertProj p.1, p.2)) ∧
    ∃ p ∈ partOver S a b c r, a < p.2 ∧ p.2 < b ∧ HasMorseIndex S p k ∧
      ∀ p' ∈ partOver S a b c r, IsCriticalPoint S p' → p' = p

/-- Between the times `a` and `b` the link cobordism `S` is the birth or the death of a circle over
the round disc of the plane with centre `c` and radius `r`: it adds one handle there, either of
index 0, while no point of the first slice lies over the closed disc, or of index 2, while no point
of the last slice lies over it.

See more: standard textbooks -/
def IsCirclePiece (S : Knot.LinkCobordism L₀ L₁) (a b : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Prop :=
  (IsHandlePiece S a b c r 0 ∧ ∀ x ∈ Knot.vertCylinder (Metric.closedBall c r),
      (x, a) ∉ S.carrier) ∨
    (IsHandlePiece S a b c r 2 ∧ ∀ x ∈ Knot.vertCylinder (Metric.closedBall c r),
      (x, b) ∉ S.carrier)

/-- Between the times `a` and `b` the link cobordism `S` is a saddle over the round disc of the
plane with centre `c` and radius `r`: it adds one handle of index 1 there.  So over this disc, which
has no crossings, the slices before the critical time are two arcs, and those after it are two arcs
that join the same four ends the other way.

See more: standard textbooks -/
def IsSaddlePiece (S : Knot.LinkCobordism L₀ L₁) (a b : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Prop :=
  IsHandlePiece S a b c r 1

end Published3.LinkCobordism

/-
Pieces of movies in which one elementary string interaction happens.
-/
import Canon.Diagram.MoveInDisc
import Canon.Published3.LinkCobordism.HandlePieces
import Canon.Published3.LinkCobordism.IsotopyPieces

/-!
# Elementary pieces of movies

A link cobordism in general position is cut, at finitely many times, into elementary cobordisms.
Between two consecutive times one sees the link diagram move in the plane, or change by one local
move: a Reidemeister move, the birth of a circle, the death of a circle, or a saddle.

## Main definitions

* `Published3.LinkCobordism.IsReidemeisterPiece`: between two times a link cobordism is one
  Reidemeister move in a given disc of the plane.
* `Published3.LinkCobordism.IsElementaryPiece`: between two times a link cobordism is the elementary
  cobordism of a given kind.
-/

open scoped Manifold

namespace Published3.LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {X Y : Σ P : Diagram.PD, P.Orientation}

/-- Between the times `a` and `b` the link cobordism `S` is one Reidemeister move in the closed disc
`Δ` of the plane.

* The slices form an isotopy `Φ` of links, in which the links move only over `Δ`.
* The diagram `D'` of the last link arises from the diagram `D` of the first one by a Reidemeister
  move of type I, II or III in `Δ`.
* At exactly one time the link has no diagram, because its projection to the plane has a cusp, two
  branches that touch one another, or a triple point.  This is when the move is made.

See more: rasmussen-slice-genus p.9
See more: bar-natan-tangles-cobordisms p.30
See more: bar-natan-tangles-cobordisms p.3
See more: bar-natan-tangles-cobordisms p.2
Convention: nothing moves outside the disc; an isotopy of the plane, which the source allows at the same time, is a piece of its own, before or after this one. -/
def IsReidemeisterPiece (S : Knot.LinkCobordism L₀ L₁) (a b : ℝ)
    (Δ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (n : ℕ) (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (D D' : Diagram.PlaneDiagram n),
    IsLocalIsotopyPiece S a b Φ Δ ∧ D.IsProjectionOf (Φ a) ∧ D'.IsProjectionOf (Φ b) ∧
      D.IsReidemeisterMoveIn D' Δ ∧
      ∃! t, t ∈ Set.Icc a b ∧ ∀ E : Diagram.PlaneDiagram n, ¬ E.IsProjectionOf (Φ t)

/-- Between the times `a` and `b` the link cobordism `S` is an **elementary cobordism** of the kind
`k` from the frame `F` to the frame `G`.  The slices at the times `a` and `b` are the links of `F`
and `G`, and in between one of the following happens.

* Isotopy of the plane: the link diagram moves, and no crossing appears or disappears.
* Reidemeister move: the link diagram changes by one Reidemeister move in a disc of the plane.
* Birth, saddle or death: the time has one critical point on `S`, of index 0, 1 or 2, and over a
  round disc of the plane without crossings a circle is born, two arcs are joined the other way, or
  a circle dies.

Except in the isotopy of the plane, nothing moves outside the disc.

See more: rasmussen-slice-genus p.9
See more: bar-natan-tangles-cobordisms p.30
Convention: an isotopy of the plane, in which the diagram keeps its type, is counted as a kind of its own, so that in the other kinds nothing moves outside the disc. -/
def IsElementaryPiece (S : Knot.LinkCobordism L₀ L₁) (a b : ℝ) (k : Knot.MoveKind)
    (F : Knot.Frame X) (G : Knot.Frame Y) : Prop :=
  IsSliceAt S a F.link ∧ IsSliceAt S b G.link ∧
    match k with
    | .isotopy => ∃ d l, IsPlanarIsotopyPiece S a b F G d l
    | .reidemeister => ∃ Δ, IsReidemeisterPiece S a b Δ
    | .birth => ∃ c r, IsCirclePiece S a b c r ∧ IsHandlePiece S a b c r 0
    | .saddle => ∃ c r, IsSaddlePiece S a b c r
    | .death => ∃ c r, IsCirclePiece S a b c r ∧ IsHandlePiece S a b c r 2

end Published3.LinkCobordism

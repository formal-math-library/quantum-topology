/-
Movies of plane diagrams of links: births, deaths, saddles, and finite sequences of steps.
-/
import Canon.Diagram.SeifertSmoothing
import Canon.Published.LinkMovie.MoveEuler

/-!
# Movies of plane diagrams

The levels of a link cobordism in general position project to plane diagrams, and between two
levels taken close enough to each other the diagram undergoes an isotopy of the plane, one
Reidemeister move or one Morse move: the birth of a circle, the death of a circle, or a saddle.
This file states the Morse moves for plane diagrams, each inside a round disc, and takes a movie
to be a finite sequence of plane diagrams in which any two consecutive ones differ by one such
step.

A birth changes the number of the curves, and a saddle joins two curves or cuts one, so that no
parametrization survives.  The diagrams before and after are therefore compared as pictures:
outside the disc they pass through the same points, in the same directions, with the same
overcrossings.

## Main definitions

* `Published.LinkMovie.AgreeOutside c r D D'`: outside a disc the diagrams are the same picture.
* `Published.LinkMovie.IsBirthIn c r D D'`: a circle is born inside a disc.
* `Published.LinkMovie.IsSaddleIn c r D D'`: two arcs in a disc are joined again the other way.
* `Published.LinkMovie.IsElementaryStep k X Y`: one step of a movie, of the kind `k`.
* `Published.LinkMovie.PlaneMovie X Y`: the movies from `X` to `Y`.
* `Published.LinkMovie.PlaneMovie.euler m`: the Euler characteristic of the surface of a movie.
-/

namespace Published.LinkMovie

open Diagram

variable {n m : ℕ}

/-- Outside the open disc with centre `c` and radius `r`, the plane diagram `D` runs along the
plane diagram `D'`: wherever a curve of `D` passes through a point outside the disc, a curve of
`D'` passes through the same point in the same direction, and it is an overcrossing there exactly
when the curve of `D` is. -/
def RunsAlongOutside (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (D : PlaneDiagram n)
    (D' : PlaneDiagram m) : Prop :=
  ∀ i t, D i t ∉ Metric.ball c r → ∃ j u, D' j u = D i t ∧
    SameRay ℝ (deriv (D' j) u) (deriv (D i) t) ∧ (D'.IsOver j u ↔ D.IsOver i t)

/-- Outside the open disc with centre `c` and radius `r`, the plane diagrams `D` and `D'` are the
same picture: each runs along the other, so that they have the same points, directions and
overcrossings there.  Neither the numbering of the curves nor their parametrization is
compared. -/
def AgreeOutside (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (D : PlaneDiagram n)
    (D' : PlaneDiagram m) : Prop :=
  RunsAlongOutside c r D D' ∧ RunsAlongOutside c r D' D

/-- The plane diagram `D'` is the plane diagram `D` after the **birth of a circle** in the disc
with centre `c` and radius `r`.

* The closed disc does not meet `D`.
* The open disc contains exactly one of the curves of `D'`, the whole of it, and no point of the
  others; this curve, the new circle, passes through no crossing.
* Outside the open disc the two diagrams are the same picture.

The new circle may run in either direction.  Read from `D'` to `D`, the same change is the
**death of a circle**.

See more: hayden-sundberg-khovanov-homology-exotic p.9 ; boden-chrisman-virtual-concordance-generalized p.8 ; bar-natan-tangles-cobordisms p.31
Convention: the disc is round, as for the Reidemeister moves of plane diagrams; the new circle is any simple closed curve inside it. -/
def IsBirthIn (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (D : PlaneDiagram n)
    (D' : PlaneDiagram m) : Prop :=
  (∀ i t, D i t ∉ Metric.closedBall c r) ∧
    (∃ k, (∀ j u, D' j u ∈ Metric.ball c r ↔ j = k) ∧ ∀ u, D' k u ∉ D'.crossings) ∧
    AgreeOutside c r D D'

/-- The plane diagrams `D` and `D'` differ by a **saddle** in the disc with centre `c` and radius
`r`.

* The closed disc contains no crossing of either diagram.
* It meets each of the two diagrams in two disjoint arcs, whose end points alone lie on the
  boundary circle.
* The arcs have the same four end points in `D` and in `D'`, but they are joined the other way: the
  arc of `D'` that begins where the first arc of `D` begins ends where the second arc of `D` ends,
  and the arc of `D'` that begins where the second one begins ends where the first one ends.
* Outside the open disc the two diagrams are the same picture.

See more: hayden-sundberg-khovanov-homology-exotic p.9 ; boden-chrisman-virtual-concordance-generalized p.8 ; clark-morrison-walker-functoriality p.10
Convention: the disc is round, as for the Reidemeister moves of plane diagrams; the curves are directed and the saddle respects the directions. -/
def IsSaddleIn (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (D : PlaneDiagram n)
    (D' : PlaneDiagram m) : Prop :=
  Disjoint (D.crossings ∪ D'.crossings) (Metric.closedBall c r) ∧
    (∃ i₁ i₂ a₁ b₁ a₂ b₂ j₁ j₂ s₁ t₁ s₂ t₂, D.MeetsInTwoArcs c r i₁ i₂ a₁ b₁ a₂ b₂ ∧
      D'.MeetsInTwoArcs c r j₁ j₂ s₁ t₁ s₂ t₂ ∧ D' j₁ s₁ = D i₁ a₁ ∧ D' j₁ t₁ = D i₂ b₂ ∧
      D' j₂ s₂ = D i₂ a₂ ∧ D' j₂ t₂ = D i₁ b₁) ∧
    AgreeOutside c r D D'

/-- One **elementary step of a movie** of plane diagrams, from the diagram `X` to the diagram `Y`,
by its kind: an isotopy of the plane, one Reidemeister move in either direction, the birth of a
circle, the death of a circle, or a saddle.  The curves of the diagrams are directed, and each
step respects the directions.

See more: hayden-sundberg-khovanov-homology-exotic p.9 ; clark-morrison-walker-functoriality p.10 ; bar-natan-tangles-cobordisms p.30 -/
inductive IsElementaryStep :
    Knot.MoveKind → (Σ n, PlaneDiagram n) → (Σ n, PlaneDiagram n) → Prop
  | isotopy {n : ℕ} {D D' : PlaneDiagram n} (h : D.PlaneIsotopic D') :
      IsElementaryStep .isotopy ⟨n, D⟩ ⟨n, D'⟩
  | reidemeister {n : ℕ} {D D' : PlaneDiagram n} (h : D.IsReidemeisterMove D') :
      IsElementaryStep .reidemeister ⟨n, D⟩ ⟨n, D'⟩
  | birth {n m : ℕ} {D : PlaneDiagram n} {D' : PlaneDiagram m} {c : EuclideanSpace ℝ (Fin 2)}
      {r : ℝ} (h : IsBirthIn c r D D') : IsElementaryStep .birth ⟨n, D⟩ ⟨m, D'⟩
  | death {n m : ℕ} {D : PlaneDiagram n} {D' : PlaneDiagram m} {c : EuclideanSpace ℝ (Fin 2)}
      {r : ℝ} (h : IsBirthIn c r D' D) : IsElementaryStep .death ⟨n, D⟩ ⟨m, D'⟩
  | saddle {n m : ℕ} {D : PlaneDiagram n} {D' : PlaneDiagram m} {c : EuclideanSpace ℝ (Fin 2)}
      {r : ℝ} (h : IsSaddleIn c r D D') : IsElementaryStep .saddle ⟨n, D⟩ ⟨m, D'⟩

/-- The quiver of movies of plane diagrams: its vertices are the plane diagrams, with any number
of curves, and its arrows are the elementary steps, each with its kind. -/
abbrev planeMovieQuiver : Quiver (Σ n, PlaneDiagram n) :=
  ⟨fun X Y => {k : Knot.MoveKind // IsElementaryStep k X Y}⟩

/-- A **movie of plane diagrams** from `X` to `Y`: a finite sequence of plane diagrams that begins
with `X` and ends with `Y`, with an elementary step between any two consecutive ones; that is, a
path from `X` to `Y` in the quiver of movies.

See more: hayden-sundberg-khovanov-homology-exotic p.9 ; glw-annular-khovanov-homology p.15 ; bar-natan-tangles-cobordisms p.30 -/
abbrev PlaneMovie (X Y : Σ n, PlaneDiagram n) : Type := @Quiver.Path _ planeMovieQuiver X Y

/-- The **Euler characteristic of the surface** that a movie of plane diagrams sweeps out: the sum
of the Euler characteristics of its elementary steps, that is the number of births plus the number
of deaths minus the number of saddles.

See more: boden-chrisman-virtual-concordance-generalized p.8 ; rasmussen-slice-genus p.10 -/
def PlaneMovie.euler {X : Σ n, PlaneDiagram n} : ∀ {Y : Σ n, PlaneDiagram n}, PlaneMovie X Y → ℤ
  | _, @Quiver.Path.nil _ planeMovieQuiver _ => 0
  | _, @Quiver.Path.cons _ planeMovieQuiver _ _ _ p s => PlaneMovie.euler p + moveEuler s.1

end Published.LinkMovie

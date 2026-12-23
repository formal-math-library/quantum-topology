/-
Crossing circles of links.
-/
import Canon.Diagram.Projection

/-!
# Crossing circles

In a twist region of a diagram two strands twist around each other, so that the regions between them
form a string of bigons. A link is augmented at a twist region by a circle around the two strands.
Surgery along this crossing circle changes the number of crossings of the twist region.

## Main definition

* `Published2.CrossingCircle.IsCrossingCircle D L v B C`: the set `C` is a crossing circle of the
  link `L` at the string of bigons `B` with the crossings `v` in its diagram `D`.
-/

namespace Published2.CrossingCircle

open Diagram Set
open scoped Manifold

variable {n k : ℕ} (D : PlaneDiagram n)

/-- The set `e` is an edge of the diagram `D` from the crossing `v` to the crossing `w`: a piece of
a curve that joins them and passes through no crossing in between. -/
def IsEdge (v w : EuclideanSpace ℝ (Fin 2)) (e : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ i s t, e = D i '' uIcc s t ∧ D i s = v ∧ D i t = w ∧
    ∀ x ∈ uIcc s t, D i x ∈ D.crossings ↔ x = s ∨ x = t

/-- The set `B` is a bigon of the diagram `D` with the vertices `v` and `w`, two different
crossings: a region, that is a component of the complement of the curves, whose boundary consists of
exactly two edges, both of them between `v` and `w`. -/
def IsBigon (v w : EuclideanSpace ℝ (Fin 2)) (B : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  v ≠ w ∧ (∃ x ∈ (⋃ i, range (D i))ᶜ, B = connectedComponentIn (⋃ i, range (D i))ᶜ x) ∧
    ∃ e e', e ≠ e' ∧ IsEdge D v w e ∧ IsEdge D v w e' ∧ frontier B = e ∪ e'

/-- The crossings `v 0, …, v k` and the bigons `B 0, …, B (k - 1)` form a string of bigons that are
arranged end to end at their vertices: `B m` has the vertices `v m` and `v (m + 1)`, and no two of
the bigons have an edge in common. -/
def IsBigonString (v : Fin (k + 1) → EuclideanSpace ℝ (Fin 2))
    (B : Fin k → Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ m, v m ∈ D.crossings) ∧ (∀ m : Fin k, IsBigon D (v m.castSucc) (v m.succ) (B m)) ∧
    Pairwise fun l m => (frontier (B l) ∩ frontier (B m)).Finite

/-- The set `C` is a *crossing circle* of the link `L` in `ℝ³` for a twist region of its diagram
`D`, which is the string of the bigons `B` with the crossings `v`. It is an unknotted circle around
the two strands of the twist region: an ellipse in the vertical plane over a segment through one of
the crossings. The segment lies outside of the bigons and meets the diagram in no other point. The
two strands pass through the flat disc inside of the ellipse.

See more: purcell-hyperbolic-knot-theory p.146
Convention: any string of bigons is allowed, also a single crossing without bigons; the source takes the maximal ones in which the crossings alternate. The ellipse has the half axes `u` and `r` and the height `c` of its centre. -/
def IsCrossingCircle
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) (B : Fin k → Set (EuclideanSpace ℝ (Fin 2)))
    (C : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  D.IsProjectionOf L ∧ IsBigonString D v B ∧
    ∃ (m : Fin (k + 1)) (u : EuclideanSpace ℝ (Fin 2)) (c r : ℝ),
      C = range (fun θ => !₂[v m 0 + Real.cos θ * u 0, v m 1 + Real.cos θ * u 1,
        c + Real.sin θ * r]) ∧
      (∀ l, Disjoint (B l) (vertProj '' C)) ∧
      ∀ i t, D i t ∈ vertProj '' C → D i t = v m ∧ L i t ∈ convexHull ℝ C \ C ∧
        LinearIndependent ℝ ![deriv (D i) t, u]

end Published2.CrossingCircle

/-
The Seifert state of an oriented diagram: its Seifert circles, drawn in the plane.
-/
import Canon.StandardForms.AlexanderBreadth

/-!
# Seifert states

The first step of Seifert's algorithm smooths every crossing of an oriented plane diagram in the
way that respects the directions.  The result is a family of disjoint simple closed curves, the
Seifert circles, which make up the Seifert state of the diagram.  Here each crossing has a window, a
square about the crossing in which the diagram has been replaced by the smoothing.

## Main definition

* `Published3.IsSeifertState P φ C`: the sets `C i` are the Seifert circles of the diagram `P`,
  smoothed inside the windows `φ x`.
-/

namespace Published3

open Set Diagram
open Diagram.PlaneDiagram (square)

/-- The sets `C i` are the **Seifert circles** of the oriented plane diagram `P`, which make up its
Seifert state, with the crossings smoothed inside the windows `φ x`.

A window is a closed topological square about a crossing which the diagram meets in its two
diagonals, both run through upwards.  The Seifert circles are disjoint simple closed curves.  Off
the windows they make up the diagram.  In a window they are two arcs `φ x (± w y, y)`, one on either
side of the crossing, both running from the lower to the upper corner on that side.

See more: kindred-simple-proof-crowell p.3
Convention: diagram in the plane instead of the sphere; the circles are sets, and they carry the directions of the diagram; the windows in which the crossings are smoothed are part of the data. -/
def IsSeifertState {n : ℕ} {ι : Type*} (P : PlaneDiagram n)
    (φ : P.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2))
    (C : ι → Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ x : P.crossings, ∃ w, StandardForms.AlexanderBreadth.IsWindow P x (φ x) w) ∧
    Pairwise (fun x y => Disjoint (φ x '' square) (φ y '' square)) ∧
    (∀ i, ∃ γ : Circle → EuclideanSpace ℝ (Fin 2),
      Continuous γ ∧ Function.Injective γ ∧ range γ = C i) ∧
    Pairwise (fun i j => Disjoint (C i) (C j)) ∧
    (⋃ i, C i) \ ⋃ x, φ x '' square = (⋃ i, range (P i)) \ ⋃ x, φ x '' square ∧
    ∀ x, ∃ w : C(ℝ, Ioc (0 : ℝ) 1),
      (⋃ i, C i) ∩ φ x '' square = φ x '' {p ∈ square | |p.1| = w p.2}

end Published3

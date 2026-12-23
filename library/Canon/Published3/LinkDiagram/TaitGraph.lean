/-
The Tait graph of a checkerboard coloured link diagram.
-/
import Canon.Diagram.CheckerboardColouring
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Published3.LinkDiagram.Region
import Mathlib.Combinatorics.Graph.Basic

/-!
# The Tait graph of a link diagram

A checkerboard colouring of a link diagram makes the diagram into a graph with signs on its
edges: the vertices are the black regions and the edges are the crossings.

## Main definitions

* `Published3.LinkDiagram.taitGraph`: the Tait graph of the black regions of a colouring.
* `Published3.LinkDiagram.IsPositiveEdge`: the crossings that are positive edges.
-/

namespace Published3.LinkDiagram

open Diagram

/-- The Tait graph, or checkerboard graph, of the link diagram `D` with the checkerboard colouring
`χ`.  It has one vertex for each black region and one edge for each crossing, which joins the two
black regions that meet at the crossing; it is a loop if they are the same region, and crossings
between the same two regions give parallel edges.  A component of `D` without crossings bounds a
black disc and gives a vertex of its own, without edges.

See more: bloom-odd-khovanov-homology p.3
See more: dasbach-lin-volume-ish-theorem p.3
See more: purcell-hyperbolic-knot-theory p.25
See more: purcell-hyperbolic-knot-theory p.237
Convention: the code does not tell how its pieces lie to each other; they are placed side by side in one white region, each component without crossings with its black side inside, so that the graph is the disjoint union of the graphs of the pieces. -/
def taitGraph (D : PD) {χ : D.Dart → Bool} (hχ : D.IsCheckerboardColouring χ) :
    Graph (Region D) D.Crossing where
  vertexSet := {v | (∃ d, χ d = true ∧ v = regionAt D d) ∨ ∃ j, v = loopSide D j true}
  edgeSet := Set.univ
  IsLink c u v := ∃ i, χ (c, i) = true ∧ u = regionAt D (c, i) ∧ v = regionAt D (c, i + 2)
  isLink_symm c _ := ⟨by
    rintro u v ⟨i, hi, rfl, rfl⟩
    refine ⟨i + 2, (D.checkerboard_opp hχ.1 hχ.2 (c, i)).trans hi, rfl, ?_⟩
    rw [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero]⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro c u v x y ⟨i, hi, rfl, rfl⟩ ⟨j, hj, rfl, rfl⟩
    have key : ∀ f : ZMod 4 → Bool, (∀ k, f (k + 1) = !f k) → ∀ i j, f i = true → f j = true →
        i = j ∨ i = j + 2 := by decide
    rcases key (fun k => χ (c, k)) (fun k => D.checkerboard_rot hχ.1 hχ.2 (c, k)) i j hi hj with
      rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink c := by
    refine ⟨fun _ => ?_, fun _ => Set.mem_univ c⟩
    cases h : χ (c, 0)
    · have h1 : χ (c, 1) = !χ (c, 0) := D.checkerboard_rot hχ.1 hχ.2 (c, 0)
      exact ⟨_, _, 1, by rw [h1, h]; rfl, rfl, rfl⟩
    · exact ⟨_, _, 0, h, rfl, rfl⟩
  left_mem_of_isLink := by
    rintro c u v ⟨i, hi, rfl, -⟩
    exact Or.inl ⟨_, hi, rfl⟩

/-- The crossing `c` is a positive edge of the Tait graph of the black regions of the colouring
`χ`: the `A`-smoothing at `c` joins the two black corners there.  At each black corner `(c, i)`,
which lies between the darts `(c, i - 1)` and `(c, i)`, the arc of the smoothing that starts from
`(c, i)` thus turns away from the corner, to `(c, i + 1)`.  The other crossings are the negative
edges, at which the `A`-smoothing joins the white corners.

See more: dasbach-lin-volume-ish-theorem p.3
Convention: the positive edges are those whose black regions are joined by the `A`-smoothing, which turns clockwise from the over strand; for a connected alternating diagram with positive edges only the source's formula gives the Jones polynomial as the Tutte polynomial at `(-t, -1 / t)`. -/
def IsPositiveEdge (D : PD) (χ : D.Dart → Bool) (c : D.Crossing) : Prop :=
  ∀ i, χ (c, i) = true → D.smooth (fun _ => false) (c, i) = (c, i + 1)

instance (D : PD) (χ : D.Dart → Bool) : DecidablePred (IsPositiveEdge D χ) := fun c =>
  inferInstanceAs (Decidable (∀ i, χ (c, i) = true → _))

end Published3.LinkDiagram

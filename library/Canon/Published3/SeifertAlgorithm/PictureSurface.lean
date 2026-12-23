/-
The surface which Seifert's algorithm builds over a Seifert state.
-/
import Canon.Published3.SeifertAlgorithm.HalfTwistedBand
import Canon.Published3.SeifertAlgorithm.Picture

/-!
# The surface over a Seifert state

The second and the third step of Seifert's algorithm turn a Seifert state into a surface: the
Seifert circles are capped by disjoint discs, all on the same side of the plane, and a half-twisted
band is attached at every crossing.

## Main definition

* `Published3.IsSeifertSurfaceOver P φ C L F`: the set `F` is made of discs capping the Seifert
  circles `C i` of the diagram `P` and of half-twisted bands between the strands of the link `L`.
-/

namespace Published3

open scoped Manifold
open Set Diagram
open Diagram.PlaneDiagram (lift square)

/-- The set `F` is a surface which **Seifert's algorithm** builds over the Seifert state of the
diagram `P` with the windows `φ x` and the circles `C i`, for a link `L` over this diagram which
leaves the plane only over the windows.

* The circles are capped by disjoint closed discs `δ i`, whose interiors lie on the same side of the
  plane.
* At each crossing there is a half-twisted band `B x`.  Its free edges are the strands of `L` over
  the window, and its ends are the arcs of the smoothing, which lie on the Seifert circles.  The
  strands may have any heights: a band between a strand above and a strand below the plane crosses
  the plane between the two arcs.
* The bands meet the discs in the plane only, and `F` is the union of the discs and the bands.

See more: kindred-simple-proof-crowell p.3
Convention: diagram in the plane instead of the sphere, discs on either side of it; discs and bands are topological, so the surface has corners at the ends of the strands; the surface is a set, its orientation with boundary the link is not recorded. -/
def IsSeifertSurfaceOver {n : ℕ} {ι : Type*} (P : PlaneDiagram n)
    (φ : P.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (C : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsSeifertState P φ C ∧ P.IsProjectionOf L ∧
    (∀ p ∈ L.carrier, (∀ x, vertProj p ∉ φ x '' square) → p 2 = 0) ∧
    ∃ (δ : ι → Metric.closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3))
      (B : P.crossings → Set (EuclideanSpace ℝ (Fin 3))),
      (∀ i, Topology.IsEmbedding (δ i) ∧
        δ i '' {z | ‖(z : ℂ)‖ = 1} = (fun q => lift q 0) '' C i) ∧
      Pairwise (fun i j => Disjoint (range (δ i)) (range (δ j))) ∧
      (∀ i j, ∀ z w : Metric.closedBall (0 : ℂ) 1,
        ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 → 0 < δ i z 2 * δ j w 2) ∧
      (∀ x, ∃ a b, IsHalfTwistedBand (φ x) a b (⋃ i, C i) (B x) ∧
        L.carrier ∩ vertProj ⁻¹' (φ x '' square) =
          (fun y => lift (φ x (y, y)) (a y)) '' Icc (-1) 1 ∪
            (fun y => lift (φ x (-y, y)) (b y)) '' Icc (-1) 1) ∧
      (∀ i x, ∀ p ∈ range (δ i) ∩ B x, p 2 = 0) ∧
      F = (⋃ i, range (δ i)) ∪ ⋃ x, B x

end Published3

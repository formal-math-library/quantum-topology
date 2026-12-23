/-
Pieces of movies: isotopies of the plane, and isotopies over a part of the plane.
-/
import Canon.Knot.Movie
import Canon.Published3.LinkCobordism.Slice

/-!
# Isotopy pieces of movies

The slices of a link cobordism between two times are seen in the plane, by the vertical
projection.  When they form an isotopy, either the link diagram moves by an isotopy of the plane,
or it changes at some time, by a Reidemeister move, over a part of the plane.

## Main definitions

* `Published3.LinkCobordism.IsPlanarIsotopyPiece`: between two times the link diagram only moves by
  an isotopy of the plane, which follows the crossings.
* `Published3.LinkCobordism.IsLocalIsotopyPiece`: between two times the links move only over a
  given part of the plane.
-/

open scoped Manifold

namespace Published3.LinkCobordism

variable {n₀ n₁ n : ℕ} {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {X Y : Σ P : Diagram.PD, P.Orientation}

/-- Between the times `a` and `b` the link cobordism `S` is an isotopy of the plane from the frame
`F` to the frame `G`, with the relabelling `d`, `l`.

* The slices form an isotopy `Φ`, which begins at the link of `F` and ends at the link of `G`, the
  components of `G` being numbered in any way.
* Every slice projects to a link diagram in the plane, so that no crossing appears or disappears.
* The relabelling tells what each crossing and each circle without crossings becomes: the crossing
  of a dart `x` of `F` moves continuously to the crossing of the dart `d x` of `G`, and the circle
  `j` of `F` to the circle `l j` of `G`.

See more: standard textbooks
Convention: the diagrams are shown by frames, links above their diagrams with a code placed on them; `Knot.CarriesDart` follows the crossings, with the times from `a` to `b` counted from 0 to 1. -/
def IsPlanarIsotopyPiece (S : Knot.LinkCobordism L₀ L₁) (a b : ℝ) (F : Knot.Frame X)
    (G : Knot.Frame Y) (d : X.1.Dart ≃ Y.1.Dart) (l : Fin X.1.loops ≃ Fin Y.1.loops) : Prop :=
  ∃ (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
    (e : Fin F.n ≃ Fin G.n),
    IsIsotopyPiece S a b Φ ∧ Φ a = F.link ∧ (∀ i s, Φ b i s = G.link (e i) s) ∧
      (∀ t ∈ Set.Icc a b, ∃ D : Diagram.PlaneDiagram F.n, D.IsProjectionOf (Φ t)) ∧
      (∀ x, Knot.CarriesDart F G (fun u => Φ (a + u * (b - a))) e x (d x)) ∧
      ∀ j, (G.loop (l j) : Fin G.n) = e (F.loop j)

/-- Between the times `a` and `b` the slices of the link cobordism `S` form the isotopy `Φ`, and
they move only over the subset `U` of the plane: outside the vertical cylinder over `U` all the
slices have the same points.

Original citation: Carter, Saito, Knotted Surfaces and Their Diagrams.
See more: standard notion (Sarkar, Grid diagrams and the Ozsváth-Szabó tau-invariant, arXiv:1011.5265;
Jacobsson, An invariant of link cobordisms from Khovanov homology, arXiv:math/0206303, Definition 7)
Convention: the sets of points of the slices are at rest outside the cylinder over `U`; the parametrizations may slide along these points. -/
def IsLocalIsotopyPiece (S : Knot.LinkCobordism L₀ L₁) (a b : ℝ)
    (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (U : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsIsotopyPiece S a b Φ ∧
    ∀ t ∈ Set.Icc a b, ∀ x ∉ Knot.vertCylinder U, (x, t) ∈ S.carrier ↔ (x, a) ∈ S.carrier

end Published3.LinkCobordism

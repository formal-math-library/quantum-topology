/-
Trisected 4-manifolds and their diagrams.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Prod
import Canon.Manifold3.Handlebody
import Canon.Trisection.Moves

/-!
# The 4-manifold of a trisection diagram

A trisection diagram `T` is a diagram of the oriented 4-manifold `X` when `X` is glued from the
surface thickened by a disc, three thickened handlebodies in which the curves of the three
colours bound discs, and three copies of `Trisection.model`.  In place of the gluing, the
pieces are recognised inside `X`: a tubular neighbourhood `S × ℝ²` of the surface, in which
the three pieces are the three sectors between the rays at the angles `0`, `2π/3`, `4π/3`,
and the three sectors themselves, each of them a 1-handlebody with a corner along the surface.

## Main definitions

* `Trisection.IsDiagramOf T X`: `T` is a diagram of the oriented 4-manifold `X`.
-/

open Set Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace Trisection

/-- The point of the plane with polar coordinates `(r, θ)`. -/
def polar (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * Real.cos θ, r * Real.sin θ]

/-- The closed sector of the plane between the rays at the angles `2π c/3` and `2π (c + 1)/3`. -/
def sector (c : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | ∃ r θ : ℝ, 0 ≤ r ∧ 2 * π * (c : ℝ) / 3 ≤ θ ∧ θ ≤ 2 * π * ((c : ℝ) + 1) / 3 ∧
    w = polar r θ}

/-- The closed upper half of the open unit disc. -/
def halfDisc : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | ‖w‖ < 1 ∧ 0 ≤ w 1}

/-- The trisection diagram `T` is a **diagram of the oriented 4-manifold `X`**: `X` is glued from
the surface `S` of `T` thickened by a disc, a handlebody for each colour, thickened by an interval
and attached so that its belt circles are the curves of the colour, and three 4-dimensional
1-handlebodies `Trisection.model (k c)` (`Trisection.isDiagramOf_iff_exists_gluing`).

The definition recognises these parts inside `X`.  Three pieces cover `X`, there is an orientation
preserving tubular neighbourhood `Φ : S × ℝ² → X` of `S` in which the piece `c` is the sector from
the angle `2π c/3` to `2π (c + 1)/3`, the common points of all pieces are those of `S`, and

* the piece `c` is `Trisection.model (k c)` with a corner along `S`: a map of the model onto it
  is injective, a local diffeomorphism outside a surface in the boundary, and near that surface
  opens the half disc to the sector;
* the intersection of the pieces `c - 1` and `c` is a handlebody of genus `g` bounded by `S`,
  and each curve of colour `c` bounds a disc embedded in it.

See more: ccc-4-manifold-invariants p.30
See more: ccc-4-manifold-invariants p.29
Convention: the trisection is recognised inside `X` instead of gluing, so that the diagram is one of every manifold orientation preservingly diffeomorphic to the glued one; the colours `α`, `β`, `κ` go counterclockwise round the normal plane, the orientation being that of the surface followed by the plane. -/
def IsDiagramOf (T : Diagram) (X : Manifold.OrientedManifold.{0} (𝓡 4)) : Prop :=
  ∃ (Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier)
    (piece : Fin 3 → Set X.carrier),
    Topology.IsOpenEmbedding Φ ∧ IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ Φ ∧
    (T.surface.orientation.prod (Manifold.Orientation.euclidean 2)).Preserves X.orientation Φ ∧
    (⋃ c, piece c) = univ ∧ (∀ c, Φ ⁻¹' piece c = univ ×ˢ sector c) ∧
    piece 0 ∩ piece 1 ∩ piece 2 = Φ '' (univ ×ˢ {0}) ∧
    ∀ c : Fin 3,
      (∃ (f : EuclideanSpace ℝ (Fin 4) → X.carrier)
          (e : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)),
        ContinuousOn f (model (T.k c)) ∧ InjOn f (model (T.k c)) ∧
        f '' model (T.k c) = piece c ∧
        IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f (model (T.k c) \ e '' (univ ×ˢ {0})) ∧
        IsLocalDiffeomorphOn ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ e (univ ×ˢ halfDisc) ∧
        InjOn e (univ ×ˢ halfDisc) ∧
        (∀ x w, w ∈ halfDisc → e (x, w) ∈ model (T.k c) ∧
          (e (x, w) ∈ frontier (model (T.k c)) ↔ w 1 = 0)) ∧
        ∀ x r θ, 0 ≤ r → r < 1 → 0 ≤ θ → θ ≤ π →
          f (e (x, polar r θ)) = Φ (x, polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3))) ∧
      (∃ h : ↥(piece (c + 2) ∩ piece c) ≃ₜ Manifold3.handlebody T.genus,
        ∀ x : ↥(piece (c + 2) ∩ piece c), (x : X.carrier) ∈ piece (c + 1) ↔
          (h x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody T.genus)) ∧
      ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → X.carrier, Topology.IsEmbedding F ∧
        range F ⊆ piece (c + 2) ∩ piece c ∧
        (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ piece (c + 1) ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
          F z = Φ (T.curve c i u, 0)

end Trisection

/-
The configuration of a trisection diagram in the boundary of its first piece.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Boundary
import Canon.Manifold3.SmoothHandlebody
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Prod
import Canon.Trisection.Manifold

/-!
# The configuration of a diagram in the boundary of the first piece

The boundary of the piece `0` of a trisection is a connected sum of copies of `S¹ × S²`. In it
the surface has two smooth handlebodies as sides, in which the curves of the colours `0` and `1`
bound discs, and the curves of the colour `2` are framed loops by the normal of the surface.

## Main definitions

* `HandleCalculus.IsLevelConfiguration`: a thickened surface in a three-manifold realises the
  first two colours of a diagram.
* `HandleCalculus.kappaBand`: the curves of the colour `2` as framed loops.
-/

open Set Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

/-- The thickened surface `c` of the diagram `T` in the closed oriented three-manifold `Y`, which
is a copy of the boundary of `Trisection.model (T.k 0)`, has the sides `H 0` and `H 1`: smooth
handlebodies meeting in the surface, the side `H 0` the positive one, and every curve of the colour
`0` bounds a disc in `H 0`, every one of the colour `1` in `H 1`.  The surface followed by the
normal from `H 1` into `H 0` is positive. -/
structure IsLevelConfiguration (T : Trisection.Diagram) (Y : Canon.ClosedOrientedManifold 3)
    (c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y.carrier) (H : Fin 2 → Set Y.carrier) :
    Prop where
  /-- The manifold is the boundary of the model. -/
  nonempty_diffeomorph :
    Nonempty (Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (PieceSplitting.boundary (T.k 0)).carrier)
  /-- The thickened surface is open. -/
  isOpenEmbedding : Topology.IsOpenEmbedding c
  /-- The thickened surface is smooth. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ c
  /-- The surface followed by the normal is positive. -/
  preserves : (T.surface.orientation.prod (Manifold.Orientation.euclidean 1)).Preserves
    (Manifold.Orientation.ofOther Y.orientation) c
  /-- The two sides fill the manifold. -/
  union_eq : H 0 ∪ H 1 = univ
  /-- The two sides meet in the surface. -/
  inter_eq : H 0 ∩ H 1 = range fun x => c (x, 0)
  /-- The side `0` is the positive one. -/
  mem_zero_iff : ∀ x w, c (x, w) ∈ H 0 ↔ 0 ≤ w 0
  /-- The side `1` is the negative one. -/
  mem_one_iff : ∀ x w, c (x, w) ∈ H 1 ↔ w 0 ≤ 0
  /-- The sides are smooth handlebodies of the genus of the diagram. -/
  isSmoothHandlebody : ∀ a, Manifold3.IsSmoothHandlebody T.genus (H a)
  /-- The curves of the first two colours bound discs in their sides. -/
  exists_disc : ∀ (a : Fin 2) i, ∃ F : Metric.closedBall (0 : ℂ) 1 → Y.carrier,
    Topology.IsEmbedding F ∧ range F ⊆ H a ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1,
        F z ∈ range (fun x => c (x, 0)) ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        F z = c (T.curve (Fin.castSucc a) i u, 0)

/-- The curve `i` of the colour `2` on the surface in `Y`, of period one, with the normal of the
surface as its framing. -/
def kappaBand {T : Trisection.Diagram} {Y : Canon.ClosedOrientedManifold 3}
    (c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y.carrier) (i : Fin T.genus) (t : ℝ) :
    TangentBundle (𝓡 3) Y.carrier :=
  tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) c
    ⟨(T.curve 2 i (Circle.exp (2 * π * t)), 0), (0, EuclideanSpace.single 0 1)⟩

end HandleCalculus

end

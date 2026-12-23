/-
Attaching circles for a handlebody.
-/
import Canon.Manifold3.Handlebody
import Mathlib.Analysis.Complex.Circle

/-!
# Attaching circles for a handlebody

A handlebody `U` of genus `g` is recovered from its boundary surface `S` by gluing a disc into each
of `g` disjoint simple closed curves of the surface, thickening it, and filling the sphere that is
left with a ball.  Such curves are attaching circles for `U`.  A Heegaard diagram consists of
attaching circles for the two handlebodies of a Heegaard splitting.

## Main definitions

* `Published3.IsAttachingCircles U S γ`: the closed curves `γ i` of the surface `S` are attaching
  circles for the handlebody `U` bounded by `S`.
-/

open Set Topology Manifold3

namespace Published3

/-- The closed curves `γ 0, …, γ (g - 1)` are *attaching circles* for the subset `U` of the space
`M`, a handlebody of genus `g` whose boundary surface is `S`: they are disjoint simple closed
curves on `S`; each of them is the boundary of a disc embedded in `U` that meets `S` only along its
boundary circle; and together they do not disconnect the surface.

The number of the curves is the genus of the handlebody, so the surface cut along them is a sphere
with `2 g` holes, and `U` is made of `S`, thickened discs along the curves and a ball.

See more: ozsvath-szabo-holomorphic-disks p.5
Convention: the curves are numbered and parametrised; for `g` disjoint curves on a surface of genus `g`, a connected complement says that they are linearly independent in the first homology, and the discs say that `U` arises by attaching two-handles along them and one three-handle. -/
structure IsAttachingCircles {M : Type*} [TopologicalSpace M] {g : ℕ} (U S : Set M)
    (γ : Fin g → Circle → M) : Prop where
  /-- The surface is part of the handlebody. -/
  surface_subset : S ⊆ U
  /-- The subset `U` is a handlebody of genus `g`, and `S` is its boundary surface. -/
  exists_homeomorph : ∃ e : U ≃ₜ handlebody g,
    ∀ x : U, (x : M) ∈ S ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g)
  /-- Every curve is a simple closed curve. -/
  isEmbedding : ∀ i, IsEmbedding (γ i)
  /-- The curves lie on the surface. -/
  range_subset : ∀ i, range (γ i) ⊆ S
  /-- Distinct curves are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))
  /-- Every curve bounds a disc embedded in the handlebody, which meets the surface exactly along
  its boundary circle. -/
  exists_disc : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ U ∧
    (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ S ↔ ‖(z : ℂ)‖ = 1) ∧
    ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ i u
  /-- The surface without the curves is connected. -/
  isConnected : IsConnected (S \ ⋃ i, range (γ i))

end Published3

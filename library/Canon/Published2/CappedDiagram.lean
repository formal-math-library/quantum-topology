import Canon.FloerAnalysis.Moves
import Canon.Sutured.Diagram

/-!
# Capping off a balanced diagram

The surface of a balanced diagram has a boundary. When every boundary circle is capped off by a disc
with a basepoint, the balanced diagram becomes a pointed Heegaard diagram. Conversely, a pointed
Heegaard diagram without small open discs about its basepoints is a balanced diagram.

## Main definitions

* `Published2.IsCapping α β α' β' w e`: the embedding `e` of a surface with circles `α` and `β` in a
  closed surface with circles `α'` and `β'` and basepoints `w` leaves out a closed disc about every
  basepoint, and nothing else.
* `Published2.IsCappedDiagram D P`: the balanced diagram `D` with capped boundary is the pointed
  diagram `P`.
-/

open Set Topology Metric
open scoped Manifold ContDiff

namespace Published2

/-- The embedding `e` shows that the closed surface `T` with circles `α'` and `β'` and basepoints
`w` is got by **capping off** the boundary of the surface `S` with circles `α` and `β`: a disc with
one basepoint is glued to every boundary circle. In other words, `S` with its circles is what is
left of `T` when a small open disc about every basepoint is removed. So `e` preserves orientation,
carries the circles `α` to `α'` and `β` to `β'`, and leaves out disjoint closed discs about the
basepoints, the *caps*.

See more: juhasz-holomorphic-discs-sutured p.19 ; juhasz-holomorphic-discs-sutured p.20
Convention: `S` is the surface with boundary without its boundary, so that the discs left out are closed; surfaces are oriented by complex structures, which `e` need not respect; circles are compared as sets of unparametrised circles. -/
structure IsCapping {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] {n d k : ℕ}
    (α β : Fin n → Circle → S) (α' β' : Fin d → Circle → T) (w : Fin k → T) (e : S → T) :
    Prop where
  /-- The capped surface is closed. -/
  compactSpace : CompactSpace T
  /-- The capped surface is connected. -/
  connectedSpace : ConnectedSpace T
  /-- The surface is an open part of the capped surface. -/
  isOpenEmbedding : IsOpenEmbedding e
  /-- The embedding is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e
  /-- The embedding preserves the orientation. -/
  isOrientationPreservingOn : FloerAnalysis.IsOrientationPreservingOn e univ
  /-- The first family of circles is kept. -/
  range_lower : (range fun i => range (e ∘ α i)) = range (range ∘ α')
  /-- The second family of circles is kept. -/
  range_upper : (range fun i => range (e ∘ β i)) = range (range ∘ β')
  /-- The rest of the capped surface consists of disjoint closed discs about the basepoints. -/
  exists_discs : ∃ c : Fin k → ℂ → T,
    (∀ m, Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c m) ∧ c m 0 = w m) ∧
      (Pairwise fun m m' => Disjoint (c m '' closedBall 0 1) (c m' '' closedBall 0 1)) ∧
      (range e)ᶜ = ⋃ m, c m '' closedBall 0 1

/-- The pointed Heegaard diagram `P` on a closed surface is obtained by **capping off the boundary
of the balanced diagram** `D` with a disc about every basepoint; so `D` is `P` without small open
discs about the basepoints.

See more: juhasz-holomorphic-discs-sutured p.19 -/
def IsCappedDiagram {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
    {γ : Sutured.SuturedManifold o} (D : Sutured.BalancedDiagram γ)
    (P : FloerAnalysis.PointedDiagram) : Prop :=
  ∃ e : D.Surface → P.Surface, IsCapping D.lower D.upper P.lower P.upper P.w e

end Published2

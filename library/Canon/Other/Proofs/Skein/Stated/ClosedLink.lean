import Canon.Other.Proofs.Skein.Interval
import Canon.Other.Proofs.Skein.Stated.Tangle

/-!
# Closed links as tangles

A framed link in `F × (0, 1)` whose components lie over the interior of the surface `F` is a
tangle without arcs. This relates the links of the Kauffman bracket skein algebra to the tangles
of the stated skein algebras.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein.Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- `α.IsClosedLinkOf L`: the tangle `α` is the framed link `L` of `F × (0, 1)` regarded as a
tangle. It has no arcs, and its loops are the components of `L`, in some numbering, carried into
`F × ℝ` by the inclusion of `(0, 1)` in `ℝ` and its differential.


-/
def IsClosedLinkOf (α : Tangle F)
    (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval)) : Prop :=
  α.numArcs = 0 ∧ ∃ e : Fin L.numComponents ≃ Fin α.numLoops, ∀ i t,
    α.loop (e i) t =
      tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel
        (Prod.map id Subtype.val : F × openUnitInterval → F × ℝ) (L.band i t)

end Canon.Skein.Tangle

end

import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph.Isotopy
import Canon.Other.Proofs.QuantumGroup.Unrolled.Typical
import Canon.Other.Proofs.QuantumInvariant.CGP.Presentation
import Canon.Other.Proofs.QuantumInvariant.KirbyColouredValue

/-!
# The renormalised 3-manifold invariant at `r = 2`

At `r = 2` the invariant `Z` of Blanchet, Costantino, Geer and Patureau-Mirand is defined for
every triple with a non-zero class: the degree one has a reduced Kirby colour, so every
presentation in which no meridian of the surgery link has degree zero computes it.

## Main definitions

* `ColouredTriple.ofClosed`: the triple of a manifold, no graph and a class.
* `ColouredTriple.IsRenormalizedTwo`: the invariant `Z₂`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo]

/-- The triple `(M, ∅, c)` of a closed oriented 3-manifold, the empty graph and a class of the
manifold.

-/
def ofClosed (N : ClosedOrientedManifold 3)
    (c : singularHomology 1 N.carrier →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ColouredTriple r where
  manifold := N
  graph := (ClosedEmbeddedRibbonGraph.empty (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) (𝓡 3) N.carrier).1
  isClosed := rfl
  omega := c.comp (singularHomologyMap 1 ⟨Subtype.val, continuous_subtype_val⟩)

/-- `z` is the value of the renormalised invariant `Z₂` on the compatible triple, computed from its
presentation by the diagram `D` of the link `L` with induced degrees `g`: either the link is
non-empty and no degree is zero in `ℂ / 2ℤ`, or it is empty and an edge of the graph has a
projective colour; and `z` is `1/2` times `i` to minus the signature times `F'` of the presentation,
component `j` having the reduced Kirby colour `d (a j + 1) / 2 • V (a j + 1)` for a lift `a j` of
its degree.


-/
def IsRenormalizedTwo (X : ColouredTriple 2) (D : SurgeryRibbonDiagram 2)
    (g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (L : SpatialFramedLink) (z : ℂ) :
    Prop :=
  X.IsCompatible ∧ D.Presents X g L ∧
    ((D.numSurgery ≠ 0 ∧ ∀ j, g j ≠ 0) ∨ (D.numSurgery = 0 ∧ X.HasProjectiveEdge)) ∧
    ∃ (a : Fin D.numSurgery → ℂ) (x : ℂ), (∀ j, QuotientAddGroup.mk (a j) = g j) ∧
      UnrolledWeightModule.IsProjectiveRenormalizedValue 2
        (D.colour fun j => UnrolledWeightModule.highestWeightModule 2 (a j + 1)) x ∧
      z = 1 / 2 * Complex.I ^ ((L.sigmaNeg : ℤ) - L.sigmaPos) *
        (∏ j, UnrolledWeightModule.modifiedDim 2 (a j + 1) / 2) * x

end ColouredTriple

end Canon

end

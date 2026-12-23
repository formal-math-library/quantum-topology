import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph
import Canon.Other.Proofs.Manifold.LoopHomology
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.QuantumGroup.Unrolled.WeightModule
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Compatible triples

A triple consists of a closed oriented 3-manifold, a ribbon graph in it coloured by weight modules
of unrolled quantum `sl₂` and a first cohomology class of the complement of the graph with values
in `ℂ / 2ℤ`. It is compatible when the class gives the meridian of every strand the degree of the
colour.

## Main definitions

* `Canon.ColouredTriple`, `Canon.ColouredTriple.IsCompatible`
* `Canon.ColouredTriple.IsDiffeomorphic`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon

/-- A triple `(M, T, ω)`: a closed oriented 3-manifold, a closed ribbon graph in it coloured by
weight modules, and a homomorphism from the first homology of the complement of the graph to
`ℂ / 2ℤ`.

-/
structure ColouredTriple (r : ℕ) [r.AtLeastTwo] where
  /-- The manifold. -/
  manifold : ClosedOrientedManifold 3
  /-- The ribbon graph. -/
  graph : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) manifold.carrier
  isClosed : graph.numEnds = 0
  /-- The cohomology class. -/
  omega : singularHomology 1 ↥graph.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo] (X : ColouredTriple r)

/-- The triple is compatible: the colour of every strand lies in the component whose degree is
the value of the class on a meridian of the strand.

-/
def IsCompatible : Prop :=
  ∀ (e : X.graph.Strand) (γ : C(Circle, ↥X.graph.imageᶜ)),
    IsMeridianLoop X.manifold.orientation X.graph.image (X.graph.curve e) (X.graph.domain e) γ →
      UnrolledWeightModule.weightDegree (X.omega (loopHomologyClass γ)) (X.graph.strandColour e)

/-- Some strand of the graph is coloured by a projective module. -/
def HasProjectiveEdge : Prop := ∃ e : X.graph.Strand, Projective (X.graph.strandColour e)

/-- Two triples are related by an orientation-preserving diffeomorphism that carries the one
graph to the other as coloured ribbon graphs and pulls the one class back to the other.
-/
def IsDiffeomorphic (Y : ColouredTriple r) : Prop :=
  ∃ h : Diffeomorph (𝓡 3) (𝓡 3) X.manifold.carrier Y.manifold.carrier ∞,
    IsOrientationPreserving X.manifold.orientation Y.manifold.orientation h ∧
      EmbeddedRibbonGraph.IsCarriedBy h X.graph Y.graph ∧
      ∃ f : C(↥X.graph.imageᶜ, ↥Y.graph.imageᶜ), (∀ p, (f p : Y.manifold.carrier) = h p) ∧
        ∀ z, Y.omega (singularHomologyMap 1 f z) = X.omega z

end ColouredTriple

end Canon

end

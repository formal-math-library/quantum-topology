import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentedExistence
import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.Surgery.FennRourkeMove
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# Kirby's theorem: proof
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- Surgery on a framed link gives a closed connected oriented manifold, and two framed links give
orientation-preservingly homeomorphic manifolds exactly when they are Kirby equivalent.

Route: a Kirby move is made of surgeries on unknots framed `±1`, as exchanges of arcs in tubes
about knots are trivial (`IsKirbyEquivalent.areOrientedHomeomorphic`). For the converse,
homeomorphic manifolds are diffeomorphic (`exists_diffeomorph_of_homeomorph`: two thickened graphs
of a fine complex, compressed level surfaces, extension over their sides). Every link is a layered
link of twists on a surface in space (`exists_isGoodWord_isIsotopicUnoriented`), so presents a
splitting of the manifold by a word of twists; two splittings are joined by moves and
stabilisations (`SplittingNode.eqvGen_isEdge`), and two words presenting one side give Kirby
equivalent links, as the graph of cut systems is simply connected (`CutVertex.isHomotopic`) and
its faces are identities of twists removed at the ends. Departures: Kirby's four-manifolds and the
presentation of mapping class groups are not used. -/
theorem kirby_theorem_proved (L L' : SpatialFramedLink) :
    (∃ M : ClosedOrientedManifold 3, L.IsSurgeryPresentation M.orientation) ∧
      (∀ M : ClosedOrientedManifold 3, L.IsSurgeryPresentation M.orientation →
        ConnectedSpace M.carrier) ∧
      ∀ M M' : ClosedOrientedManifold 3, L.IsSurgeryPresentation M.orientation →
        L'.IsSurgeryPresentation M'.orientation →
        (AreOrientedHomeomorphic M.orientation M'.orientation ↔ L.IsKirbyEquivalent L') :=
  ⟨L.exists_isSurgeryPresentation, fun _ h => h.connectedSpace,
    fun _ _ hM hM' => hM.areOrientedHomeomorphic_iff_isKirbyEquivalent hM'⟩

end Canon

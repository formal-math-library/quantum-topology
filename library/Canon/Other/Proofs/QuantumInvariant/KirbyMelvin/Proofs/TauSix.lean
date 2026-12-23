import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TauSix
import Canon.Other.Proofs.Manifold.Surgery.Presentation.Proofs.LickorishWallace
import Canon.Other.Proofs.Manifold.CupCube
import Canon.Other.Proofs.Manifold.HomologySphere
import Canon.Other.Proofs.Manifold.LinkingForm
import Canon.Other.Proofs.Manifold.Rokhlin
import Canon.Other.Proofs.QuantumInvariant.KirbyMelvin
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyMelvinNormalisation
import Mathlib.Algebra.Module.ZMod

/-!
# The invariant at a sixth root of unity of an integral homology sphere: proof
-/

noncomputable section

namespace Canon

/-- At every primitive sixth root of unity, with any primitive quarter root, `τ_ζ` of every
oriented integral homology sphere is `1`.

Route: the manifold is surgery on a framed link (`lickorish_wallace_proved`), with unimodular
linking matrix (`ClosedOrientedManifold.IsPresentedBy.isUnit_det`), and the link has a blackboard
diagram (`SpatialFramedLink.exists_representsFramed`). At `exp (-5πi/12)` the Kirby colour is a
combination of cables (`LinkDiagram.bracketEval_kirbyJones_six_eq_sum`); the brackets of cables
there are Gauss sums modulo three of shadings
(`UnorientedDiagram.Shading.bracketEval_kauffmanBracket_eq_sum_markedState`), which stand in for
the evaluation of the Jones polynomial at a sixth root by the homology modulo three of the double
branched cover. Departures from Kirby, Melvin and Zhang: the cables with an odd component cancel
in pairs by deleting two parallels of a component (`LinkDiagram.bracketEval_cable_bandLess`);
the others are computed as the Gauss sum of the linking matrix
(`LinkDiagram.bracketEval_cable_two_mul`, `sum_stdAddChar_of_isUnimodular`) and divided by those
of the curls; the other roots follow by Galois conjugation
(`bracketEval_eq_zero_of_isPrimitiveRoot`). No independence of the presentation is used: every
presentation gives `1`. -/
theorem wrt_six_eq_one_proved (M : ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere M.carrier) (z : ℂˣ) (hz : IsPrimitiveRoot (z : ℂ) 24) (x : ℂ) :
    M.IsWRTInvariant 6 z x ↔ x = 1 := by
  have := hM.connectedSpace
  obtain ⟨L, N, hN, hMN⟩ := lickorish_wallace_proved M
  exact ClosedOrientedManifold.isWRTInvariant_six_iff_eq_one hM ⟨L, N, hN, hMN.symm⟩ hz x

end Canon

end

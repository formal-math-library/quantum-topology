/-
The comparison of the quasitriangular trisection invariant with that of Crane and Yetter.
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.VertexLinks
import Canon.Trisection.Proofs.ChainMail.Assembly
import Canon.Trisection.Proofs.ChainMail.Model
import Canon.Trisection.Proofs.QuasitriangularChainMail
import Canon.Trisection.Statements

/-!
# The trisection invariant of a quasitriangular Hopf algebra: proof

It stands apart from the invariance theorem, so that each proof is checked over the modules that
it needs alone.

## Main results

* `Trisection.invariantValue_quasitriangularTriplet_eq_craneYetter_proved`
-/

open CategoryTheory
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Trisection

/-- **The trisection invariant of a quasitriangular Hopf algebra is that of Crane and Yetter**,
proved.

Route: as in the source, the corollary is read off two results, joined in
`HandleCalculus.invariantValue_quasitriangularTriplet_of_chainMail`.

The trisection invariant is the dichromatic one for the morphism of `R` out of the double
(`HandleCalculus.bracket_eq_of_node_of_trace_eq_one`); the factor between them is one by
`HandleCalculus.exists_quasitriangular_morphism`.  The invariant of Bärenz and Barrett is
`Dichromatic.existsUnique_isInvariant_proved`, and the balanced diagrams of Gay and Kirby are
`HandleCalculus.exists_balanced_diagram`.  In place of the surgery link that they read from a
diagram, a diagram gives a node of a Morse function whose level carries its curves
(`HandleCalculus.exists_node_of_isDiagramOf`), and the bracket is read on that level
(`HandleCalculus.exists_levelPresentation`).

The dichromatic invariant is that of Crane and Yetter times `(dim H) ^ (1 - χ)`.  The source quotes
this from Bärenz and Barrett; it is proved here for the value of one node
(`HandleCalculus.ChainMail.exists_hasNodeValue_of_levelModel`), like theirs by the chain mail of
Roberts.  A Morse function of a triangulation has a node whose level carries the tori of the
triangles (`HandleCalculus.ChainMail.exists_levelModel`), and surgery on rings round the tetrahedra
gives that level joined to the sphere
(`HandleCalculus.ChainMail.exists_levelModel_numberedPicture`).  The representations of the double
are modular (`HandleCalculus.ChainMail.isModularCategory_double`), so each ring cuts the strands
through it (`Canon.CraneYetter.sum_qdim_mul_eval_word`), and rings and strands together have the
value of Crane and Yetter (`HandleCalculus.ChainMail.pairSum_word`).  The 0-handles are not
cancelled but counted (`HandleCalculus.ChainMail.hasNodeValue_of_levelJoin`).

A semisimple algebra is involutive and cosemisimple by the theorems of Larson and Radford
(`Hopf.isInvolutory_of_isSemisimpleRing`, `HandleCalculus.isSemisimpleRing_dual`), and a smooth
manifold has a triangulation by that of Cairns and Whitehead
(`TriangulationB.exists_isOfClass_one`). -/
theorem invariantValue_quasitriangularTriplet_eq_craneYetter_proved {H : Type} [Ring H]
    [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H] (R : H ⊗[ℂ] H)
    (hR : Hopf.IsUniversalRMatrix ℂ R) :
    HandleCalculus.IsCosemisimple ℂ H ∧ Hopf.IsInvolutory ℂ H ∧
    IsSemisimpleRing (Hopf.quasitriangularTriplet hR).algA ∧
    IsSemisimpleRing (Hopf.quasitriangularTriplet hR).algB ∧
    IsSemisimpleRing (Hopf.quasitriangularTriplet hR).algC ∧
    Code.stabilising.bracket (Hopf.quasitriangularTriplet hR).pairAB
      (Hopf.quasitriangularTriplet hR).pairBC (Hopf.quasitriangularTriplet hR).pairCA =
        ((Module.finrank ℂ H : ℂ) ^ 2) ^ 3 ∧
    ∃ hv : Hopf.IsRibbonElement ℂ R (Hopf.drinfeldElement ℂ R),
      letI : BraidedCategory (Hopf.FDRep ℂ H) := (Hopf.FDRep.ribbonCategory hv).1.1
      let θ : 𝟭 (Hopf.FDRep ℂ H) ≅ 𝟭 (Hopf.FDRep ℂ H) := (Hopf.FDRep.ribbonCategory hv).1.2
      TensorCat.IsPremodular ℂ θ ∧
      (∀ V : Hopf.FDRep ℂ H, TensorCat.ribbonScalarDim ℂ θ V = (Module.finrank ℂ V.V : ℂ)) ∧
      ∀ X : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
        ConnectedSpace X.carrier →
        (∃ T : Diagram, T.k 0 = T.k 1 ∧ T.k 1 = T.k 2 ∧ IsDiagramOf T X) ∧
        (∃ K : TriangulationB X.carrier, K.IsOfClass (𝓡 4) 1) ∧
        ∀ T : Diagram, IsDiagramOf T X →
          (∃ D : Code T.genus, IsCode T D) ∧
          ∀ K : TriangulationB X.carrier, K.IsOfClass (𝓡 4) 1 →
            (∃ c : ℂ, CraneYetter.IsInvariantValue ℂ θ X.carrier X.orientation K c) ∧
            ∀ c : ℂ, CraneYetter.IsInvariantValue ℂ θ X.carrier X.orientation K c →
              (∀ D : Code T.genus, IsCode T D →
                (((Module.finrank ℂ H : ℂ) ^ 2) ^ T.genus)⁻¹ *
                  D.bracket (Hopf.quasitriangularTriplet hR).pairAB
                    (Hopf.quasitriangularTriplet hR).pairBC
                    (Hopf.quasitriangularTriplet hR).pairCA =
                  c * (Module.finrank ℂ H : ℂ) ^
                    (1 - AlgebraicTopology.eulerCharacteristic X.carrier)) ∧
              ∀ z : ℂ, IsInvariantValue (Hopf.quasitriangularTriplet hR).pairAB
                  (Hopf.quasitriangularTriplet hR).pairBC (Hopf.quasitriangularTriplet hR).pairCA
                  T z ↔
                z = c * (Module.finrank ℂ H : ℂ) ^
                  (1 - AlgebraicTopology.eulerCharacteristic X.carrier) :=
  HandleCalculus.invariantValue_quasitriangularTriplet_of_chainMail R hR
    fun φ hφ hu hv hK _ X _ _ T hT c hc =>
      HandleCalculus.ChainMail.exists_hasNodeValue_of_levelModel hR hu hv φ hφ hK X T
        (hT.isCombinatorialFourManifold finrank_euclideanSpace_fin)
        (fun oT hoT =>
          let ⟨f, N, Y, j, β, torus, e, hf, hN, _, hj, hmod, htan⟩ :=
            HandleCalculus.ChainMail.exists_levelModel T hT
              (hT.isCombinatorialFourManifold finrank_euclideanSpace_fin) oT hoT
          ⟨f, N, Y, j, β, torus, e, hf, hN, hj, hmod, htan⟩)
        c hc

end Trisection

end

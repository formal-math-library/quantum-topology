/-
The comparison with Crane and Yetter from the chain mail.
-/
import Canon.Lemmas.HandleCalculus.TripletDichromatic.RepRestrict
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariant
import Canon.Trisection.Dichromatic.Proofs.LevelSeam
import Canon.Trisection.Proofs.Move.Balanced
import Canon.Trisection.Proofs.QuasitriangularBracket
import Canon.Trisection.Proofs.QuasitriangularClauses

/-!
# The trisection invariant of a quasitriangular Hopf algebra from the chain mail

For the morphism of a universal R-matrix out of the double the bracket of a diagram is read on
the levels of its manifold, the dichromatic invariant exists and is the value of every node, and
the trace form is one at the image of the integral.  So one node with the value of Crane and Yetter
times `(dim H) ^ (1 - χ)` gives the comparison.

## Main results

* `HandleCalculus.invariantValue_quasitriangularTriplet_of_chainMail`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct
open Canon (SimpleClass IsMorseFunction)

namespace HandleCalculus

/-- **The comparison from the chain mail.**  If every triangulated manifold has a node of a Morse
function with the value of Crane and Yetter times `(dim H) ^ (1 - χ)` for the morphism of `R`,
`Trisection.invariantValue_quasitriangularTriplet_eq_craneYetter` holds. -/
theorem invariantValue_quasitriangularTriplet_of_chainMail {H : Type} [Ring H]
    [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H] (R : H ⊗[ℂ] H)
    (hR : Hopf.IsUniversalRMatrix ℂ R)
    (hchain : ∀ φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] H,
      (∀ (l : Module.Dual ℂ H) (h : H),
        φ (Hopf.DrinfeldDouble.dualInclusion ℂ H l * Hopf.DrinfeldDouble.inrBialgHom ℂ H h) =
          TensorProduct.lid ℂ H (l.rTensor H R) * h) →
      ∀ (hu : Hopf.IsRibbonElement ℂ R (Hopf.drinfeldElement ℂ R))
        (hv : Hopf.IsRibbonElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)
          (Hopf.drinfeldElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)))
        (hK : Hopf.IsPivotalElem ℂ (1 : H))
        [Fintype (SimpleClass (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)))],
        haveI := isSemisimpleRing_double (k := ℂ) (H := H)
        letI := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
        letI : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
          Hopf.FDRep.rigidCategory
        letI : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
          (Hopf.FDRep.ribbonCategory hv).1.1
        letI : BraidedCategory (Hopf.FDRep ℂ H) := (Hopf.FDRep.ribbonCategory hu).1.1
        letI : PivotalCategoryB (Hopf.FDRep ℂ H) := Hopf.FDRep.pivotalCategory hK
        letI := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
          (Hopf.FDRep.ribbonCategory hv).2
        haveI := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
        haveI := hasScalarEnd_fdRep_simple (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
        ∀ X : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
          ConnectedSpace X.carrier →
          ∀ T : TriangulationB X.carrier, T.IsOfClass (𝓡 4) 1 → ∀ c : ℂ,
            CraneYetter.IsInvariantValue ℂ (Hopf.FDRep.ribbonCategory hu).1.2 X.carrier
              X.orientation T c →
            ∃ (f : X.carrier → ℝ) (N : Cerf.Node X.carrier), IsMorseFunction (𝓡 4) f ∧
              Cerf.IsNodeOf f N ∧
              HasNodeValue (restrictWeight φ hK) (Dichromatic.kirbyDim ℂ (Hopf.FDRep ℂ H))
                (TensorCat.premodularDim ℂ (Hopf.FDRep.ribbonCategory hv).1.2 *
                  Dichromatic.transparentDim ℂ (Hopf.FDRep.ribbonCategory hv).1.2
                    (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] H)))
                N X.orientation (c * (Module.finrank ℂ H : ℂ) ^
                  (1 - AlgebraicTopology.eulerCharacteristic X.carrier))) :
    HandleCalculus.IsCosemisimple ℂ H ∧ Hopf.IsInvolutory ℂ H ∧
    IsSemisimpleRing (Hopf.quasitriangularTriplet hR).algA ∧
    IsSemisimpleRing (Hopf.quasitriangularTriplet hR).algB ∧
    IsSemisimpleRing (Hopf.quasitriangularTriplet hR).algC ∧
    Trisection.Code.stabilising.bracket (Hopf.quasitriangularTriplet hR).pairAB
      (Hopf.quasitriangularTriplet hR).pairBC (Hopf.quasitriangularTriplet hR).pairCA =
        ((Module.finrank ℂ H : ℂ) ^ 2) ^ 3 ∧
    ∃ hv : Hopf.IsRibbonElement ℂ R (Hopf.drinfeldElement ℂ R),
      letI : BraidedCategory (Hopf.FDRep ℂ H) := (Hopf.FDRep.ribbonCategory hv).1.1
      let θ : 𝟭 (Hopf.FDRep ℂ H) ≅ 𝟭 (Hopf.FDRep ℂ H) := (Hopf.FDRep.ribbonCategory hv).1.2
      TensorCat.IsPremodular ℂ θ ∧
      (∀ V : Hopf.FDRep ℂ H, TensorCat.ribbonScalarDim ℂ θ V = (Module.finrank ℂ V.V : ℂ)) ∧
      ∀ X : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
        ConnectedSpace X.carrier →
        (∃ T : Trisection.Diagram, T.k 0 = T.k 1 ∧ T.k 1 = T.k 2 ∧ Trisection.IsDiagramOf T X) ∧
        (∃ K : TriangulationB X.carrier, K.IsOfClass (𝓡 4) 1) ∧
        ∀ T : Trisection.Diagram, Trisection.IsDiagramOf T X →
          (∃ D : Trisection.Code T.genus, Trisection.IsCode T D) ∧
          ∀ K : TriangulationB X.carrier, K.IsOfClass (𝓡 4) 1 →
            (∃ c : ℂ, CraneYetter.IsInvariantValue ℂ θ X.carrier X.orientation K c) ∧
            ∀ c : ℂ, CraneYetter.IsInvariantValue ℂ θ X.carrier X.orientation K c →
              (∀ D : Trisection.Code T.genus, Trisection.IsCode T D →
                (((Module.finrank ℂ H : ℂ) ^ 2) ^ T.genus)⁻¹ *
                  D.bracket (Hopf.quasitriangularTriplet hR).pairAB
                    (Hopf.quasitriangularTriplet hR).pairBC
                    (Hopf.quasitriangularTriplet hR).pairCA =
                  c * (Module.finrank ℂ H : ℂ) ^
                    (1 - AlgebraicTopology.eulerCharacteristic X.carrier)) ∧
              ∀ z : ℂ, Trisection.IsInvariantValue (Hopf.quasitriangularTriplet hR).pairAB
                  (Hopf.quasitriangularTriplet hR).pairBC (Hopf.quasitriangularTriplet hR).pairCA
                  T z ↔
                z = c * (Module.finrank ℂ H : ℂ) ^
                  (1 - AlgebraicTopology.eulerCharacteristic X.carrier) := by
  refine invariantValue_quasitriangularTriplet_of_bracket R hR
    (fun X _ _ => exists_balanced_diagram X)
    fun φ hφ hu X hXc hXn T hT D hD K hK c hc => ?_
  obtain ⟨φ', hφ', htr⟩ := exists_quasitriangular_morphism R hR
  obtain ⟨e, ⟨hl, hr, hε⟩, -⟩ := existsUnique_integral ℂ H
  have hm := htr e hl hr hε
  rw [hφ'] at hm
  have := isSemisimpleRing_double (k := ℂ) (H := H)
  have hv := isRibbonElement_drinfeldElement_of_isSemisimpleRing
    (Hopf.DrinfeldDouble.isUniversalRMatrix_rMatrix ℂ H)
  have hP : Hopf.IsPivotalElem ℂ (1 : H) := isPivotalElem_one_of_isSemisimpleRing
  have := isSemisimpleRing_double (k := ℂ) (H := H)
  let := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  let : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
  let : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
    (Hopf.FDRep.ribbonCategory hv).1.1
  let : PivotalCategoryB (Hopf.FDRep ℂ H) := Hopf.FDRep.pivotalCategory hP
  let := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
    (Hopf.FDRep.ribbonCategory hv).2
  have := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  have := hasScalarEnd_fdRep_simple (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  have := isFusionCategory_fdRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  have := Canon.IsMultifusionCategory.finite_simpleClass
    (k := ℂ) (C := Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H))
  let : Fintype (SimpleClass (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H))) := Fintype.ofFinite _
  have : TensorCat.IsSphericalFusion ℂ (Hopf.FDRep ℂ H) := isSphericalFusion_fdRep hP
  obtain ⟨_, _⟩ := restrict_additive_linear (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] H)
  have := hXc
  have := hXn
  obtain ⟨z, hz⟩ := ((Dichromatic.existsUnique_isInvariant_proved
    (Hopf.FDRep.ribbonCategory hv).1.2 (isPremodular_ribbonTwist hv)
    (fun Y _ hY => twist_eq_id_of_mugerCenter_double hv hY)
    (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] H))
    (isPivotalFunctor_restrict_twistPivotal φ hv hP)).2.2.2 X.carrier X.orientation).1.exists
  exact bracket_eq_of_node_of_trace_eq_one φ hv hP hl hε (by rw [hφ]; exact hm) hT
    (exists_levelPresentation φ hv hP hD) ⟨z, hz⟩ (hchain φ hφ hu hv hP X hXc hXn K hK c hc)

end HandleCalculus

end

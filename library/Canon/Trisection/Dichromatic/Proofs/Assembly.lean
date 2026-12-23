/-
The bracket of a diagram as a multiple of the dichromatic invariant.
-/
import Canon.Lemmas.HandleCalculus.TripletDichromatic.RepRestrict
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariant
import Canon.Trisection.Dichromatic.Proofs.Bracket
import Canon.Trisection.Dichromatic.Proofs.Clauses
import Canon.Trisection.Dichromatic.Proofs.LevelSeam
import Canon.Trisection.Dichromatic.Proofs.NodeInvariant

/-!
# The bracket of a dichromatic triplet as a multiple of the dichromatic invariant

The dichromatic invariant of a manifold exists and is the value of each of its nodes, and the
bracket of a diagram is read on the levels of those nodes.  So the bracket is a fixed multiple of
the invariant.

## Main results

* `HandleCalculus.bracket_eq_mul_of_isInvariant`
* `HandleCalculus.exists_isInvariant_restrict`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct
open Canon (SimpleClass)

namespace HandleCalculus

variable {H K : Type} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
  [Ring K] [HopfAlgebra ℂ K] [FiniteDimensional ℂ K] [IsSemisimpleRing K]

/-- The representations of the double have finitely many simple classes. -/
theorem finite_simpleClass_double :
    Finite (SimpleClass (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H))) := by
  have := isSemisimpleRing_double (k := ℂ) (H := H)
  have hv := isRibbonElement_drinfeldElement_of_isSemisimpleRing
    (Hopf.DrinfeldDouble.isUniversalRMatrix_rMatrix ℂ H)
  let := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  let : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
  let : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
    (Hopf.FDRep.ribbonCategory hv).1.1
  have := isFusionCategory_fdRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  exact Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ)
    (C := Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H))

/-- The bracket of a code of a diagram is `(dim H) ^ (g + k₀) * (dim K) ^ (g - k₀) * m ^ k₀` times
every value of the dichromatic invariant of the manifold. -/
theorem bracket_eq_mul_of_isInvariant (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] K)
    (hv : Hopf.IsRibbonElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)
      (Hopf.drinfeldElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)))
    (hK : Hopf.IsPivotalElem ℂ (1 : K)) {e : H} (hl : Hopf.IsLeftIntegral ℂ e)
    (hε : Coalgebra.counit (R := ℂ) e = 1) {X : Manifold.OrientedManifold.{0} (𝓡 4)}
    (hc : CompactSpace X.carrier) :
    letI : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
      (Hopf.FDRep.ribbonCategory hv).1.1
    letI : PivotalCategoryB (Hopf.FDRep ℂ K) := Hopf.FDRep.pivotalCategory hK
    ∀ (T : Trisection.Diagram) (C : Trisection.Code T.genus) (z : ℂ),
      Trisection.IsDiagramOf T X → Trisection.IsCode T C →
      Dichromatic.IsInvariant ℂ (Hopf.FDRep.ribbonCategory hv).1.2
        (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K)) X.carrier X.orientation z →
      C.bracket (Hopf.doubleTriplet φ).pairAB (Hopf.doubleTriplet φ).pairBC
          (Hopf.doubleTriplet φ).pairCA =
        (Module.finrank ℂ H : ℂ) ^ (T.genus + T.k 0) *
          (Module.finrank ℂ K : ℂ) ^ (T.genus - T.k 0) *
            LinearMap.trace ℂ K (LinearMap.mulLeft ℂ ((Module.finrank ℂ H : ℂ)⁻¹ •
              φ (Hopf.DrinfeldDouble.dualInclusion ℂ H
                  (LinearMap.trace ℂ H ∘ₗ LinearMap.mul ℂ H) *
                Hopf.DrinfeldDouble.inrBialgHom ℂ H e))) ^ T.k 0 * z := by
  intro T C z hT hC hz
  have := finite_simpleClass_double (H := H)
  let : Fintype (SimpleClass (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H))) := Fintype.ofFinite _
  exact bracket_eq_mul_of_nodeValue φ hv hK hl hε hT (exists_levelPresentation φ hv hK hC)
    (hasNodeValue_restrictWeight_of_isInvariant φ hv hK hc hz)

/-- The dichromatic invariant of the restriction along `φ` exists. -/
theorem exists_isInvariant_restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] K)
    (hv : Hopf.IsRibbonElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)
      (Hopf.drinfeldElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)))
    (hK : Hopf.IsPivotalElem ℂ (1 : K)) (X : Manifold.OrientedManifold.{0} (𝓡 4))
    [CompactSpace X.carrier] [ConnectedSpace X.carrier] :
    letI : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
      (Hopf.FDRep.ribbonCategory hv).1.1
    letI : PivotalCategoryB (Hopf.FDRep ℂ K) := Hopf.FDRep.pivotalCategory hK
    ∃ z : ℂ, Dichromatic.IsInvariant ℂ (Hopf.FDRep.ribbonCategory hv).1.2
      (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K)) X.carrier X.orientation z := by
  let : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
    (Hopf.FDRep.ribbonCategory hv).1.1
  let : PivotalCategoryB (Hopf.FDRep ℂ K) := Hopf.FDRep.pivotalCategory hK
  have := isSemisimpleRing_double (k := ℂ) (H := H)
  have : TensorCat.IsSphericalFusion ℂ (Hopf.FDRep ℂ K) := isSphericalFusion_fdRep hK
  obtain ⟨_, _⟩ := restrict_additive_linear (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K)
  exact ((Dichromatic.existsUnique_isInvariant_proved
    (Hopf.FDRep.ribbonCategory hv).1.2 (isPremodular_ribbonTwist hv)
    (fun Y _ hY => twist_eq_id_of_mugerCenter_double hv hY)
    (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K))
    (isPivotalFunctor_restrict_twistPivotal φ hv hK)).2.2.2 X.carrier X.orientation).1.exists

end HandleCalculus

end

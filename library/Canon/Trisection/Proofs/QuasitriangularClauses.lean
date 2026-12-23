/-
The clauses of the comparison with the Crane–Yetter invariant besides the brackets.
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.ExistsTriangulation
import Canon.HandleCalculus.Cosemisimple
import Canon.Lemmas.HandleCalculus.CCC.AlgebraQuasitriangular
import Canon.Lemmas.HandleCalculus.Cosemisimple
import Canon.Lemmas.HandleCalculus.Dichromatic.Dimensions
import Canon.Lemmas.HandleCalculus.TripletDichromatic.RepRibbon
import Canon.Lemmas.HandleCalculus.Triplets.DoubleMorphisms
import Canon.Lemmas.Hopf.FDRepModular
import Canon.Lemmas.Triangulation.FundamentalOrientation
import Canon.Lemmas.Triangulation.TopSimplices
import Canon.TensorCat.Simples
import Canon.Trisection.Dichromatic.Proofs.Clauses
import Canon.Trisection.Proofs.Loose.Code
import Canon.Trisection.Statements

/-!
# The comparison with the Crane–Yetter invariant from the brackets

A triangulation of class `C¹` of a closed oriented four-manifold has a value of the
Crane–Yetter invariant, and the invariant of the triplet of a universal R-matrix of `H` of a diagram
is that value times `(dim H) ^ (1 - χ)` once the bracket is `(dim H) ^ (2 g)` times this number.

## Main results

* `HandleCalculus.exists_craneYetterInvariantValue`: the values exist.
* `HandleCalculus.invariantValue_quasitriangularTriplet_of_bracket`: the comparison.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorCat
open scoped Manifold ContDiff TensorProduct

namespace HandleCalculus

/-- A triangulation of class `C¹` of a closed oriented four-manifold has a value of the
Crane–Yetter invariant of a premodular category. -/
theorem exists_craneYetterInvariantValue {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ)
    {X : Manifold.OrientedManifold.{0} (𝓡 4)}
    {T : TriangulationB X.carrier} (hT : T.IsOfClass (𝓡 4) 1) :
    ∃ z, CraneYetter.IsInvariantValue k θ X.carrier X.orientation T z := by
  classical
  have := hθ.1
  have : IsLocallyFinite k C := inferInstance
  obtain ⟨oT, hoT⟩ := hT.exists_orientation_isFundamental X.orientation (d := 3)
    finrank_euclideanSpace_fin
  have hd : premodularDim k θ ≠ 0 := premodularDim_ne_zero k hθ
  rw [premodularDim, if_pos hθ, premodularDimAux] at hd
  have := IsLocallyFinite.toAbelian k C
  have : ∀ Y Z : C, Module.Finite k (Y ⟶ Z) := fun Y Z => IsLocallyFinite.finite_hom (k := k) Y Z
  exact ⟨_, fun a => a.out, fun l τ => Module.finBasisOfFinrankEq k _ rfl, oT, hθ,
    fun a => ⟨inferInstance, a.mk_out⟩, fun a => finrank_endomorphism_simple_eq_one k a.out, hd,
    oT.isFundamentalCycle_singularChain_iff.2 hoT, rfl⟩

/-- **The comparison from the brackets.**  If for every diagram of a manifold, every code of it
and every value of the Crane–Yetter invariant the bracket of the code in the triplet of the
morphism of `R` out of the double is `(dim H) ^ (2 g)` times the value times `(dim H) ^ (1 - χ)`,
then `Trisection.invariantValue_quasitriangularTriplet_eq_craneYetter` holds, given balanced
diagrams. -/
theorem invariantValue_quasitriangularTriplet_of_bracket {H : Type} [Ring H]
    [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H] (R : H ⊗[ℂ] H)
    (hR : Hopf.IsUniversalRMatrix ℂ R)
    (hdiag : ∀ X : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
      ConnectedSpace X.carrier →
        ∃ T : Trisection.Diagram, T.k 0 = T.k 1 ∧ T.k 1 = T.k 2 ∧ Trisection.IsDiagramOf T X)
    (hbr : ∀ φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] H,
      (∀ (l : Module.Dual ℂ H) (h : H),
        φ (Hopf.DrinfeldDouble.dualInclusion ℂ H l * Hopf.DrinfeldDouble.inrBialgHom ℂ H h) =
          TensorProduct.lid ℂ H (l.rTensor H R) * h) →
      ∀ hv : Hopf.IsRibbonElement ℂ R (Hopf.drinfeldElement ℂ R),
        letI : BraidedCategory (Hopf.FDRep ℂ H) := (Hopf.FDRep.ribbonCategory hv).1.1
        ∀ X : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
          ConnectedSpace X.carrier → ∀ T : Trisection.Diagram, Trisection.IsDiagramOf T X →
          ∀ D : Trisection.Code T.genus, Trisection.IsCode T D →
          ∀ K : TriangulationB X.carrier, K.IsOfClass (𝓡 4) 1 → ∀ c : ℂ,
            CraneYetter.IsInvariantValue ℂ (Hopf.FDRep.ribbonCategory hv).1.2 X.carrier
              X.orientation K c →
            D.bracket (Hopf.doubleTriplet φ).pairAB (Hopf.doubleTriplet φ).pairBC
                (Hopf.doubleTriplet φ).pairCA =
              (Module.finrank ℂ H : ℂ) ^ (2 * T.genus) * (c * (Module.finrank ℂ H : ℂ) ^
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
  obtain ⟨hA, hB, hC⟩ := isSemisimpleRing_quasitriangularTriplet hR
  have hv := isRibbonElement_drinfeldElement_of_isSemisimpleRing hR
  obtain ⟨φ, hφ, htr⟩ := exists_quasitriangular_morphism R hR
  obtain ⟨e, hl, hr, hε⟩ :=
    Hopf.exists_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom ℂ H)
  replace hl : Hopf.IsLeftIntegral ℂ e := hl
  replace hr : Hopf.IsRightIntegral ℂ e := fun a => hr a
  replace hε : Coalgebra.counit (R := ℂ) e = 1 := hε
  obtain ⟨hAB, hBC, hCA⟩ := quasitriangularTriplet_pairings hR φ hφ
  rw [← hAB, ← hBC, ← hCA]
  refine ⟨Coalg.isSemisimpleRing_dual_iff.1 (isSemisimpleRing_dual ℂ H),
    Hopf.isInvolutory_of_isSemisimpleRing ℂ H, hA, hB, hC, ?_, hv, ?_⟩
  · exact (stabilising_bracket_doubleTriplet φ hl hr hε).trans (by rw [htr e hl hr hε]; ring)
  let : BraidedCategory (Hopf.FDRep ℂ H) := (Hopf.FDRep.ribbonCategory hv).1.1
  refine ⟨isPremodular_ribbonTwist hv, Hopf.FDRep.ribbonScalarDim_eq_finrank hv,
    fun X hXc hXn => ⟨hdiag X hXc hXn, TriangulationB.exists_isOfClass_one, fun T hT => ?_⟩⟩
  have hm : LinearMap.trace ℂ H (LinearMap.mulLeft ℂ ((Module.finrank ℂ H : ℂ)⁻¹ •
      φ (Hopf.DrinfeldDouble.dualInclusion ℂ H (LinearMap.trace ℂ H ∘ₗ LinearMap.mul ℂ H) *
        Hopf.DrinfeldDouble.inrBialgHom ℂ H e))) = ((1 : ℕ) : ℂ) := by
    rw [htr e hl hr hε, Nat.cast_one]
  have hj : T.genus ≤ T.genus := le_rfl
  refine ⟨exists_isCode T, fun K hK =>
    ⟨exists_craneYetterInvariantValue (isPremodular_ribbonTwist hv) hK, fun c hc =>
      ⟨fun D hD => ?_, fun z => ?_⟩⟩⟩
  · refine (congrArg ((((Module.finrank ℂ H : ℂ) ^ 2) ^ T.genus)⁻¹ * ·)
      (hbr φ hφ hv X hXc hXn T hT D hD K hK c hc)).trans ?_
    rw [← pow_mul]
    exact inv_mul_cancel_left₀ (pow_ne_zero _ (finrank_ne_zero ℂ H)) _
  have hval : ∀ w : ℂ, Trisection.IsInvariantValue (Hopf.doubleTriplet φ).pairAB
      (Hopf.doubleTriplet φ).pairBC (Hopf.doubleTriplet φ).pairCA T w →
        w = c * (Module.finrank ℂ H : ℂ) ^
          (1 - AlgebraicTopology.eulerCharacteristic X.carrier) := fun w hw => by
    rw [invariantValue_eq_of_bracket φ hl hr hε one_pos hm T hj
      (z' := c * (Module.finrank ℂ H : ℂ) ^
        (1 - AlgebraicTopology.eulerCharacteristic X.carrier)) (fun D hD =>
      (hbr φ hφ hv X hXc hXn T hT D hD K hK c hc).trans (by
        rw [Nat.sub_self, pow_zero, mul_one, Nat.cast_one, one_pow, mul_one, two_mul])) hw,
      Nat.cast_one, mul_one, div_self (finrank_cast_pos H).ne', Real.one_rpow,
      Complex.ofReal_one, one_mul]
  refine ⟨hval z, fun hz => ?_⟩
  obtain ⟨D, hD⟩ := exists_isCode T
  have hw := (isInvariantValue_doubleTriplet_iff φ hl hr hε one_pos hm T hj _).2 ⟨D, hD, rfl⟩
  rwa [hz, ← hval _ hw]

end HandleCalculus

end

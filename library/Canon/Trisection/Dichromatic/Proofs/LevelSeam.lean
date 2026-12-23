/-
The bracket of a diagram read on a presentation of its level.
-/
import Canon.Lemmas.HandleCalculus.CCC.AlgebraQuasitriangular
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Presented
import Canon.Trisection.Dichromatic.Proofs.LevelValue
import Canon.Trisection.Proofs.Evaluation.PlumbedValue
import Canon.Trisection.Proofs.GenusBound
import Canon.Trisection.Proofs.LevelReading
import Canon.Trisection.Proofs.Loose.RegularInput
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The bracket on a presentation of the level

On a standard surface of genus `G` the value of the curves of a diagram of genus `g` with `k₀`
handles in its first piece is `(dim H) ^ (G - g)` times the bracket, and `(dim H) ^ (G - k₀)` times
the sum over the colours of a surgery link of the level with zero linking matrix beside them.  So
the bracket is `(dim H) ^ (g - k₀)` times the value of a presentation of the level.

## Main results

* `HandleCalculus.pairAB_regularElement`: the pairing of the two regular elements is `dim H`.
* `HandleCalculus.exists_levelPresentation_of_standardValue`: the presentation.
* `HandleCalculus.exists_levelPresentation`: the seam, for every level configuration.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open Canon (SimpleClass SpatialFramedLink ClosedOrientedManifold)

namespace HandleCalculus

universe w v u

/-- A link with zero linking matrix is divided by nothing. -/
theorem pairValue_eq_pairSum {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
    [Canon.RibbonCategory C] [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]
    [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep] {F : SpatialFramedLink}
    (h : F.linkingMatrix = 0) (L : SpatialFramedLink)
    (W : Fin L.numComponents → SimpleClass C → k) : pairValue k F L W = pairSum k F L W := by
  have hσ := sigmaPos_add_sigmaNeg_eq_zero h
  rw [pairValue, Canon.RibbonValue.surgeryFactor, (Nat.add_eq_zero_iff.1 hσ).1,
    (Nat.add_eq_zero_iff.1 hσ).2, pow_zero, pow_zero, mul_one, div_one]

variable {H K : Type} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
  [Ring K] [HopfAlgebra ℂ K] [FiniteDimensional ℂ K] [IsSemisimpleRing K]

omit [IsSemisimpleRing K] in
/-- The pairing of the regular elements of the first two algebras is the dimension of `H`. -/
theorem pairAB_regularElement (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] K) {e : H}
    (hr : Hopf.IsRightIntegral ℂ e) (hε : Coalgebra.counit (R := ℂ) e = 1) :
    (Hopf.doubleTriplet φ).pairAB (Hopf.regularElement ℂ (Hopf.doubleTriplet φ).algA)
        (Hopf.regularElement ℂ (Hopf.doubleTriplet φ).algB) = (Module.finrank ℂ H : ℂ) := by
  change Hopf.evalPairing (k := ℂ) (H := H) (Hopf.regularElement ℂ _)
    (Hopf.regularElement ℂ _) = _
  rw [regularElement_opCop_dual, regularElement_cop (Hopf.isInvolutory_of_isSemisimpleRing ℂ H)
    hr hε]
  show (LinearMap.trace ℂ H ∘ₗ LinearMap.mul ℂ H) ((Module.finrank ℂ H : ℂ) • e) = _
  rw [map_smul, mulTrace_integral hr hε, smul_eq_mul, mul_one]

/-- The regular elements are an input of the value of the triplet of `φ`. -/
theorem isBracketInput_doubleTriplet (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] K) :
    IsBracketInput (Hopf.doubleTriplet φ).pairAB (Hopf.doubleTriplet φ).pairBC
      (Hopf.doubleTriplet φ).pairCA (Hopf.regularElement ℂ (Hopf.doubleTriplet φ).algA)
      (Hopf.regularElement ℂ (Hopf.doubleTriplet φ).algB)
      (Hopf.regularElement ℂ (Hopf.doubleTriplet φ).algC) := by
  have : IsSemisimpleRing (Hopf.doubleTriplet φ).algA := isSemisimpleRing_opCop_dual ℂ H
  have : IsSemisimpleRing (Hopf.doubleTriplet φ).algB := isSemisimpleRing_cop ℂ H
  have : IsSemisimpleRing (Hopf.doubleTriplet φ).algC := isSemisimpleRing_dual ℂ K
  exact isBracketInput_regularElement (Hopf.doubleTriplet φ).isTriplet

variable (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] K)
  (hv : Hopf.IsRibbonElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)
    (Hopf.drinfeldElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)))
  (hK : Hopf.IsPivotalElem ℂ (1 : K))

omit [FiniteDimensional ℂ K] [IsSemisimpleRing K] in
/-- **The presentation of the level.**  A surgery link of the level with `k₀` components and zero
linking matrix, whose loops pass their values to the level, gives the bracket once its sum over
colours has the value of the curves on a standard surface. -/
theorem exists_levelPresentation_of_standardValue
    [Fintype (SimpleClass (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)))] :
    haveI := isSemisimpleRing_double (k := ℂ) (H := H)
    letI := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    letI : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
    letI : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
      (Hopf.FDRep.ribbonCategory hv).1.1
    letI : PivotalCategoryB (Hopf.FDRep ℂ K) := Hopf.FDRep.pivotalCategory hK
    letI := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
      (Hopf.FDRep.ribbonCategory hv).2
    haveI := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    haveI := hasScalarEnd_fdRep_simple (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    ∀ {T : Trisection.Diagram} {Y : ClosedOrientedManifold 3}
      {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y.carrier} {G : ℕ} {b : ℂ}
      {F L : SpatialFramedLink} {e : Fin T.genus ≃ Fin L.numComponents}
      {B : Fin T.genus → ℝ → TangentBundle (𝓡 3) Y.carrier},
      T.genus ≤ G → T.k 0 ≤ T.genus → IsPairPresentation Y B F L e → F.linkingMatrix = 0 →
      F.numComponents = T.k 0 →
      HasPairValue Y (kappaBand c) (fun _ => restrictWeight φ hK)
        (pairValue ℂ F L fun _ => restrictWeight φ hK) →
      (Module.finrank ℂ H : ℂ) ^ (G - T.k 0) * pairSum ℂ F L (fun _ => restrictWeight φ hK) =
        (Module.finrank ℂ H : ℂ) ^ (G - T.genus) * b →
      ∃ (F' L' : SpatialFramedLink) (p : Fin T.genus ≃ Fin L'.numComponents),
        IsPairPresentation Y (kappaBand c) F' L' p ∧ oneHandleCount F' = T.k 0 ∧
          b = (Module.finrank ℂ H : ℂ) ^ (T.genus - T.k 0) *
            pairValue ℂ F' L' (fun _ => restrictWeight φ hK) := by
  have := isSemisimpleRing_double (k := ℂ) (H := H)
  let := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  let : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
  let : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
    (Hopf.FDRep.ribbonCategory hv).1.1
  let : PivotalCategoryB (Hopf.FDRep ℂ K) := Hopf.FDRep.pivotalCategory hK
  let := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
    (Hopf.FDRep.ribbonCategory hv).2
  have := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  have := hasScalarEnd_fdRep_simple (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  intro T Y c G b F L e B hG hk hP hlk hcount hval hstd
  obtain ⟨F', L', p, hP', hz⟩ := hval
  have hσ := sigmaPos_add_sigmaNeg_eq_zero hlk
  refine ⟨F', L', p, hP', ?_, ?_⟩
  · rw [oneHandleCount_eq_of_isPairPresentation hP' hP, oneHandleCount, hσ, Nat.sub_zero, hcount]
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hG
    rw [← hz, pairValue_eq_pairSum hlk]
    refine mul_left_cancel₀ (pow_ne_zero (T.genus + a - T.genus) (finrank_ne_zero ℂ H)) ?_
    rw [← hstd, ← mul_assoc, ← pow_add, show T.genus + a - T.k 0 =
      T.genus + a - T.genus + (T.genus - T.k 0) by omega]

/-- **The seam.**  The bracket of a code of a level configuration is `(dim H) ^ (g - k₀)` times the
value of a presentation of the level with the curves of the third colour. -/
theorem exists_levelPresentation
    [Fintype (SimpleClass (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)))] :
    haveI := isSemisimpleRing_double (k := ℂ) (H := H)
    letI := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    letI : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
    letI : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
      (Hopf.FDRep.ribbonCategory hv).1.1
    letI : PivotalCategoryB (Hopf.FDRep ℂ K) := Hopf.FDRep.pivotalCategory hK
    letI := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
      (Hopf.FDRep.ribbonCategory hv).2
    haveI := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    haveI := hasScalarEnd_fdRep_simple (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    ∀ {T : Trisection.Diagram} {D : Trisection.Code T.genus}, Trisection.IsCode T D →
      ∀ (Y : ClosedOrientedManifold 3)
        (c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y.carrier) (S : Fin 2 → Set Y.carrier),
        IsLevelConfiguration T Y c S → ∃ (F L : SpatialFramedLink)
          (e : Fin T.genus ≃ Fin L.numComponents),
          IsPairPresentation Y (kappaBand c) F L e ∧ oneHandleCount F = T.k 0 ∧
            D.bracket (Hopf.doubleTriplet φ).pairAB (Hopf.doubleTriplet φ).pairBC
                (Hopf.doubleTriplet φ).pairCA =
              (Module.finrank ℂ H : ℂ) ^ (T.genus - T.k 0) *
                pairValue ℂ F L (fun _ => restrictWeight φ hK) := by
  have := isSemisimpleRing_double (k := ℂ) (H := H)
  let := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  let : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
  let : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
    (Hopf.FDRep.ribbonCategory hv).1.1
  let : PivotalCategoryB (Hopf.FDRep ℂ K) := Hopf.FDRep.pivotalCategory hK
  let := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
    (Hopf.FDRep.ribbonCategory hv).2
  have := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  have := hasScalarEnd_fdRep_simple (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  intro T D hD Y c S hcfg
  have : ConnectedSpace Y.carrier :=
    let ⟨α⟩ := hcfg.nonempty_diffeomorph
    α.symm.surjective.connectedSpace α.symm.continuous
  obtain ⟨e, ⟨-, hr, hε⟩, -⟩ := existsUnique_integral ℂ H
  have hb := isBracketInput_doubleTriplet φ
  obtain ⟨p, hp, P₀, M, F, place, hR, F', L, e', hKF, eK, eF, hiso, ⟨E, hP⟩, hW, hval⟩ :=
    hcfg.exists_levelReading (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) hb
      (colourFactor_regularElement_ne_zero hb.involutoryA hb.involutoryB hb.involutoryC 0)
      (colourFactor_regularElement_ne_zero hb.involutoryA hb.involutoryB hb.involutoryC 1) hD
  have hlk := hR.isPlumbed.linkingMatrix_eq_zero dottedHandle (Fin.natAdd_injective _ _) hKF eK eF
    hiso
  refine exists_levelPresentation_of_standardValue φ hv hK hp (k_le_genus T 0) hP hlk
    (Fin.equiv_iff_eq.1 ⟨eF⟩) (hW fun _ => restrictWeight φ hK) ?_
  rw [pairAB_regularElement φ hr hε] at hval
  rw [Nat.add_sub_cancel_left]
  exact (hR.value_eq_pow_mul_pairSum hv φ hK hKF eK eF hiso).symm.trans hval

end HandleCalculus

end

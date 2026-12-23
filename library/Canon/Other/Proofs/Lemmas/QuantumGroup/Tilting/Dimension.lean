import Canon.Other.Proofs.Category.DualClosed
import Canon.Other.Proofs.HopfAlgebra.NegligibleModule
import Canon.Other.Proofs.Lemmas.Category.FGModuleCat.Pivotal
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Closure
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Existence
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Semisimplification
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOneSpherical
import Canon.Other.Proofs.QuantumGroup.PivotalElement
import Canon.Other.Proofs.QuantumGroup.TiltingCategory

/-!
# Dimensions of tilting modules

For the pivotal structure of `K_{2ρ}` the dimension of a tilting module in the category of tilting
modules is its quantum dimension, so it vanishes for negligible modules and is non-zero where the
quantum dimension is.

## Main statements

* `Canon.LusztigSpecialisation.catDim_eq_quantumDim_smul`
* `Canon.LusztigSpecialisation.catDim_eq_zero_iff_trace`
* `Canon.LusztigSpecialisation.catDim_eq_zero_of_isNegligibleModule`
* `Canon.LusztigSpecialisation.catDim_eq_zero_of_isMaximalWeight`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.LusztigSpecialisation

universe u v

variable {I : Type v} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}
  [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)]

/-- The dimension of a tilting module is its quantum dimension. -/
theorem catDim_eq_quantumDim_smul (hD : D.IsFiniteType) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    letI := DualClosed.pivotalCategory (tiltingModules D ζ)
    ∀ T : (tiltingModules D ζ).FullSubcategory, catDim T =
      quantumDim T.obj (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) • 𝟙 _ := by
  have hg := isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD
  let := FinDimModule.pivotalCategory hg
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  let := DualClosed.pivotalCategory (tiltingModules D ζ)
  intro T
  rw [← catTrace_id T]
  refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
    (LinearMap.ext_ring ?_)))
  refine (FGModuleCatPivotal.catTrace_eq_trace k T.obj.toFGModuleCat
    ((𝟙 T : T ⟶ T).hom.hom ≫ FGModuleCat.ofHom (T.obj.action (pivotalElement D ζ)))).trans ?_
  exact (mul_one _).symm

/-- The dimension of a tilting module vanishes exactly when the trace of `K_{2ρ}` on it does. -/
theorem catDim_eq_zero_iff_trace (hD : D.IsFiniteType)
    (T : (tiltingModules D ζ).FullSubcategory) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    letI := DualClosed.pivotalCategory (tiltingModules D ζ)
    catDim T = 0 ↔ LinearMap.trace k T.obj (T.obj.action (pivotalElement D ζ)) = 0 := by
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  let := DualClosed.pivotalCategory (tiltingModules D ζ)
  rw [catDim_eq_quantumDim_smul hD T]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : quantumDim T.obj (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) * 1 = 0 :=
      congrArg (fun f => f.hom.hom.hom.hom (1 : k)) h
    rwa [mul_one] at h1
  · rw [show quantumDim T.obj (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) = 0 from h,
      zero_smul]

/-- A negligible tilting module has dimension zero. -/
theorem catDim_eq_zero_of_isNegligibleModule (hD : D.IsFiniteType) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    letI := DualClosed.pivotalCategory (tiltingModules D ζ)
    ∀ T : (tiltingModules D ζ).FullSubcategory,
      IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) T.obj →
        catDim T = 0 := by
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  let := DualClosed.pivotalCategory (tiltingModules D ζ)
  intro T hT
  exact (catDim_eq_zero_iff_trace hD T).2 (hT LinearMap.id)

/-- A tilting module of non-zero quantum dimension has non-zero dimension. -/
theorem catDim_ne_zero_of_quantumDim_ne_zero (hD : D.IsFiniteType) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    letI := DualClosed.pivotalCategory (tiltingModules D ζ)
    ∀ T : (tiltingModules D ζ).FullSubcategory,
      quantumDim T.obj (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) ≠ 0 →
        catDim T ≠ 0 := by
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  let := DualClosed.pivotalCategory (tiltingModules D ζ)
  intro T hT h0
  exact hT ((catDim_eq_zero_iff_trace hD T).1 h0)

/-- If the indecomposable tilting modules of highest weight outside `A` are negligible, those with
a maximal weight outside `A` have dimension zero. -/
theorem catDim_eq_zero_of_isMaximalWeight {I : Type} {D : CartanDatum I} {ζ : kˣ}
    [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)]
    (hD : D.IsFiniteType) (A : Set (I → ℕ))
    (hneg : ∀ n ∉ A, ∀ T : FinDimModule k (LusztigSpecialisation D ζ), IsTypeOne D ζ T →
      IsHighestWeightTilting D ζ T n →
      IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) T) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    letI := DualClosed.pivotalCategory (tiltingModules D ζ)
    ∀ (n : I → ℕ) (T : (tiltingModules D ζ).FullSubcategory),
      IsIndecomposableModule (LusztigSpecialisation D ζ) T.obj →
      IsMaximalWeight D ζ T.obj (fun i => (n i : ℤ)) → n ∉ A → catDim T = 0 :=
  fun n T hi hmax hn => catDim_eq_zero_of_isNegligibleModule hD T
    (hneg n hn T.obj T.property.1 (T.property.2.isHighestWeightTilting hD T.property.1 hi hmax))

/-- Each dominant weight is the highest weight of an object `T(n)` of the category of tilting
modules. -/
theorem exists_tiltingObject_isHighestWeightTilting {I : Type} {D : CartanDatum I} {ζ : kˣ}
    (hD : D.IsFiniteType) (n : I → ℕ) :
    ∃ T : (tiltingModules D ζ).FullSubcategory, IsHighestWeightTilting D ζ T.obj n :=
  let ⟨T, hT, hTn⟩ := exists_isHighestWeightTilting hD (ζ := ζ) n
  ⟨⟨T, hT, hTn.1⟩, hTn⟩

end Canon.LusztigSpecialisation

end

import Canon.RepresentationTheory.GeometricLanglands.Relative.TraceFunction
import Mathlib.FieldTheory.Finite.GaloisField

universe u v w w'

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace TraceFunctionSanity

section Tower

variable {F : Type v} [Field F] [Finite F] {X : Scheme.{v}} {s : X ⟶ Spec (.of F)}
  {Λ : Type u} [Field Λ] {D : Type w} [Category.{w'} D] [Abelian D]

omit [Finite F] in
/-- `Rep.weilTrace V` is the library's `Rep.frobeniusTrace` of `V` placed in degree `0`: fails
if the trace uses a Frobenius other than the library's `ρ(1)`.
Catalogue: rt-def-homomorphism-t-∞-tower-trace-functions-all-finite-extensions. -/
theorem weilTrace_eq_frobeniusTrace_single (V : Rep.{u} Λ (Multiplicative ℤ))
    [Module.Finite Λ V.V] :
    V.weilTrace =
      Rep.frobeniusTrace ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj V) := by
  rw [Rep.frobeniusTrace, finsum_eq_single _ 0 fun i hi => ?_]
  · let e := Representation.equivOfIso
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 V)
    have : ((((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj V).homology 0).ρ
        (Multiplicative.ofAdd 1)) = e.toLinearEquiv.symm.conj (V.ρ (Multiplicative.ofAdd 1)) :=
      LinearMap.ext fun v => e.toLinearEquiv.injective <| by
        rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
        exact Rep.hom_comm_apply _ _ v
    rw [this, LinearMap.trace_conj', Int.negOnePow_zero, Units.val_one, one_smul, Rep.weilTrace]
  · have := (Rep.isZero_iff _ _ _).1
      (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 V i hi)
    rw [show (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj V).homology i).ρ
      (Multiplicative.ofAdd 1) = 0 from Subsingleton.elim _ _, map_zero, smul_zero]

omit [Finite F] in
variable (F) in
/-- Every finite Galois subextension of `F̄ / F`, `F` itself included (`n = 1`), is a level:
fails if the levels omit the base field or demand more than finiteness.
Catalogue: rt-def-homomorphism-t-∞-tower-trace-functions-all-finite-extensions. -/
theorem exists_finiteLevel_eq (E : FiniteGaloisIntermediateField F (AlgebraicClosure F)) :
    ∃ E' : IntermediateField.FiniteLevel F, E'.1 = E.toIntermediateField :=
  ⟨⟨E.toIntermediateField, E.finiteDimensional⟩, rfl⟩

variable (F) in
/-- Over a finite `F` every level is Galois, so the levels are Mathlib's
`FiniteGaloisIntermediateField F F̄`.
Catalogue: rt-def-homomorphism-t-∞-tower-trace-functions-all-finite-extensions. -/
theorem isGalois_finiteLevel (E : IntermediateField.FiniteLevel F) : IsGalois F E.1 :=
  haveI := E.2; haveI : Finite E.1 := Module.finite_of_finite F; inferInstance

end Tower

section RootCharacter

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)
  {Ξ : Type*} [CommGroup Ξ]

/-- `(m ⊗ ξ)_α = ξ^{⟨m, α^∨⟩}`: fails under pairing with `-α^∨` or with the root `α`.
Catalogue: rt-not-id-le-class-characters-attached-cocharacters-roots. -/
theorem rootCharacter_tmul (α : ι) (m : M) (ξ : Ξ) :
    P.rootCharacter α (m ⊗ₜ Additive.ofMul ξ) = ξ ^ P.toLinearMap m (P.coroot α) := by
  simp only [RootPairing.rootCharacter, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    LinearMap.flip_apply, toMul_zsmul, toMul_ofMul]

/-- `(α ⊗ ξ)_α = ξ²`, since `⟨α, α^∨⟩ = 2`: fails under a sign flip (`ξ⁻²`).
Catalogue: rt-not-id-le-class-characters-attached-cocharacters-roots. -/
theorem rootCharacter_root_tmul (α : ι) (ξ : Ξ) :
    P.rootCharacter α (P.root α ⊗ₜ Additive.ofMul ξ) = ξ ^ 2 := by
  rw [rootCharacter_tmul, P.root_coroot_two, zpow_two, sq]

/-- `(m ⊗ ξ)_{-α} = ((m ⊗ ξ)_α)⁻¹`, since `(-α)^∨ = -α^∨`: fails if `λ_α` does not depend on `α`
through its coroot.
Catalogue: rt-not-id-le-class-characters-attached-cocharacters-roots. -/
theorem rootCharacter_reflectionPerm_self (α : ι) (m : M) (ξ : Ξ) :
    P.rootCharacter (P.reflectionPerm α α) (m ⊗ₜ Additive.ofMul ξ) =
      (P.rootCharacter α (m ⊗ₜ Additive.ofMul ξ))⁻¹ := by
  rw [rootCharacter_tmul, rootCharacter_tmul, P.coroot_reflectionPerm,
    P.coreflection_apply_self, map_neg, zpow_neg]

/-- Degenerate case: `(m ⊗ ξ)_α = 1` when `⟨m, α^∨⟩ = 0`.
Catalogue: rt-not-id-le-class-characters-attached-cocharacters-roots. -/
theorem rootCharacter_tmul_of_pairing_eq_zero (α : ι) (m : M) (ξ : Ξ)
    (h : P.toLinearMap m (P.coroot α) = 0) :
    P.rootCharacter α (m ⊗ₜ Additive.ofMul ξ) = 1 := by
  simp only [RootPairing.rootCharacter, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    LinearMap.flip_apply, h, zero_smul, toMul_zero]

end RootCharacter

section Discriminant

/-- Genus `0` over `F_2`: `D = 2^{-2} = 1/4`. Fails under a truncated natural-number exponent
(gives `1`) and under `D = |B| = q^{2-2g}` (gives `4`).
Catalogue: rt-not-discriminant-d. -/
theorem unramifiedDiscriminant_zmod_two_zero :
    FunctionField.unramifiedDiscriminant (ZMod 2) 0 = 1 / 4 := by
  rw [FunctionField.unramifiedDiscriminant, ZMod.card]; norm_num

/-- Genus `1`: `D = q^0 = 1` over every finite field.
Catalogue: rt-not-discriminant-d. -/
theorem unramifiedDiscriminant_one (Fq : Type*) [Field Fq] [Fintype Fq] :
    FunctionField.unramifiedDiscriminant Fq 1 = 1 := by
  rw [FunctionField.unramifiedDiscriminant]; norm_num

/-- Genus `2` over `F_2`: `D = 2^2 = 4`. Fails under `D = |B| = q^{2-2g}` (gives `1/4`).
Catalogue: rt-not-discriminant-d. -/
theorem unramifiedDiscriminant_zmod_two_two :
    FunctionField.unramifiedDiscriminant (ZMod 2) 2 = 4 := by
  rw [FunctionField.unramifiedDiscriminant, ZMod.card]; norm_num

end Discriminant

end TraceFunctionSanity

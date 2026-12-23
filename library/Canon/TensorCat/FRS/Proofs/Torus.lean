import Canon.Lemmas.TensorCat.FRS.SimpleEnd
import Canon.Lemmas.TensorCat.FRS.TorusEntries
import Canon.Lemmas.TensorCat.FRS.TorusMatrix
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.TensorCat.FRS.Statements

/-!
# The torus partition function is a modular invariant: proof

Proof of `TensorCat.torusPartitionFunction_isModularInvariant`.
-/

universe v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]

/-- The torus partition function of a special symmetric Frobenius algebra in a modular category
is a modular invariant, normalised exactly when the algebra is simple.

Route: the rescaled counit and `η ≫ Δ` give a symmetric form with a central copairing `b` that
splits the multiplication (`TensorCat.exists_symmetricSeparability`), and averaging with `b` is a
projection onto the restrictions of bimodule maps, so `Z(U, V)` is its trace
(`TensorCat.inductionMultiplicity_eq_trace_averageMap`). Carried along the duality, this averaging
is composition with the loop of `A` around an axis through `μ ≫ Δ`, on either side
(`TensorCat.average_evaluation_right`, `TensorCat.average_evaluation_left`,
`TensorCat.inductionMultiplicity_dual_right`, `TensorCat.inductionMultiplicity_dual_left`).
Departures: the cited page of Etingof–Gelaki–Nikshych–Ostrik only quotes the result, through a
Lagrangian algebra of `C ⊠ C^rev`, and Fuchs–Runkel–Schweigert prove invariance under the mapping
class group of the torus with the three-manifold invariants; here the two readings of one trace of
linked loops (`TensorCat.IsRibbon.ribbonTrace_leftAxisLoop_comp_encircle`) give
`TensorCat.IsPremodular.sum_sMatrix_mul_inductionMultiplicity`, whence
`TensorCat.IsRibbon.sMatrix_mul_torusMatrix` by the square of the S-matrix. Invariance under `T` is
the intertwining of twists (`TensorCat.inductionMultiplicity_eq_zero_of_twist_ne`). The unit entry
is `TensorCat.inductionMultiplicity_unit_unit`; it is `1` exactly for a simple bimodule by
separability and Schur's lemma (`CategoryTheory.BimoduleStructure.isSimple_iff_finrank_eq_one`). -/
theorem torusPartitionFunction_isModularInvariant_proved [hfinC : Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsModularTensorCategory ℂ θ) (A : C)
    [FrobeniusObj A] (hA : IsSpecialSymmetricFrobenius ℂ θ A) :
    let Z : Matrix (SimpleClass C) (SimpleClass C) ℂ := Matrix.of fun i j =>
      (inductionMultiplicity ℂ true false A i.out j.out : ℂ)
    (∀ U V : C,
      ((BimoduleStructure.self A).induce true false U V).actLeft =
          (α_ A (U ⊗ A) V).inv ≫ ((α_ A U A).inv ≫ (β_ A U).hom ▷ A ≫ (α_ U A A).hom ≫
            U ◁ μ[A]) ▷ V ∧
        ((BimoduleStructure.self A).induce true false U V).actRight =
          (α_ (U ⊗ A) V A).hom ≫ (U ⊗ A) ◁ (β_ V A).hom ≫ (α_ (U ⊗ A) A V).inv ≫
            ((α_ U A A).hom ≫ U ◁ μ[A]) ▷ V) ∧
    sMatrix ℂ θ * Z = Z * sMatrix ℂ θ ∧
    twistMatrix ℂ θ * Z = Z * twistMatrix ℂ θ ∧
    (∀ D : ℂ, D ^ 2 = premodularDim ℂ θ →
      (D⁻¹ • sMatrix ℂ θ) * Z = Z * (D⁻¹ • sMatrix ℂ θ)) ∧
    (∀ c : ℂ, Complex.exp (2 * Real.pi * Complex.I * c / 8) =
        gaussSum ℂ θ 1 / (‖gaussSum ℂ θ 1‖ : ℂ) →
      (Complex.exp (-(2 * Real.pi * Complex.I * c / 24)) • twistMatrix ℂ θ) * Z =
        Z * (Complex.exp (-(2 * Real.pi * Complex.I * c / 24)) • twistMatrix ℂ θ)) ∧
    ∀ i : SimpleClass C, Nonempty (i.out ≅ 𝟙_ C) →
      inductionMultiplicity ℂ true false A i.out i.out =
        Module.finrank ℂ
          ((BimoduleStructure.self A).homSubmodule ℂ (BimoduleStructure.self A)) ∧
      (inductionMultiplicity ℂ true false A i.out i.out = 1 ↔
        (BimoduleStructure.self A).IsSimple) := by
  intro Z
  obtain ⟨⟨hF, hR⟩, hfin', hunit⟩ := hθ
  obtain rfl : hfinC = hfin' := Subsingleton.elim _ _
  obtain ⟨S⟩ := exists_symmetricSeparability hR A hA
  have hdet : IsUnit (sMatrix ℂ θ).det := by
    refine (Matrix.isUnit_iff_isUnit_det _).1 ?_
    convert hunit
    rfl
  have hS : sMatrix ℂ θ * Z = Z * sMatrix ℂ θ := hR.sMatrix_mul_torusMatrix ℂ hdet S
  have hend : ∀ x : SimpleClass C, Function.Bijective (algebraMap ℂ (End x.out)) :=
    fun x => IsLocallyFinite.bijective_algebraMap_end ℂ x.out
  have hT : twistMatrix ℂ θ * Z = Z * twistMatrix ℂ θ := by
    ext i j
    rw [twistMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : twistScalar ℂ θ i.out = twistScalar ℂ θ j.out
    · rw [h, mul_comm]
    · have h0 : inductionMultiplicity ℂ true false A i.out j.out = 0 :=
        inductionMultiplicity_eq_zero_of_twist_ne hR S (twistScalar_smul_id ℂ θ (hend i)).symm
          (twistScalar_smul_id ℂ θ (hend j)).symm h
      simp [Z, h0]
  refine ⟨fun U V => ⟨rfl, rfl⟩, hS, hT, fun D _ => ?_, fun c _ => ?_, fun i hi => ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, hS]
  · rw [Matrix.smul_mul, Matrix.mul_smul, hT]
  obtain ⟨e⟩ := hi
  have hhom : ∀ X Y : C, Module.Finite ℂ (X ⟶ Y) := IsLocallyFinite.finite_hom
  have h1 : inductionMultiplicity ℂ true false A i.out i.out = Module.finrank ℂ
      ((BimoduleStructure.self A).homSubmodule ℂ (BimoduleStructure.self A)) := by
    rw [← inductionMultiplicity_unit_unit]
    exact_mod_cast inductionMultiplicity_congr ℂ S hhom e e
  refine ⟨h1, ?_⟩
  rw [h1]
  have : IsIdempotentComplete C := by
    let := IsLocallyFinite.toAbelian ℂ C
    infer_instance
  have hnz : ¬ IsZero A := by
    intro hz
    obtain ⟨b, hb0, hb⟩ := hA.one_counit
    rw [hz.eq_of_tgt η[A] 0, zero_comp] at hb
    have h01 : algebraMap ℂ (End (𝟙_ C)) b = algebraMap ℂ (End (𝟙_ C)) 0 := by
      rw [map_zero, Algebra.algebraMap_eq_smul_one]
      exact hb.symm
    exact hb0 (IsFusion.unit_end.1 h01)
  exact ((BimoduleStructure.self A).isSimple_iff_finrank_eq_one ℂ S.isSeparableAlgebra
    S.isSeparableAlgebra (fun f => SemisimpleAbelian.exists_regular_of_isSemisimple ℂ f) hnz).symm

end TensorCat

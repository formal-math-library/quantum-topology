/-
Tests of the braided fusion categories among the braided tensor categories.
-/
import Canon.Lemmas.Checks.PrTensorValues.FusionIndCompletion
import Canon.PrTensor.SubBrTens.Sanity
import Canon.Published3.BraidedMorita.BraidedFusion

/-!
# Tests of `Published3.IsBraidedFusion`
-/

namespace Published3.BraidedFusionSanity

open CategoryTheory MonoidalCategory PrTensor

universe u

variable {k : Type u} [Field k]

/-- A fully faithful monoidal functor does not change whether the endomorphisms of the unit object
are the scalars. -/
theorem bijective_algebraMap_end_unit_iff {A : Type (u + 1)} [Category.{u} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] {A₀ : Type (u + 1)} [Category.{u} A₀] [Preadditive A₀]
    [Linear k A₀] [MonoidalCategory A₀] (I : A₀ ⥤ A) [I.Monoidal] [I.Additive] [I.Linear k]
    [I.Full] [I.Faithful] :
    Function.Bijective (algebraMap k (End (𝟙_ A₀))) ↔
      Function.Bijective (algebraMap k (End (𝟙_ A))) := by
  let e : I.obj (𝟙_ A₀) ≅ 𝟙_ A := (Functor.Monoidal.εIso I).symm
  let φ : (𝟙_ A₀ ⟶ 𝟙_ A₀) →ₗ[k] (𝟙_ A ⟶ 𝟙_ A) :=
    (Linear.homCongr k e e).toLinearMap ∘ₗ I.mapLinearMap k
  have hφ : Function.Bijective φ := (Linear.homCongr k e e).bijective.comp
    ⟨I.map_injective, I.map_surjective⟩
  have h : (algebraMap k (End (𝟙_ A)) : k → End (𝟙_ A)) = φ ∘ algebraMap k (End (𝟙_ A₀)) := by
    ext c
    simp [φ, Algebra.algebraMap_eq_smul_one, Linear.homCongr_apply]
  rw [h]
  exact (hφ.of_comp_iff' _).symm

/-- A braided tensor category is a braided fusion category exactly when it is the ind-completion of
a fusion category, along a monoidal functor. -/
theorem isBraidedFusion_iff_isIndCompletion (X : BrTensCat k) :
    IsBraidedFusion X ↔
      ∃ (A₀ : Type (u + 1)) (_ : Category.{u} A₀) (_ : Preadditive A₀) (_ : Linear k A₀)
        (_ : MonoidalCategory A₀) (I : A₀ ⥤ X.carrier) (_ : I.Monoidal) (_ : I.Additive),
        I.Linear k ∧ TensorCat.IsFusion k A₀ ∧ IsIndCompletion I := by
  constructor
  · rintro ⟨h, he⟩
    obtain ⟨A₀, _, _, _, _, I, _, _, hl, hm, -, hI⟩ :=
      (Checks.PrFusion.isPrFusion_iff_isIndCompletion X.isPrTensor).1 h
    have := hI.full
    have := hI.faithful
    exact ⟨A₀, _, _, _, _, I, ‹_›, ‹_›, hl,
      { hm with unit_end := (bijective_algebraMap_end_unit_iff I).2 he }, hI⟩
  · rintro ⟨A₀, _, _, _, _, I, _, _, hl, hf, hI⟩
    have := hI.full
    have := hI.faithful
    exact ⟨(Checks.PrFusion.isPrFusion_iff_isIndCompletion X.isPrTensor).2
      ⟨A₀, _, _, _, _, I, ‹_›, ‹_›, hl, inferInstance, TensorCat.IsFusion.simple_unit k A₀, hI⟩,
      (bijective_algebraMap_end_unit_iff I).1 hf.unit_end⟩

/-- Over an algebraically closed field the condition on the endomorphisms of the unit object follows
from the simplicity of the unit object. -/
theorem isBraidedFusion_iff_isPrFusion [IsAlgClosed k] (X : BrTensCat k) :
    IsBraidedFusion X ↔ IsPrFusion k X.carrier :=
  and_iff_left_of_imp fun h => h.bijective_algebraMap

/-- The vector spaces form a braided fusion category. -/
theorem isBraidedFusion_vect : IsBraidedFusion (BrTensCat.vect k) :=
  SubBrTens.IsBrFus.isObj_and_isOne_and_isTwo_vect.1

/-- When `2 ≠ 0` in `k`, the representations of the group of order two form a braided fusion
category. -/
theorem isBraidedFusion_rep [NeZero (2 : k)] :
    IsBraidedFusion (PrTensorLemmas.repBrTensCat k ℤˣ) :=
  ⟨isPrFusion_action_units_int k, PrTensorLemmas.bijective_algebraMap_end_unit_action k ℤˣ⟩

/-- The modules over a commutative algebra form a braided fusion category exactly when the algebra
is the ground field. -/
theorem isBraidedFusion_module_iff (R : Type u) [CommRing R] [Algebra k R] :
    IsBraidedFusion (PrTensorLemmas.moduleBrTensCat k R) ↔ Function.Bijective (algebraMap k R) :=
  SubBrTens.IsBrFus.isObj_moduleBrTensCat_iff k R

/-- The complex vector spaces are not a braided fusion category over the real numbers, although
every object is a direct sum of copies of the unit object, which is simple. -/
theorem not_isBraidedFusion_complex :
    IsPrFusion ℝ (PrTensorLemmas.moduleBrTensCat ℝ ℂ).carrier ∧
      ¬ IsBraidedFusion (PrTensorLemmas.moduleBrTensCat ℝ ℂ) :=
  ⟨SubBrTens.IsBrFus.isPrFusion_and_not_isObj_moduleBrTensCat_complex.1,
    SubBrTens.IsBrFus.isPrFusion_and_not_isObj_moduleBrTensCat_complex.2.1⟩

/-- The reverse of a braided tensor category is a braided fusion category exactly when the category
itself is. -/
theorem isBraidedFusion_bop_iff (X : BrTensCat k) : IsBraidedFusion X.bop ↔ IsBraidedFusion X :=
  Iff.rfl

/-- The braided fusion categories are the objects of the 4-category of braided fusion categories. -/
theorem obj_iff_isBraidedFusion {S : SubBrTens k} (hS : S.IsBrFus) (X : BrTensCat k) :
    S.obj X ↔ IsBraidedFusion X :=
  hS.obj_iff X

end Published3.BraidedFusionSanity

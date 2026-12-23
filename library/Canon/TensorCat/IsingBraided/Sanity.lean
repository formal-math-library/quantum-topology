/-
Tests for Ising braided categories.
-/
import Canon.TensorCat.IsingBraided
import Canon.TensorCat.Ising.Sanity
import Canon.TensorCat.IsingModular
import Canon.Lemmas.TensorCat.FPdimComparison
import Canon.Lemmas.ModularExtension.Sixteen.Std
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.Equivalence.Simples

/-!
# Tests for Ising braided categories

* Link: a braided fusion category is an Ising braided category exactly when the fusion
  category under it is an Ising category, `CategoryTheory.IsIsingFusion`, and exactly when it
  has the Ising fusion rules.
* Example: for each of the eight complex numbers `ξ` with `ξ ^ 8 = -1` the matrix model of the
  Ising fusion rules with the braiding of parameter `ξ` is an Ising braided category; in it
  the simple object other than the unit that is invertible has self-braiding `-1`.
* Non-examples: finite-dimensional vector spaces, of dimension `1`; the three-fermion category,
  a braided fusion category of dimension `4` that is pointed.
* Properties: three classes of simple objects, of dimensions `1`, `1` and `√2`; the Ising
  fusion rules; a self-dual simple object without inverse; invariance under tensor
  equivalence; the condition does not see the braiding, so that the reverse braiding gives an
  Ising braided category again.
-/

namespace TensorCat.IsingBraidedSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section General

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- Link. A braided fusion category is an Ising braided category exactly when the fusion
category under it, the braiding being forgotten, is an Ising category. -/
theorem isIsingBraided_iff_isIsingFusion : IsIsingBraided k C ↔ IsIsingFusion k C :=
  ⟨fun h => ⟨inferInstance, h⟩, fun ⟨_, h⟩ => h⟩

/-- Link. A braided fusion category is an Ising braided category exactly when it has the
Ising fusion rules of three simple objects `𝟙`, `δ`, `X` with `X ⊗ X ≅ 𝟙 ⊕ δ`. -/
theorem isIsingBraided_iff_isIsing : IsIsingBraided k C ↔ IsIsing C :=
  (IsingSanity.isIsing_iff_FPdimCat_eq_four_and_not_isPointed k).symm

variable {k}

/-- Property. An Ising braided category has exactly three classes of simple objects. -/
theorem rank_eq_three (h : IsIsingBraided k C) : rank C = 3 :=
  IsingSanity.rank_eq_three ((isIsingBraided_iff_isIsing k).1 h)

/-- Property. An Ising braided category has simple objects `δ` and `X` such that the unit
object, `δ` and `X` are pairwise non-isomorphic, of Frobenius–Perron dimensions `1`, `1` and
`√2`. -/
theorem exists_FPdim_values (h : IsIsingBraided k C) :
    ∃ δ X : C, Simple δ ∧ Simple X ∧ IsEmpty (δ ≅ 𝟙_ C) ∧ IsEmpty (X ≅ 𝟙_ C) ∧
      IsEmpty (X ≅ δ) ∧ FPdim δ = 1 ∧ FPdim X = Real.sqrt 2 := by
  obtain ⟨δ, X, hδ, hX, h1, h2, h3, h4, h5, -⟩ :=
    IsingSanity.exists_FPdim_values k ((isIsingBraided_iff_isIsing k).1 h)
  exact ⟨δ, X, hδ, hX, h1, h2, h3, h4, h5⟩

/-- Property, the fusion rules. In an Ising braided category the unit object is simple and
there are simple objects `δ`, not isomorphic to the unit, and `X` such that every simple
object is isomorphic to the unit, to `δ` or to `X`, and `δ ⊗ δ ≅ 𝟙`, `δ ⊗ X ≅ X`,
`X ⊗ δ ≅ X`, `X ⊗ X ≅ 𝟙 ⊕ δ`. -/
theorem exists_fusion_rules (h : IsIsingBraided k C) :
    Simple (𝟙_ C) ∧ ∃ δ X : C, Simple δ ∧ Simple X ∧ IsEmpty (δ ≅ 𝟙_ C) ∧
      (∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ δ) ∨ Nonempty (Y ≅ X)) ∧
      Nonempty (δ ⊗ δ ≅ 𝟙_ C) ∧ Nonempty (δ ⊗ X ≅ X) ∧ Nonempty (X ⊗ δ ≅ X) ∧
      ∃ b : BinaryBicone (𝟙_ C) δ, Nonempty b.IsBilimit ∧ Nonempty (X ⊗ X ≅ b.pt) :=
  (isIsingBraided_iff_isIsing k).1 h

/-- Property. An Ising braided category has a simple object `X` such that no object is an
inverse of `X` for the tensor product, and every right dual of `X` is isomorphic to `X`. -/
theorem exists_selfDual (h : IsIsingBraided k C) :
    ∃ X : C, Simple X ∧ (∀ Y : C, IsEmpty (X ⊗ Y ≅ 𝟙_ C)) ∧
      ∀ Y : C, Nonempty (ExactPairing X Y) → Nonempty (Y ≅ X) :=
  IsingSanity.exists_selfDual k ((isIsingBraided_iff_isIsing k).1 h)

/-- Property. A pointed braided fusion category is not an Ising braided category, whatever
its dimension. -/
theorem not_isIsingBraided_of_isPointed (hp : IsPointed C) : ¬ IsIsingBraided k C :=
  fun h => h.2 hp

/-- Property. A braided fusion category whose Frobenius–Perron dimension is not `4` is not an
Ising braided category. -/
theorem not_isIsingBraided_of_FPdimCat_ne (hd : FPdimCat k C ≠ 4) : ¬ IsIsingBraided k C :=
  fun h => hd h.1

end General

section Reverse

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [B : BraidedCategory C] [IsFusion k C]

/-- Property. The condition does not see the braiding: a braided fusion category is an Ising
braided category exactly when it is one with the reverse braiding, in which `X ⊗ Y ≅ Y ⊗ X`
is the inverse of the braiding of `Y` and `X`. -/
theorem isIsingBraided_reverseBraiding :
    @IsIsingBraided k _ _ C _ _ _ _ (reverseBraiding C) _ ↔ IsIsingBraided k C :=
  Iff.rfl

end Reverse

section Model

open Sixteen

/-- There is a complex number `ξ` with `ξ ^ 8 = -1`. -/
theorem exists_pow_eight_eq_neg_one : ∃ ξ : ℂ, ξ ^ 8 = -1 :=
  IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by norm_num)

variable {ξ : ℂ}

/-- Example. For a complex number `ξ` with `ξ ^ 8 = -1`, the matrix model of the Ising fusion
rules with the F-symbols and the R-symbols of parameter `ξ`, a braided fusion category over
the complex numbers, has the Ising fusion rules. -/
theorem isIsing_model (hξ : ξ ^ 8 = -1) : IsIsing (Model (isingExtensionData hξ)) :=
  IsingSanity.isIsing_of_realization (Model.realization (isingExtensionData hξ))
    (Iso.refl _) (Model.realization_generates (isingExtensionData hξ)) rfl

/-- Example. For a complex number `ξ` with `ξ ^ 8 = -1`, the matrix model of the Ising fusion
rules with the braiding given by the R-symbols of parameter `ξ` is an Ising braided
category. -/
theorem isIsingBraided_model (hξ : ξ ^ 8 = -1) :
    IsIsingBraided ℂ (Model (isingExtensionData hξ)) :=
  (isIsingBraided_iff_isIsing ℂ).2 (isIsing_model hξ)

/-- Example, a value of the braiding. In the model, the braiding of the invertible simple
object `δ` other than the unit with itself is `-1` on the fusion channel `δ ⊗ δ → 𝟙`: the
braiding of the example is not symmetric on `δ`. -/
theorem model_braiding_fermion (hξ : ξ ^ 8 = -1) :
    (Model.realization (isingExtensionData hξ)).v isingFermion isingFermion (some 1) ≫
        (β_ ((Model.realization (isingExtensionData hξ)).X isingFermion)
          ((Model.realization (isingExtensionData hξ)).X isingFermion)).hom =
      (-1 : ℂ) • (Model.realization (isingExtensionData hξ)).v isingFermion isingFermion
        (some 1) := by
  rw [Model.realization_v_braiding, isingR_fermion]

end Model

section Equivalence

universe v' u'

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]

/-- Property. Being an Ising braided category is invariant under tensor equivalence of the
fusion categories, whatever the braidings: the Frobenius–Perron dimension is invariant, and
so is being pointed. -/
theorem isIsingBraided_iff_of_isTensorEquivalent (h : IsTensorEquivalent k C D) :
    IsIsingBraided k C ↔ IsIsingBraided k D := by
  unfold IsIsingBraided
  rw [FrobeniusPerron.isPointed_iff_FPdimCat_eq_rank k (C := C),
    FrobeniusPerron.isPointed_iff_FPdimCat_eq_rank k (C := D),
    FPdimCat_eq_of_isTensorEquivalent k h, h.rank_eq]

end Equivalence

section NonExamples

attribute [local instance] fgModuleCat_isFusion in
/-- Non-example. The category of finite-dimensional vector spaces over an algebraically
closed field, a braided fusion category, has Frobenius–Perron dimension `1` and is not an
Ising braided category. -/
theorem not_isIsingBraided_fgModuleCat (k : Type u) [Field k] [IsAlgClosed k] :
    FPdimCat k (FGModuleCat.{u} k) = 1 ∧ ¬ IsIsingBraided k (FGModuleCat.{u} k) :=
  ⟨FrobeniusPerron.FPdimCat_fgModuleCat k, fun h =>
    IsingSanity.not_isIsing_fgModuleCat k ((isIsingBraided_iff_isIsing k).1 h)⟩

/-- The three-fermion category is a fusion category over the complex numbers. -/
instance isFusion_threeFermion : IsFusion ℂ ThreeFermion.1 :=
  VecG.isFusion (k := ℂ)
    (ω := groupCohomology.mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle)

/-- Non-example: the dimension alone does not decide. The three-fermion category, a braided
fusion category with four invertible simple objects, has Frobenius–Perron dimension `4` and
is pointed, and it is not an Ising braided category. -/
theorem not_isIsingBraided_threeFermion :
    FPdimCat ℂ ThreeFermion.1 = 4 ∧ IsPointed ThreeFermion.1 ∧
      ¬ IsIsingBraided ℂ ThreeFermion.1 := by
  have hp : IsPointed ThreeFermion.1 :=
    VecG.isPointed ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle)
  refine ⟨?_, hp, fun h => h.2 hp⟩
  have h4 := VecG.FPdimCat_eq ℂ
    (groupCohomology.mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle)
  rw [Nat.card_eq_fintype_card] at h4
  exact h4.trans (by norm_num [Fintype.card_prod])

end NonExamples

end TensorCat.IsingBraidedSanity

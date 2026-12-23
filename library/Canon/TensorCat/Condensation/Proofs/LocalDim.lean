import Canon.Lemmas.TensorCat.Condensation.GaussSum
import Canon.Lemmas.TensorCat.Condensation.LocalGlobalDim
import Canon.Lemmas.TensorCat.CondensationDim.LocalTwist
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.TensorCat.GlobalDim.Proofs
import Canon.TensorCat.ModularTensorCategory

/-!
# The dimension of the category of local modules

Let `C` be a braided fusion category with trivial Müger centre over an algebraically closed
field of characteristic zero, `θ` a ribbon structure and `A` a condensable algebra with
`θ_A = 𝟙`.

* `TensorCat.LocalMod.isModularTensorCategory_twistIso`: with the twist of `C`, the local modules
  are a modular tensor category.
* `TensorCat.LocalMod.premodularDim_twistIso`: its dimension is `dim C / d(A)²`.
* `TensorCat.LocalMod.gaussSum_twistIso`: its Gauss sums are those of `C` divided by `d(A)`.
* `TensorCat.IsModularTensorCategory.hasTrivialMugerCenter`: a modular tensor category has trivial
  Müger centre.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

omit [IsAlgClosed k] in
/-- A modular tensor category is modular: an invertible S-matrix is non-degenerate. -/
theorem IsModularTensorCategory.isModular [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModularTensorCategory k θ) : IsModular k θ := by
  classical
  obtain ⟨hP, hfin, hS⟩ := h
  refine ⟨hP, Finite.of_fintype _, ?_⟩
  rw [Matrix.nondegenerate_iff_det_ne_zero]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hS).ne_zero

/-- A modular tensor category over an algebraically closed field has trivial Müger centre. -/
theorem IsModularTensorCategory.hasTrivialMugerCenter [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModularTensorCategory k θ) : HasTrivialMugerCenter C := by
  have : IsFusion k C := h.1.1
  exact ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ h.1 fun X hX => by
    have := hX
    exact IsLocallyFinite.bijective_algebraMap_end k X).1 (h.isModular k)).2

variable [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  [RightRigidCategory C] {A : C} [MonObj A] [IsCommMonObj A]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [RightRigidCategory (LocalMod A)] {θ : 𝟭 C ≅ 𝟭 C}

namespace LocalMod

/-- **The dimension of the modular category of local modules** is `dim C / d(A)²`. -/
theorem premodularDim_twistIso (hM : HasTrivialMugerCenter C) (hA : IsCondensable k A)
    (hθ : IsRibbon θ) (hθA : θ.hom.app A = 𝟙 A) :
    premodularDim k (twistIso (A := A) hθ.1 hθA) =
      premodularDim k θ / ribbonScalarDim k θ A ^ 2 := by
  have hL : IsFusion k (LocalMod A) := isFusion_of_isNondegenerate k hM hA
  rw [eq_div_iff (pow_ne_zero 2 (hA.ribbonScalarDim_ne_zero hθA)),
    ← (isRibbon_twistIso hA hθ hθA).globalDim_eq_premodularDim k,
    ← hθ.globalDim_eq_premodularDim k]
  exact globalDim_mul_sq_ribbonScalarDim hθ hM hA hθA

/-- **The local modules with the twist of `C` are a modular tensor category.** -/
theorem isModularTensorCategory_twistIso (hM : HasTrivialMugerCenter C)
    (hA : IsCondensable k A) (hθ : IsRibbon θ) (hθA : θ.hom.app A = 𝟙 A) :
    IsModularTensorCategory k (twistIso (A := A) hθ.1 hθA) := by
  classical
  have hL : IsFusion k (LocalMod A) := isFusion_of_isNondegenerate k hM hA
  have hP : IsPremodular k (twistIso (A := A) hθ.1 hθA) := ⟨hL, isRibbon_twistIso hA hθ hθA⟩
  have hne : premodularDim k (twistIso (A := A) hθ.1 hθA) ≠ 0 := by
    rw [← hP.2.globalDim_eq_premodularDim k]
    exact globalDim_ne_zero_proved k _
  obtain ⟨-, hF, hS⟩ := (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k _ hP
    fun X hX => by
      have := hX
      exact IsLocallyFinite.bijective_algebraMap_end k X).2
      ⟨hne, LocalMod.hasTrivialMugerCenter k hM hA⟩
  let _ := Fintype.ofFinite (SimpleClass (LocalMod A))
  refine ⟨hP, inferInstance, (Matrix.isUnit_iff_isUnit_det _).2 ?_⟩
  exact isUnit_iff_ne_zero.2 (Matrix.nondegenerate_iff_det_ne_zero.1 hS)

/-- **The dimensions of local modules are those of the objects divided by `d(A)`.** -/
theorem ribbonScalarDim_twistIso_eq_div (hM : HasTrivialMugerCenter C) (hA : IsCondensable k A)
    (hθ : IsTwist θ) (hθA : θ.hom.app A = 𝟙 A) (M : LocalMod A) :
    ribbonScalarDim k (twistIso hθ hθA) M = ribbonScalarDim k θ M.X / ribbonScalarDim k θ A := by
  have hL : IsFusion k (LocalMod A) := isFusion_of_isNondegenerate k hM hA
  rw [eq_div_iff (hA.ribbonScalarDim_ne_zero hθA)]
  exact ribbonScalarDim_twistIso_mul hA hθ hθA IsTensor.unit_end M

/-- **The Gauss sums of the modular category of local modules** are those of the category
divided by `d(A)`; so `D = dim C / d(A)²` and the ratio `τ⁺ / τ⁻` is that of the category. -/
theorem gaussSum_twistIso (hM : HasTrivialMugerCenter C) (hA : IsCondensable k A)
    (hθ : IsRibbon θ) (hC : IsModular k θ) (hθA : θ.hom.app A = 𝟙 A) (ε : ℤˣ) :
    gaussSum k (twistIso (A := A) hθ.1 hθA) ε =
      gaussSum k θ ε / ribbonScalarDim k θ A := by
  have hL : IsFusion k (LocalMod A) := isFusion_of_isNondegenerate k hM hA
  have hd := hA.ribbonScalarDim_ne_zero (θ := θ) hθA
  have hLm : IsModular k (twistIso (A := A) hθ.1 hθA) :=
    (isModularTensorCategory_twistIso k hM hA hθ hθA).isModular k
  have hneg : gaussSum k (twistIso (A := A) hθ.1 hθA) (-1) * ribbonScalarDim k θ A =
      gaussSum k θ (-1) := by
    rw [hLm.1.gaussSum_eq, hC.1.gaussSum_eq]
    exact gaussSumAux_inv_twistIso k hθ.1 hA hθA fun M =>
      (eq_div_iff hd).1 (ribbonScalarDim_twistIso_eq_div k hM hA hθ.1 hθA M)
  rw [eq_div_iff hd]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · -- `τ⁺ τ⁻ = dim` determines `τ⁺`
    have hne : gaussSum k θ (-1) ≠ 0 := by
      intro h
      have h0 := hC.gaussSum_mul_gaussSum k
      rw [h, mul_zero, ← hθ.globalDim_eq_premodularDim k] at h0
      exact globalDim_ne_zero_proved k C h0.symm
    refine mul_right_cancel₀ hne ?_
    rw [hC.gaussSum_mul_gaussSum k, ← hneg]
    calc _ = gaussSum k (twistIso (A := A) hθ.1 hθA) 1 *
          gaussSum k (twistIso (A := A) hθ.1 hθA) (-1) * ribbonScalarDim k θ A ^ 2 := by ring
      _ = _ := by
        rw [hLm.gaussSum_mul_gaussSum k, premodularDim_twistIso k hM hA hθ hθA,
          div_mul_cancel₀ _ (pow_ne_zero 2 hd)]
  · exact hneg

end LocalMod

end TensorCat

import Canon.Published.TensorCategory.ForgetGradingTensor

/-!
# Tests for the forgetful functor from graded vector spaces as a quasi-fibre functor

The isomorphism `F X ⊗ F Y ≅ F (X ⊗ Y)` takes the tensor of two basis vectors to their pair. It is
compatible with the associators up to the values of the 3-cocycle `ω`.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory TensorCat groupCohomology

open scoped TensorProduct

namespace Published.TensorCategory.ForgetGradingTensorSanity

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The isomorphism `F X ⊗ F Y ≅ F (X ⊗ Y)` sends the tensor of two basis vectors to their pair. -/
theorem tensor_single (X Y : VecG k ω) (i : X.ι) (j : Y.ι) :
    ((forgetGradingTensor ω).hom.app (X, Y)).hom.hom
      ((Pi.single i 1 : X.ι → k) ⊗ₜ[k] (Pi.single j 1 : Y.ι → k)) =
        (Pi.single (i, j) 1 : X.ι × Y.ι → k) := by
  funext p
  refine (tensorCoordinates_tmul k _ _ p).trans ?_
  obtain ⟨i', j'⟩ := p
  by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj]

/-- The two ways to identify `F X ⊗ F Y ⊗ F Z` with `F (X ⊗ Y ⊗ Z)` differ on homogeneous basis
vectors by the value of `ω` at their degrees. -/
theorem associator_tensor_single (X Y Z : VecG k ω) (i : X.ι) (j : Y.ι) (l : Z.ι) :
    ((forgetGrading k ω).map (α_ X Y Z).hom).hom.hom
      (((forgetGradingTensor ω).hom.app (X ⊗ Y, Z)).hom.hom
        (((forgetGradingTensor ω).hom.app (X, Y)).hom.hom
          ((Pi.single i 1 : X.ι → k) ⊗ₜ[k] (Pi.single j 1 : Y.ι → k)) ⊗ₜ[k]
            (Pi.single l 1 : Z.ι → k))) =
      (ω.1 (X.deg i) (Y.deg j) (Z.deg l) : k) •
        ((forgetGradingTensor ω).hom.app (X, Y ⊗ Z)).hom.hom
          ((Pi.single i 1 : X.ι → k) ⊗ₜ[k] ((forgetGradingTensor ω).hom.app (Y, Z)).hom.hom
            ((Pi.single j 1 : Y.ι → k) ⊗ₜ[k] (Pi.single l 1 : Z.ι → k))) := by
  rw [tensor_single, tensor_single]
  erw [tensor_single Y Z j l, tensor_single X (Y ⊗ Z) i (j, l)]
  funext p
  change Matrix.vecMul (Pi.single ((i, j), l) 1) (VecG.mat (α_ X Y Z).hom) p =
    (ω.1 (X.deg i) (Y.deg j) (Z.deg l) : k) * (Pi.single (i, (j, l)) 1 : X.ι × Y.ι × Z.ι → k) p
  rw [Matrix.single_one_vecMul]
  refine (VecG.mat_associator_hom X Y Z ((i, j), l) p).trans ?_
  rw [Pi.single_apply, mul_ite, mul_one, mul_zero]
  exact if_congr eq_comm rfl rfl

end Published.TensorCategory.ForgetGradingTensorSanity

end

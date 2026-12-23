import Canon.Published3.TensorCat.VecGDagger
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the adjoints in the pointed category of a group

The adjoint of a morphism is its adjoint for the inner products in which the summands of an object
are orthonormal.  With a cocycle and a braiding of absolute value one the category is a unitary
braided fusion category.
-/

namespace Published3.VecGDaggerSanity

universe v

open CategoryTheory MonoidalCategory TensorCat groupCohomology

open scoped Matrix

/-- The adjoint satisfies `⟪f x, y⟫ = ⟪x, f† y⟫`, for the inner products in which the summands of
the objects are orthonormal. The morphism `f` takes the vector `x` to `x ᵥ* VecG.mat f`. -/
theorem inner_dagger {G : Type v} [Group G] (ω : mulCocycles₃ G ℂˣ) {X Y : VecG ℂ ω} (f : X ⟶ Y)
    (x : X.ι → ℂ) (y : Y.ι → ℂ) : star (x ᵥ* VecG.mat f) ⬝ᵥ y =
      star x ⬝ᵥ (y ᵥ* VecG.mat ((vecGDagger ω).dagger f)) := by
  change _ = star x ⬝ᵥ (y ᵥ* (VecG.mat f).conjTranspose)
  rw [Matrix.star_vecMul, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]

/-- For an abelian 3-cocycle with values of absolute value one the category is a unitary braided
fusion category. -/
theorem isUnitaryBraidedFusion {G : Type v} [CommGroup G] [Finite G] (ζ : mulAbelianCocycles₃ G ℂˣ)
    (hω : ∀ a b c, ‖(ζ.1.1 a b c : ℂ)‖ = 1) (hc : ∀ a b, ‖(ζ.1.2 a b : ℂ)‖ = 1) :
    letI := vecGDagger (mulAbelianCocycles₃.toCocycle ζ)
    IsUnitaryBraidedFusion (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) :=
  have : VecG.IsUnitaryAbelianCocycle ζ := ⟨hω, hc⟩
  VecG.isUnitaryBraidedFusion

/-- The associator is unitary only for a cocycle with values of absolute value one. -/
theorem norm_eq_one {G : Type v} [Group G] [Finite G] (ω : mulCocycles₃ G ℂˣ)
    (h : letI := vecGDagger ω; IsUnitaryFusion (VecG ℂ ω)) (a b c : G) : ‖(ω.1 a b c : ℂ)‖ = 1 :=
  VecG.norm_eq_one_of_adjoint_associator_hom a b c (h.dagger_associator _ _ _)

/-- The adjoint of `i` times the identity is `-i` times the identity. -/
theorem dagger_I_smul {G : Type v} [Group G] (ω : mulCocycles₃ G ℂˣ) (X : VecG ℂ ω) :
    (vecGDagger ω).dagger (Complex.I • 𝟙 X) = -Complex.I • 𝟙 X := by
  rw [LinearMap.map_smulₛₗ, Complex.conj_I]
  exact congrArg (-Complex.I • ·) (VecG.adjoint_id X)

end Published3.VecGDaggerSanity

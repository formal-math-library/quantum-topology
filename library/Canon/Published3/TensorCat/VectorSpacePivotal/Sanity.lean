/-
Tests for the pivotal structure of finite-dimensional vector spaces.
-/
import Canon.Published3.TensorCat.VectorSpacePivotal

/-!
# Tests for the canonical pivotal structure of finite-dimensional vector spaces

The pivotal isomorphism evaluates functionals at a vector; it is the only pivotal structure of the
category. For it both traces of an endomorphism are its trace as a linear map, the dimension of a
space is its dimension as a vector space, and the category is spherical.
-/

namespace Published3.VectorSpacePivotal.Sanity

open CategoryTheory MonoidalCategory TensorCat

universe u

variable {K : Type u} [Field K]

/-- Value. The pivotal isomorphism sends a vector `v` to the evaluation at `v` of the functionals.
-/
theorem pivotalIso_eq_eval (V : FGModuleCat.{u} K) :
    ((vectorSpacePivotal K).pivotalIso V).hom.hom.hom = Module.Dual.eval K V :=
  rfl

/-- Property. Every pivotal structure of the category has these pivotal isomorphisms. -/
theorem eq_vectorSpacePivotal (P : PivotalCategoryB (FGModuleCat.{u} K)) :
    P = vectorSpacePivotal K := by
  have h : P.pivotalIso = (vectorSpacePivotal K).pivotalIso :=
    funext fun V => fgModuleCat_pivotalIso_eq V
  cases P
  cases h
  rfl

/-- Example. The right trace of an endomorphism is its trace as a linear map. -/
theorem rightTrace_eq {V : FGModuleCat.{u} K} (f : V ⟶ V) :
    @PivotalCategoryB.rightTrace _ _ _ _ (vectorSpacePivotal K) V f =
      LinearMap.trace K V f.hom.hom • 𝟙 (𝟙_ (FGModuleCat.{u} K)) :=
  fgModuleCat_loop_right K V f

/-- Example. The left trace of an endomorphism is its trace as a linear map. -/
theorem leftTrace_eq {V : FGModuleCat.{u} K} (f : V ⟶ V) :
    @PivotalCategoryB.leftTrace _ _ _ _ (vectorSpacePivotal K) V f =
      LinearMap.trace K V f.hom.hom • 𝟙 (𝟙_ (FGModuleCat.{u} K)) :=
  fgModuleCat_loop_left K V f

/-- Property. Finite-dimensional vector spaces form a spherical category. -/
theorem isSpherical : @IsSpherical (FGModuleCat.{u} K) _ _ _ (vectorSpacePivotal K) :=
  @fgModuleCat_isSpherical K _ (vectorSpacePivotal K)

/-- Value. The dimension of a space in the pivotal category is its dimension as a vector space. -/
theorem scalarDim_eq (V : FGModuleCat.{u} K) :
    @PivotalCategoryB.scalarDim _ _ _ _ K _ _ _ (vectorSpacePivotal K) V =
      (Module.finrank K V : K) :=
  @fgModuleCat_scalarDim K _ (vectorSpacePivotal K) V

/-- Value. The plane has dimension `2`. -/
theorem scalarDim_plane :
    @PivotalCategoryB.scalarDim _ _ _ _ ℚ _ _ _ (vectorSpacePivotal ℚ)
      (FGModuleCat.of ℚ (Fin 2 → ℚ)) = 2 := by
  rw [scalarDim_eq]
  simp

end Published3.VectorSpacePivotal.Sanity

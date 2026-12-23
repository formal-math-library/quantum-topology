import Canon.Published3.ModularExtension.Unitary
import Canon.Lemmas.Links3.ModularExtension.DimensionCriterion
import Canon.Lemmas.ModularExtension.Mext.Charge
import Canon.Lemmas.ModularExtension.VecG
import Canon.Lemmas.TensorCat.VecG.CentralCharge
import Canon.Lemmas.TensorCat.VecG.UnitaryFunctor
import Canon.ModularExtension.MugerMinimal

/-!
Tests for unitary modular extensions.
-/

namespace Published3

open CategoryTheory TensorCat TensorCat.VecG groupCohomology

universe v u v₁ v₂ u₁ u₂

/-- Example. The toric code, with the twists `1`, `1`, `1` and `-1`, is a unitary modular extension
of super vector spaces. -/
theorem isUnitaryExtension_sVecToToric :
    IsUnitaryExtension (pushforward (sVecToToric ℂ).toCocycleHom) (twist (toricCocycle ℂ)) where
  isMinimalExtension := isMinimalExtension_sVecToToric
  isUnitaryBraidedFusion := inferInstance
  isPositiveTwist := isPositiveTwist_twist _

/-- Non-example. The toric code is not a unitary modular extension of super vector spaces for its
ribbon structure with the twists `1`, `-1`, `-1` and `-1`: two of its simple objects have the
dimension `-1`. -/
theorem not_isUnitaryExtension_toricParityTwist :
    ¬ IsUnitaryExtension (pushforward (sVecToToric ℂ).toCocycleHom) toricParityTwist := fun h => by
  obtain ⟨r, hr, e⟩ := ((isPositiveTwist_iff_forall_simple _ _).1 h.isPositiveTwist).2
    (single ℂ _ (Multiplicative.ofAdd (1, 0))) inferInstance
  rw [ribbonScalarDim_toricParityTwist_single, map_neg, map_one] at e
  have : r = -1 := by exact_mod_cast e.symm
  linarith

/-- Non-example. The toric code is not a unitary modular extension of the category of vector spaces:
it is not the smallest one. -/
theorem not_isUnitaryExtension_ofSubsingleton :
    ¬ IsUnitaryExtension (pushforward (AbelianCocycleHom.ofSubsingleton
      (1 : mulAbelianCocycles₃ Unit ℂˣ) (toricCocycle ℂ)).toCocycleHom) (twist (toricCocycle ℂ)) :=
  fun h => not_isMinimalExtension_ofSubsingleton _ _ h.isMinimalExtension

/-- Non-example. The toric code is not a unitary modular extension of super vector spaces with the
adjoints for inner products that are not multiplicative. -/
theorem not_isUnitaryExtension_weightedDagger :
    ¬ @IsUnitaryExtension _ _ _ _ _ _ _ _ _ _ _ _ _ _ (weightedDaggerCategory _)
      (pushforward (sVecToToric ℂ).toCocycleHom) _ (twist (toricCocycle ℂ)) := fun h =>
  weightedAdjoint_tensorHom_ne (@IsUnitaryFusion.dagger_tensorHom _ _ _ _ _ _ (_)
    (@IsUnitaryBraidedFusion.toIsUnitaryFusion _ _ _ _ _ _ _ (_)
      (@IsUnitaryExtension.isUnitaryBraidedFusion _ _ _ _ _ _ _ _ _ _ _ _ _ _ (_) _ _ _ h))
    _ _ _ _ unitDiag unitDiag)

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- Property. A modular extension in the sense of `TensorCat.ModularExtension` is unitary for
exactly one ribbon structure. -/
theorem existsUnique_isUnitaryExtension (E : ModularExtension B) [RightRigidCategory E.carrier] :
    ∃! θ : 𝟭 E.carrier ≅ 𝟭 E.carrier, IsUnitaryExtension E.ι θ := by
  obtain ⟨θ, hθ⟩ := E.exists_isPositiveTwist
  exact ⟨θ, ⟨E.isMinimalExtension, inferInstance, hθ⟩, fun θ' h =>
    IsPositiveTwist.eq_of_isPremodular h.isPositiveTwist.1 hθ.1 h.isPositiveTwist hθ⟩

/-- Property. A unitary modular extension is one in the sense of `TensorCat.ModularExtension`. -/
theorem exists_modularExtension {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M]
    [MonoidalCategory M] [BraidedCategory M] [RightRigidCategory M] [IsFusion ℂ M]
    [DaggerCategory M] (ι : B ⥤ M) [ι.Braided] (θ : 𝟭 M ≅ 𝟭 M) (h : IsUnitaryExtension ι θ) :
    ∃ E : ModularExtension B, E.carrier = M ∧ HEq E.ι ι :=
  have := h.isUnitaryBraidedFusion
  have : IsUnitaryModular M := ⟨h.isMinimalExtension.hasTrivialMugerCenter⟩
  ⟨{ carrier := M, ι := ι, isMinimalExtension := h.isMinimalExtension }, rfl, HEq.rfl⟩

/-- Property. Let `C` be a unitary braided fusion category. An extension of `C` is unitary in this
sense exactly when it is a minimal modular extension in the sense of
`TensorCat.IsUnitaryMinimalModularExtension`, where a dimension takes the place of a centralizer,
and its ribbon structure is the one with positive dimensions. -/
theorem isUnitaryExtension_iff {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
    [DaggerCategory C] [IsUnitaryBraidedFusion C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
    [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M] [RightRigidCategory M] [IsFusion ℂ M]
    [DaggerCategory M] (ι : C ⥤ M) [ι.Braided] (θ : 𝟭 M ≅ 𝟭 M) : IsUnitaryExtension ι θ ↔
      IsUnitaryMinimalModularExtension ι ∧ IsPositiveTwist (RingHom.id ℂ) θ := by
  constructor
  · rintro ⟨h, h1, h2⟩
    have := h.additive
    have := h.linear
    have := h.full
    have := h.faithful
    exact ⟨⟨⟨h.hasTrivialMugerCenter⟩, ‹_›, ‹_›, ‹_›, ‹_›,
      (isMinimalExtension_iff_globalDim_eq ι h.hasTrivialMugerCenter).1 h⟩, h2⟩
  · rintro ⟨⟨h, _, _, _, _, h1⟩, h2⟩
    exact ⟨(isMinimalExtension_iff_globalDim_eq ι h.hasTrivialMugerCenter).2 h1, inferInstance, h2⟩

end Published3

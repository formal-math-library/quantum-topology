/-
Tests for the unit functor of a linear monoidal category.
-/
import Canon.Lemmas.BraidedDualizability.VectFunctorUnique
import Canon.Lemmas.Links3.TensorCat.UnitFunctor
import Canon.Lemmas.PrTensor.RepUnitProduct
import Canon.Published3.TensorCat.UnitFunctor

/-!
# Tests for the unit functor

* A vector space with a basis goes to the sum of copies of the unit object indexed by the basis.
* The functor is linear and preserves small colimits, and every monoidal functor with these two
  properties is monoidally isomorphic to it.
* The unit functor of the vector spaces is the identity, and that of the representations of a group
  gives every vector space the trivial action.
* The monoidal functor `V ↦ V ⊗ V` is not the unit functor of the vector spaces.
-/

namespace Published3.TensorCat.UnitFunctorSanity

open CategoryTheory Limits MonoidalCategory Opposite PrTensor

universe u

section

variable (k : Type u) [Field k] (A : Type (u + 1)) [Category.{u} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [HasCoproducts.{u} A]

/-- Value. A vector space with a basis goes to the sum of copies of the unit object indexed by the
basis. -/
theorem unitFunctor_obj_basis {ι : Type u} {V : ModuleCat.{u} k} (b : Module.Basis ι k V) :
    Nonempty ((unitFunctor k A).obj V ≅ ∐ fun _ : ι => 𝟙_ A) :=
  nonempty_leftAdjoint_obj_iso k (unitFunctorAdjunction k A) b

/-- Property. The unit functor is linear and preserves small colimits. -/
theorem unitFunctor_linear : (unitFunctor k A).Additive ∧ (unitFunctor k A).Linear k ∧
    PreservesColimitsOfSize.{u, u} (unitFunctor k A) :=
  isCocontinuousLinear_unitFunctor k A

variable [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{u, u} (tensorRight X)]

/-- Property. A monoidal functor from the vector spaces that is linear and preserves small colimits
is the unit functor, up to a monoidal isomorphism. -/
theorem exists_monoidal_iso_unitFunctor (F : ModuleCat.{u} k ⥤ A) [F.Monoidal]
    (hF : IsCocontinuousLinear k F) :
    ∃ e : F ≅ unitFunctor k A, NatTrans.IsMonoidal e.hom :=
  have := hF.1
  have := hF.2.1
  have := hF.2.2
  have := (isCocontinuousLinear_unitFunctor k A).1
  have := (isCocontinuousLinear_unitFunctor k A).2.1
  BraidedDualizability.exists_monoidal_natIso_of_moduleCat F (unitFunctor k A)

/-- Value. The isomorphism `𝟙 ≅ k ⊗ 𝟙` of the monoidal structure is the morphism that corresponds to
the vector `1` of `k`. -/
theorem unitFunctor_ε : Functor.LaxMonoidal.ε (unitFunctor k A) =
    ((Adjunction.ofIsRightAdjoint ((linearCoyoneda k A).obj (op (𝟙_ A)))).unit.app
      (ModuleCat.of k k)).hom (1 : k) :=
  ε_unitFunctor k A

end

section Vect

attribute [local instance] preservesColimits_tensorRight_moduleCat

/-- Example. The unit functor of the category of vector spaces is the identity, as a monoidal
functor. -/
theorem exists_monoidal_iso_id (k : Type u) [Field k] :
    ∃ e : 𝟭 (ModuleCat.{u} k) ≅ unitFunctor k (ModuleCat.{u} k), NatTrans.IsMonoidal e.hom :=
  exists_monoidal_iso_unitFunctor k _ (𝟭 _) ⟨inferInstance, inferInstance, inferInstance⟩

/-- Value. In the category of rational vector spaces the plane goes to the plane. -/
theorem unitFunctor_plane :
    Nonempty ((unitFunctor ℚ (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ (Fin 2 → ℚ)) ≅
      ModuleCat.of ℚ (Fin 2 → ℚ)) := by
  obtain ⟨e, -⟩ := exists_monoidal_iso_id.{0} ℚ
  exact ⟨(e.app _).symm⟩

/-- Non-example. The functor `V ↦ V ⊗ V` is monoidal, but it is not the unit functor of the rational
vector spaces: it sends the plane to a space of dimension four. -/
theorem isEmpty_square_iso :
    Nonempty (Functor.diag (ModuleCat.{0} ℚ) ⋙ tensor (ModuleCat.{0} ℚ)).Monoidal ∧
      IsEmpty (Functor.diag (ModuleCat.{0} ℚ) ⋙ tensor (ModuleCat.{0} ℚ) ≅
        unitFunctor ℚ (ModuleCat.{0} ℚ)) := by
  refine ⟨⟨inferInstance⟩, ⟨fun e => ?_⟩⟩
  obtain ⟨i⟩ := unitFunctor_plane
  have h := (e.app (ModuleCat.of ℚ (Fin 2 → ℚ)) ≪≫ i).toLinearEquiv.finrank_eq
  have h' : Module.finrank ℚ (TensorProduct ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)) =
    Module.finrank ℚ (Fin 2 → ℚ) := h
  simp [Module.finrank_tensorProduct] at h'

/-- Example. In the representations of a group the unit functor gives every vector space the trivial
action. -/
theorem nonempty_trivialFunctor_iso (k : Type u) [Field k] (G : Type) [Group G] :
    Nonempty (PrTensorLemmas.trivialFunctor k G ≅ unitFunctor k (Action (ModuleCat.{u} k) G)) :=
  have := (PrTensorLemmas.isPrTensor_action k G).preservesColimits_tensorRight
  have ⟨e, _⟩ := exists_monoidal_iso_unitFunctor k (Action (ModuleCat.{u} k) G)
    (PrTensorLemmas.trivialFunctor k G) (PrTensorLemmas.isCocontinuousLinear_trivialFunctor k G)
  ⟨e⟩

end Vect

end Published3.TensorCat.UnitFunctorSanity

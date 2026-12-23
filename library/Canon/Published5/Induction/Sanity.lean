/-
Tests of the induction functor to the equivariantization.
-/
import Canon.Lemmas.Published5.InductionAdjunction
import Canon.Lemmas.Published5.MonoidalComp
import Canon.Lemmas.Published5.TranslationAction
import Canon.Lemmas.TensorCat.Equivariantization
import Canon.Published5.Induction
import Canon.TensorCat.GroupAction.Examples
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.CategoryTheory.Retract
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests of the induction functor

* Induction is left and right adjoint to the functor that forgets the equivariant structure. The
  maps `Y ⟶ Ind Y ⟶ Y` of the two adjunctions compose to the order of the group.
* Every object `X` is a direct summand of `Ind X`. Every equivariant object `Y` is an equivariant
  direct summand of `Ind Y` when the order of the group is invertible.
* For the trivial action of the group with two elements on the rational vector spaces, the dimension
  of `Ind V` is twice that of `V`.
* For the translations of families of vector spaces indexed by the group, every value of `Ind X` has
  the sum of the dimensions of all values of `X` as dimension.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat

universe w v u

section General

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [HasFiniteBiproducts C] {T : GroupAction G C} [∀ g, (T.F g).Additive]

/-- Induction is left and right adjoint to the forgetful functor. The composite `Y ⟶ Ind Y ⟶ Y` of
the unit of one adjunction and the counit of the other is multiplication by the order of the group,
and the composite `X ⟶ Ind X ⟶ X` of the other two maps is the identity. -/
theorem exists_adjunctions :
    ∃ (a : Equivariant.forget T ⊣ induction T) (b : induction T ⊣ Equivariant.forget T),
      (∀ Y, a.unit.app Y ≫ b.counit.app Y = Nat.card G • 𝟙 Y) ∧
        ∀ X, b.unit.app X ≫ a.counit.app X = 𝟙 X := by
  have := Fintype.ofFinite G
  refine ⟨forgetAdjInduction, inductionAdjForget, fun Y => Equivariant.hom_ext ?_, fun X => ?_⟩
  · change (toInduction (𝟙 Y.obj)).1 ≫ (fromInduction (𝟙 Y.obj)).1 = (Nat.card G • 𝟙 Y : Y ⟶ Y).1
    rw [toInduction, fromInduction]
    have h1 (g : G) : ((Y.u g).inv ≫ (T.F g).map (𝟙 Y.obj)) ≫ (T.F g).map (𝟙 Y.obj) ≫
        (Y.u g).hom = 𝟙 Y.obj := by simp
    refine (lift_desc _ _).trans (Eq.trans ?_ ((Equivariant.forget T).map_nsmul).symm)
    rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_const, Finset.card_univ,
      Nat.card_eq_fintype_card]
    rfl
  · change (inductionInclusion X ≫ 𝟙 _) ≫ 𝟙 _ ≫ inductionCounit X = 𝟙 X
    rw [Category.comp_id, Category.id_comp, inductionInclusion, inductionCounit, Category.assoc,
      biproduct.ι_π_self_assoc, Iso.inv_hom_id_app]
    rfl

/-- Every object is a direct summand of the object that it induces. -/
theorem nonempty_retract (X : C) : Nonempty (Retract X ((induction T).obj X).obj) :=
  let ⟨a, b, _, h⟩ := exists_adjunctions (T := T)
  ⟨⟨b.unit.app X, a.counit.app X, h X⟩⟩

/-- When the order of the group is invertible in the field, every equivariant object is an
equivariant direct summand of the object that it induces. -/
theorem nonempty_retract_induction {k : Type*} [Field k] [Linear k C]
    [∀ g, Functor.Linear k (T.F g)] (hk : (Nat.card G : k) ≠ 0) (Y : Equivariant T) :
    Nonempty (Retract Y ((induction T).obj Y.obj)) :=
  let ⟨a, b, h, _⟩ := exists_adjunctions (T := T)
  ⟨⟨a.unit.app Y, (Nat.card G : k)⁻¹ • b.counit.app Y, by
    refine (Linear.comp_smul _ _ _ _ _ _).trans ((congrArg _ (h Y)).trans ?_)
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hk, one_smul]⟩⟩

end General

section Example

/-- For the trivial action of the group with two elements on finite dimensional rational vector
spaces, the dimension of the induced object is twice the dimension. -/
theorem finrank_induction_trivial (V : ModuleCat.{0} ℚ) [Module.Finite ℚ V] :
    Module.finrank ℚ ((induction (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))).obj V).obj =
      2 * Module.finrank ℚ V := by
  refine ((ModuleCat.biproductIsoPi fun _ : ℤˣ => V).toLinearEquiv.finrank_eq).trans ?_
  change Module.finrank ℚ (ℤˣ → V) = _
  rw [Module.finrank_pi_fintype]
  simp

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts in
/-- Let a finite group act by translations on the families of vector spaces that are indexed by it.
The family induced by `X` has at every element the sum of all values of `X`. -/
theorem finrank_induction_translation (G : Type) [Group G] [Fintype G]
    (X : Discrete G ⥤ ModuleCat.{0} ℚ) [∀ y, Module.Finite ℚ (X.obj y)] (x : G) :
    Module.finrank ℚ (((induction (translationAction G _)).obj X).obj.obj ⟨x⟩) =
      ∑ y, Module.finrank ℚ (X.obj ⟨y⟩) := by
  let E := (evaluation (Discrete G) (ModuleCat.{0} ℚ)).obj ⟨x⟩
  have : PreservesBiproductsOfShape G E :=
    preservesBiproductsOfShape_of_preservesProductsOfShape _
  refine ((E.mapBiproduct _ ≪≫ ModuleCat.biproductIsoPi _).toLinearEquiv.finrank_eq).trans ?_
  change Module.finrank ℚ (∀ g : G, X.obj ⟨g⁻¹ * x⟩) = _
  rw [Module.finrank_pi_fintype]
  exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight x)) _ _ fun g => rfl

end Example

end Published5

end

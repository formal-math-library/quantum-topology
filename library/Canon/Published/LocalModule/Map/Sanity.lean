/-
Tests for the braided functor on local modules induced by a braided functor.
-/
import Canon.Lemmas.TensorCat.ToricRep
import Canon.Published.LocalModule.Map

/-!
# Tests for the functor on local modules induced by a braided functor

* The underlying object of the image of a local module `M` is the image of `M`, on which the image of the
  algebra acts through the image of the action.
* The comparison isomorphism of the unit objects is the identity of the image of the algebra.
* The comparison isomorphisms of the tensor products are induced by those of the braided functor, and no
  other family of morphisms is.
* The functor carries the braiding to the braiding.
* In the toric code the algebra `𝟙 ⊕ e` satisfies the assumptions.
-/

namespace Published.LocalModule

namespace MapSanity

open CategoryTheory MonoidalCategory Limits MonObj TensorCat
open scoped Obj

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
variable (F : C ⥤ D) [F.Braided] {A : C} [MonObj A]

/-- Value. The underlying object of the image of a local module is the image of its underlying object. -/
theorem map_comp_forget : map F A ⋙ LocalMod.forget (F.obj A) = LocalMod.forget A ⋙ F :=
  rfl

/-- Value. The image of the algebra acts through the image of the action. -/
theorem map_obj_act (M : LocalMod A) :
    ((map F A).obj M).act = Functor.LaxMonoidal.μ F M.X A ≫ F.map M.act :=
  rfl

/-- Value. The identity functor does not change the action. -/
theorem map_id_obj_act (M : LocalMod A) : ((map (𝟭 C) A).obj M).act = M.act :=
  Category.id_comp _

variable [HasCoequalizers C] [HasCoequalizers D]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable [IsCommMonObj A] (hA : IsSeparableAlgebra A)

/-- Value. The comparison of the unit objects is the identity of the image of the algebra. -/
theorem ε_val : ((mapBraided F hA).toMonoidal.toLaxMonoidal.ε).1 = 𝟙 (F.obj A) := by
  change (λ_ (F.obj A)).inv ≫ η[F.obj A] ▷ F.obj A ≫ μ[F.obj A] = _
  rw [MonObj.one_mul, Iso.inv_hom_id]

/-- Property. The comparison of the tensor products is induced by that of the given functor. -/
theorem tensorπ_μ (M N : LocalMod A) :
    LocalMod.tensorπ ((map F A).obj M) ((map F A).obj N) ≫
        ((mapBraided F hA).toMonoidal.toLaxMonoidal.μ M N).1 =
      Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (LocalMod.tensorπ M N) :=
  (isLaxLift_map F hA).tensorπ_tensorIso M N

/-- Property. A morphism induced by the comparison of the given functor is the comparison of the tensor
products. -/
theorem eq_μ (M N : LocalMod A)
    (f : (map F A).obj M ⊗ (map F A).obj N ⟶ (map F A).obj (M ⊗ N))
    (h : LocalMod.tensorπ ((map F A).obj M) ((map F A).obj N) ≫ f.1 =
      Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (LocalMod.tensorπ M N)) :
    f = (mapBraided F hA).toMonoidal.toLaxMonoidal.μ M N := by
  apply LocalMod.hom_ext
  rw [← cancel_epi (LocalMod.tensorπ ((map F A).obj M) ((map F A).obj N)), h]
  exact (tensorπ_μ F hA M N).symm

/-- Property. The comparison carries the braiding of the images to the image of the braiding. -/
theorem μ_braiding (M N : LocalMod A) :
    (mapBraided F hA).toMonoidal.toLaxMonoidal.μ M N ≫ (map F A).map (β_ M N).hom =
      (β_ ((map F A).obj M) ((map F A).obj N)).hom ≫
        (mapBraided F hA).toMonoidal.toLaxMonoidal.μ N M :=
  (mapBraided F hA).braided M N

/-- Example. In the toric code the algebra `𝟙 ⊕ e` is commutative and separable. -/
theorem isSeparableAlgebra_chargeAlg : IsSeparableAlgebra ToricRep.chargeAlg :=
  ⟨ToricRep.permSection _, ToricRep.permSection_comp_mul _, ToricRep.whiskerLeft_permSection _,
    ToricRep.permSection_whiskerRight _⟩

end MapSanity

end Published.LocalModule

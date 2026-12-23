/-
The braided functor on local modules induced by a braided functor.
-/
import Canon.Lemmas.Links.LocalModule.LaxLift
import Canon.Lemmas.Links.LocalModule.SplitTensor
import Canon.TensorCat.SeparableAlgebra
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# The functor on local modules induced by a braided functor

A braided functor `F : C ⥤ D` sends a commutative algebra `A` of `C` to a commutative algebra `F A`
of `D`, and a local module over `A` to a local module over `F A`. If `A` is separable, the resulting
functor is braided for the tensor products over `A` and over `F A`.

* `Published.LocalModule.map` is the functor from local modules over `A` to those over `F A`.
* `Published.LocalModule.mapBraided` is its braided structure.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory BraidedCategory Limits TensorCat
open scoped Obj

namespace Published.LocalModule

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

section Functor

variable (F : C ⥤ D) [F.LaxBraided] (A : C) [MonObj A]

variable {A} in
/-- The image of a morphism of modules commutes with the actions of `F A`. -/
theorem map_intertwine {M N : LocalMod A} (f : M ⟶ N) :
    (Functor.LaxMonoidal.μ F M.X A ≫ F.map M.act) ≫ F.map f.1 =
      F.map f.1 ▷ F.obj A ≫ Functor.LaxMonoidal.μ F N.X A ≫ F.map N.act := by
  rw [Category.assoc, ← F.map_comp, f.2, F.map_comp, Functor.LaxMonoidal.μ_natural_left_assoc]

/-- The functor from local modules over `A` to local modules over `F A` that sends `M` to `F M`, on
which `F A` acts by the image `F M ⊗ F A ⟶ F (M ⊗ A) ⟶ F M` of the action of `A`. -/
def map : LocalMod A ⥤ LocalMod (F.obj A) where
  obj M :=
    { X := F.obj M.X
      act := Functor.LaxMonoidal.μ F M.X A ≫ F.map M.act
      act_one := by simp [← F.map_comp, M.act_one]
      act_mul := by
        rw [Functor.obj.μ_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp, M.act_mul, F.map_comp,
          F.map_comp, comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
          Functor.LaxMonoidal.associativity_inv_assoc]
      act_local := by
        rw [← Functor.LaxBraided.braided_assoc, ← Functor.LaxBraided.braided_assoc, ← F.map_comp,
          ← F.map_comp, M.act_local] }
  map f := ⟨F.map f.1, map_intertwine F f⟩
  map_id M := LocalMod.hom_ext (F.map_id _)
  map_comp f g := LocalMod.hom_ext (F.map_comp _ _)

end Functor

variable {A : C} [MonObj A]
variable [HasCoequalizers C] [HasCoequalizers D]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable (F : C ⥤ D) [F.Braided] [IsCommMonObj A]

/-- The underlying object of the image of a local module is lax monoidal. -/
noncomputable instance mapForgetLaxMonoidal :
    (map F A ⋙ LocalMod.forget (F.obj A)).LaxMonoidal :=
  inferInstanceAs (LocalMod.forget A ⋙ F).LaxMonoidal

omit [HasCoequalizers C] [HasCoequalizers D]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsCommMonObj A] in
/-- A morphism out of `F M ⊗ F N` that does not see on which factor `F A` acts coequalizes the images
of the two actions of `A` on `M ⊗ N`. -/
theorem map_act_δ (M N : LocalMod A) {Z : D} (p : F.obj M.X ⊗ F.obj N.X ⟶ Z)
    (h : (Functor.LaxMonoidal.μ F M.X A ≫ F.map M.act) ▷ F.obj N.X ≫ p =
      (α_ (F.obj M.X) (F.obj A) (F.obj N.X)).hom ≫ F.obj M.X ◁ ((β_ (F.obj A) (F.obj N.X)).hom ≫
        Functor.LaxMonoidal.μ F N.X A ≫ F.map N.act) ≫ p) :
    F.map (M.act ▷ N.X) ≫ Functor.OplaxMonoidal.δ F M.X N.X ≫ p =
      F.map ((α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act)) ≫
        Functor.OplaxMonoidal.δ F M.X N.X ≫ p := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ F (M.X ⊗ A) N.X),
    ← cancel_epi (Functor.LaxMonoidal.μ F M.X A ▷ F.obj N.X)]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc, Functor.Monoidal.μ_δ_assoc,
    ← comp_whiskerRight_assoc, h, F.map_comp, Category.assoc,
    Functor.LaxMonoidal.associativity_assoc, ← Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.Monoidal.μ_δ_assoc, ← whiskerLeft_comp_assoc, F.map_comp,
    Functor.LaxBraided.braided_assoc]

/-- For a separable algebra `A` the functor preserves the tensor products over `A`. -/
theorem isLaxLift_map (hA : IsSeparableAlgebra A) : IsLaxLift (map F A) := by
  refine .mk (fun M N => ?_) (fun M N => ?_) (fun M N => ?_) ?_
  · change (Functor.LaxMonoidal.μ F M.X A ≫ F.map M.act) ▷ F.obj N.X ≫
        Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (LocalMod.tensorπ M N) =
      (α_ (F.obj M.X) (F.obj A) (F.obj N.X)).hom ≫ F.obj M.X ◁ ((β_ (F.obj A) (F.obj N.X)).hom ≫
        Functor.LaxMonoidal.μ F N.X A ≫ F.map N.act) ≫
        Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (LocalMod.tensorπ M N)
    rw [← Functor.LaxBraided.braided_assoc, ← F.map_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp, comp_whiskerRight,
      Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp,
      LocalMod.tensorπ_condition, F.map_comp, Functor.LaxMonoidal.associativity_assoc]
  · change (Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (LocalMod.tensorπ M N)) ▷ F.obj A ≫
        Functor.LaxMonoidal.μ F (M ⊗ N).X A ≫ F.map (M ⊗ N).act =
      (α_ (F.obj M.X) (F.obj N.X) (F.obj A)).hom ≫ F.obj M.X ◁ (Functor.LaxMonoidal.μ F N.X A ≫
        F.map N.act) ≫ Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (LocalMod.tensorπ M N)
    rw [comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp,
      LocalMod.tensorπ_act, F.map_comp, Functor.LaxMonoidal.associativity_assoc,
      MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp]
  · have : IsIdempotentComplete C := by
      rw [← Idempotents.isIdempotentComplete_iff_opposite,
        Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
      infer_instance
    have := hasSplitCoequalizer_tensor hA M N
    have hc : IsColimit (Cofork.ofπ (F.map (LocalMod.tensorπ M N)) _) :=
      isColimitOfHasCoequalizerOfPreservesColimit F (M.act ▷ N.X)
        ((α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act))
    have : Epi (F.map (LocalMod.tensorπ M N)) := epi_of_isColimit_cofork hc
    obtain ⟨g, hg⟩ := Cofork.IsColimit.desc' hc _
      (map_act_δ F M N _ (LocalMod.tensorπ_condition ((map F A).obj M) ((map F A).obj N)))
    have : Epi (compTensor (map F A) M N) :=
      epi_comp (Functor.LaxMonoidal.μ F M.X N.X) (F.map (LocalMod.tensorπ M N))
    exact isIso_of_epi _ (compTensor (map F A) M N) (tensorπ_descTensor _ _) (g := g)
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hg).trans (Functor.Monoidal.μ_δ_assoc F _ _ _)))
  · change IsIso ((λ_ (F.obj A)).inv ≫ MonObj.one ▷ F.obj A ≫ MonObj.mul)
    rw [MonObj.one_mul, Iso.inv_hom_id]
    infer_instance

/-- The *braided structure* on the functor `M ↦ F M` from local modules over a separable commutative
algebra `A` to local modules over `F A`: the isomorphism `F M ⊗_{F A} F N ≅ F (M ⊗_A N)` is induced by
the comparison `F M ⊗ F N ≅ F (M ⊗ N)`.

See more: standard textbooks
Convention: as for the tensor products over `A` and `F A`, the ambient categories have coequalizers and tensoring preserves them; for fusion categories this holds. -/
@[instance_reducible]
noncomputable def mapBraided (hA : IsSeparableAlgebra A) : (map F A).Braided :=
  (isLaxLift_map F hA).braided fun M N => by
    change (Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (LocalMod.tensorπ M N)) ≫
        F.map (β_ M N).hom.1 = (β_ (F.obj M.X) (F.obj N.X)).hom ≫
        Functor.LaxMonoidal.μ F N.X M.X ≫ F.map (LocalMod.tensorπ N M)
    have h : LocalMod.tensorπ M N ≫ (β_ M N).hom.1 = (β_ M.X N.X).hom ≫ LocalMod.tensorπ N M :=
      LocalMod.tensorπ_braiding M N
    rw [Category.assoc, ← F.map_comp, h, F.map_comp, Functor.LaxBraided.braided_assoc]

end Published.LocalModule

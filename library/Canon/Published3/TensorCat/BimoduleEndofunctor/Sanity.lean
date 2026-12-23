/-
Sanity checks for the central object of a bimodule endofunctor.
-/
import Canon.Lemmas.TensorCat.KongZheng.Identity.Evaluation
import Canon.Published3.TensorCat.BimoduleEndofunctor

/-!
# The central object of a bimodule endofunctor: checks

Every object of the Drinfeld centre is the central object of a bimodule endofunctor, namely of
tensoring with it.  The identity functor gives the unit of the centre, the composite of two
endofunctors the tensor product of their objects, and an endofunctor is tensoring with its
object.  For a linear category the object is the one that the library uses in the equivalence of
the category of bimodule endofunctors with the centre.
-/

namespace Published3.DrinfeldCenter

open CategoryTheory MonoidalCategory TensorCat Limits
open Functor.LaxRightLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe w v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Every object of the centre is, up to isomorphism, that of a bimodule endofunctor. -/
theorem exists_iso_ofBimoduleEndofunctor (z : DrinfeldCenter C) :
    ∃ (F : C ⥤ C) (_ : F.LeftLinear C) (_ : F.RightLinear C)
      (middle : ∀ U V W : C, F.map (α_ U V W).hom ≫ δₗ F U (V ⊗ W) ≫ U ◁ δᵣ F V W =
        δᵣ F (U ⊗ V) W ≫ δₗ F U V ▷ W ≫ (α_ U (F.obj V) W).hom),
      Nonempty (ofBimoduleEndofunctor F middle ≅ z) := by
  refine ⟨tensorLeft ((DrinfeldCenter.forget C).obj z), RegularEnd.leftLinearTensorLeft z,
    RegularEnd.rightLinearTensorLeft _, fun U V W => ?_,
    ⟨RegularEnd.isoOfComm (ρ_ ((DrinfeldCenter.forget C).obj z)) fun U => ?_⟩⟩
  · change _ ◁ (α_ U V W).hom ≫ (RegularEnd.swapIso z U (V ⊗ W)).hom ≫ U ◁ (α_ _ V W).inv =
      (α_ _ (U ⊗ V) W).inv ≫ (RegularEnd.swapIso z U V).hom ▷ W ≫ (α_ U _ W).hom
    simp only [RegularEnd.swapIso_hom, comp_whiskerRight, Category.assoc]
    monoidal
  · change (ρ_ ((DrinfeldCenter.forget C).obj z)).hom ▷ U ≫ (DrinfeldCenter.halfBraiding z U).hom =
      (((α_ _ _ _).hom ≫ _ ◁ (λ_ U).hom) ≫ _ ◁ (ρ_ U).inv ≫
        (RegularEnd.swapIso z U (𝟙_ C)).hom) ≫ U ◁ (ρ_ ((DrinfeldCenter.forget C).obj z)).hom
    simp only [RegularEnd.swapIso_hom, Category.assoc]
    monoidal

end General

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]

/-- For a linear category the object is that of the equivalence of the library. -/
theorem ofBimoduleEndofunctor_eq_toCenter (F : BimoduleFunctor k C C C C) :
    ofBimoduleEndofunctor F.toFunctor F.middle = RegularEnd.toCenter F :=
  rfl

/-- The identity functor gives the unit of the centre. -/
theorem nonempty_iso_unit :
    Nonempty (ofBimoduleEndofunctor (BimoduleFunctor.id k C C C).toFunctor
      (BimoduleFunctor.id k C C C).middle ≅ 𝟙_ (DrinfeldCenter C)) := by
  refine ⟨(RegularEnd.isoOfComm (X := 𝟙_ (DrinfeldCenter C)) (Y := ofBimoduleEndofunctor
    (BimoduleFunctor.id k C C C).toFunctor (BimoduleFunctor.id k C C C).middle)
    (Iso.refl (𝟙_ C)) fun U => ?_).symm⟩
  change 𝟙 (𝟙_ C) ▷ U ≫ ((𝟙 _ ≫ (λ_ U).hom) ≫ (ρ_ U).inv ≫ 𝟙 _) =
    (DrinfeldCenter.halfBraiding (𝟙_ (DrinfeldCenter C)) U).hom ≫ U ◁ 𝟙 (𝟙_ C)
  rw [DrinfeldCenter.halfBraiding_unit]
  simp

/-- The composite of two endofunctors gives the tensor product of their objects. -/
theorem nonempty_iso_comp (F G : BimoduleFunctor k C C C C) :
    Nonempty (ofBimoduleEndofunctor (F.comp G).toFunctor (F.comp G).middle ≅
      ofBimoduleEndofunctor G.toFunctor G.middle ⊗ ofBimoduleEndofunctor F.toFunctor F.middle) :=
  ⟨(RegularEnd.evalTensorIso G F).symm⟩

end Linear

end Published3.DrinfeldCenter

/-
The Drinfeld centres of a category and of its dual category are tensor equivalent.
-/
import Canon.CategoryTheory.Monoidal.StrongMonoidalFunctor
import Canon.Lemmas.TensorCat.DoubleCentralizer.DoubleDual
import Canon.Lemmas.TensorCat.DoubleCentralizer.Equivalence
import Canon.Published.TensorCategory.CentralAction
import Canon.TensorCat.DrinfeldCenter.MonoidalOpposite

/-!
# The centre of the dual category

Let `C` be a multitensor category and `M` a module category over `C`. The objects of the Drinfeld
centre of `C` act on `M` by functors `Z ⊙ₗ -` that are objects of the Drinfeld centre of the dual
category `TensorCat.ModuleEnd k C M`. The isomorphisms `Z ⊙ₗ Z' ⊙ₗ m ≅ (Z ⊗ Z') ⊙ₗ m` of the action
take composites of these functors to tensor products. If `C` is its own double dual with respect to
`M`, this is a tensor equivalence of the two centres.

* `Published.TensorCategory.centreToDualCentre k C M`: the tensor equivalence.
-/

noncomputable section

namespace Published.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w v₁ u₁ v₂ u₂

section General

variable (k : Type w) [Ring k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

/-- The isomorphism in the Drinfeld centre of a monoidal category `D` that is given by an
isomorphism of the underlying objects of `D` which commutes with the half-braidings. -/
def centralIso {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {X Y : DrinfeldCenter D}
    (e : (DrinfeldCenter.forget D).obj X ≅ (DrinfeldCenter.forget D).obj Y)
    (h : ∀ U : D, e.hom ▷ U ≫ (DrinfeldCenter.halfBraiding Y U).hom =
      (DrinfeldCenter.halfBraiding X U).hom ≫ U ◁ e.hom) : X ≅ Y :=
  haveI : IsIso (Center.Hom.f (DrinfeldCenter.homMk e.hom h)) := inferInstanceAs (IsIso e.hom)
  Center.isoMk (DrinfeldCenter.homMk e.hom h)

/-- The tensor functor from the Drinfeld centre of `C` to the Drinfeld centre of the dual category
that sends a central object to its action on `M`. Its tensor structure is that of the action: the
isomorphisms `Z ⊙ₗ Z' ⊙ₗ m ≅ (Z ⊗ Z') ⊙ₗ m` and `m ≅ 𝟙 ⊙ₗ m`. -/
def centralActionFunctor :
    StrongMonoidalFunctor (DrinfeldCenter C) (DrinfeldCenter (ModuleEnd k C M)) where
  obj := centralAction k M
  map f := DrinfeldCenter.homMk
    ⟨(curriedAction C M).map ((DrinfeldCenter.forget C).map f), (centerMap k M f).2⟩
    (fun U => ModuleEnd.hom_ext fun m =>
      μₗ_naturality_left U.toFunctor ((DrinfeldCenter.forget C).map f) m)
  map_id Z := DrinfeldCenter.hom_ext (ModuleEnd.hom_ext fun m =>
    id_actionHomLeft ((DrinfeldCenter.forget C).obj Z) m)
  map_comp f g := DrinfeldCenter.hom_ext (ModuleEnd.hom_ext fun m =>
    comp_actionHomLeft ((DrinfeldCenter.forget C).map f) ((DrinfeldCenter.forget C).map g) m)
  core :=
    { εIso := centralIso (centerUnitIso k M) fun U => ModuleEnd.hom_ext fun m => by
        change (λₗ (U.toFunctor.obj m)).inv ≫ μₗ U.toFunctor (𝟙_ C) m =
          (𝟙 _ ≫ 𝟙 _) ≫ U.toFunctor.map (λₗ m).inv
        simp
      μIso := fun X Y => centralIso (centerTensorIso k M X Y) fun U => ModuleEnd.hom_ext fun m => by
        change (αₗ X.1 Y.1 (U.toFunctor.obj m)).inv ≫ μₗ U.toFunctor (X.1 ⊗ Y.1) m =
          (𝟙 _ ≫ X.1 ⊴ₗ μₗ U.toFunctor Y.1 m ≫ 𝟙 _ ≫ μₗ U.toFunctor X.1 (Y.1 ⊙ₗ m) ≫ 𝟙 _) ≫
            U.toFunctor.map (αₗ X.1 Y.1 m).inv
        simp
      μIso_hom_natural_left := fun f X => DrinfeldCenter.hom_ext
        (Functor.LaxMonoidal.μ_natural_left (DoubleCentralizer.toModuleEnd k C M) f X)
      μIso_hom_natural_right := fun X f => DrinfeldCenter.hom_ext
        (Functor.LaxMonoidal.μ_natural_right (DoubleCentralizer.toModuleEnd k C M) X f)
      associativity := fun X Y Z => DrinfeldCenter.hom_ext
        (Functor.LaxMonoidal.associativity (DoubleCentralizer.toModuleEnd k C M) X Y Z)
      left_unitality := fun X => DrinfeldCenter.hom_ext
        (Functor.LaxMonoidal.left_unitality (DoubleCentralizer.toModuleEnd k C M) X)
      right_unitality := fun X => DrinfeldCenter.hom_ext
        (Functor.LaxMonoidal.right_unitality (DoubleCentralizer.toModuleEnd k C M) X) }

end General

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] (M : Type u₂) [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]
  [∀ X : C, PreservesFiniteColimits (actionLeft M X)] [(doubleDualFunctor k C M).IsEquivalence]

/-- The functor from the Drinfeld centre of `C` to that of the dual category is an equivalence. -/
theorem isEquivalence_centralActionFunctor :
    (centralActionFunctor k C M).toFunctor.IsEquivalence := by
  have : (DrinfeldCenter.toMonoidalOpposite (ModuleEnd k C M)).IsEquivalence :=
    (DrinfeldCenter.mopEquivalence (ModuleEnd k C M)).isEquivalence_functor
  have : ((centralActionFunctor k C M).toFunctor ⋙
      DrinfeldCenter.toMonoidalOpposite (ModuleEnd k C M)).IsEquivalence :=
    DoubleCentralizer.isDoubleCentralizer_of_isEquivalence.isEquivalence_centerFunctor
  exact Functor.isEquivalence_of_comp_right _
    (DrinfeldCenter.toMonoidalOpposite (ModuleEnd k C M))

/-- **The tensor equivalence between the Drinfeld centres of `C` and of the dual category** of `C`
with respect to a module category `M`. It sends a central object `Z` to the functor
`Z ⊙ₗ - : M ⥤ M`, which is a module functor and commutes with every module functor `U : M ⥤ M`. Its
tensor structure is that of the action: the isomorphisms `Z ⊙ₗ Z' ⊙ₗ m ≅ (Z ⊗ Z') ⊙ₗ m` and
`m ≅ 𝟙 ⊙ₗ m`.

See more: egno-tensor-categories p.184
Convention: half-braidings are `Z ⊗ U ≅ U ⊗ Z`, and the tensor product `F ⊗ G` of module functors is `F ∘ G`; `M` is any module category for which the canonical functor to the double dual is an equivalence, which Theorem 7.12.11 says of the exact faithful ones. -/
def centreToDualCentre [MonoidalPreadditive C] [MonoidalLinear k C] :
    {Φ : StrongMonoidalFunctor (DrinfeldCenter C) (DrinfeldCenter (ModuleEnd k C M)) //
      letI := Φ.core.toMonoidal
      IsTensorFunctor k Φ.toFunctor ∧ Φ.toFunctor.IsEquivalence} :=
  have h := isEquivalence_centralActionFunctor k C M
  ⟨centralActionFunctor k C M,
    ⟨⟨fun {_ _ f g} => DrinfeldCenter.hom_ext (ModuleEnd.hom_ext fun m =>
        ActionLinear.add_actionHomLeft (k := k) f.f g.f m)⟩,
      ⟨fun f r => DrinfeldCenter.hom_ext (ModuleEnd.hom_ext fun m =>
        ActionLinear.smul_actionHomLeft r f.f m)⟩,
      inferInstance, inferInstance, inferInstance⟩, h⟩

end Published.TensorCategory

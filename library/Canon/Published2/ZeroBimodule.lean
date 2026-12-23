/-
The zero bimodule category between two finite tensor categories.
-/
import Canon.TensorCat.TC.Bicategory
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The zero bimodule category

The zero category, with one object and one morphism, is a finite bimodule category between any two
finite tensor categories. Between two finite bimodule categories there is the zero functor, which
sends every object to a zero object. Up to isomorphism it is the only bimodule functor to the zero
bimodule category and the only one from it.

## Main definitions

* `Published2.ZeroBimodule.ZeroCategory`: the zero category.
* `Published2.ZeroBimodule.zero C D`: the zero bimodule category between `C` and `D`.
* `Published2.ZeroBimodule.zeroFunctor M N`: the zero bimodule functor from `M` to `N`.
-/

namespace Published2.ZeroBimodule

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

/-- The zero category: it has one object and one morphism, so that the object is a zero object.

See more: standard textbooks -/
def ZeroCategory : Type u := ULiftHom.{v} (Codiscrete PUnit.{u + 1})

namespace ZeroCategory

instance category : Category.{v} ZeroCategory.{v, u} :=
  ULiftHom.category

instance uniqueHom (X Y : ZeroCategory.{v, u}) : Unique (X ⟶ Y) :=
  inferInstanceAs (Unique (ULift Unit))

instance unique : Unique ZeroCategory.{v, u} :=
  ⟨⟨ULiftHom.objUp ⟨⟨⟩⟩⟩, fun _ => rfl⟩

instance preadditive : Preadditive ZeroCategory.{v, u} where
  homGroup _ _ := inferInstanceAs (AddCommGroup (ULift.{v} Unit))
  add_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  comp_add _ _ _ _ _ _ := Subsingleton.elim _ _

instance linear (k : Type w) [Semiring k] : Linear k ZeroCategory.{v, u} where
  homModule _ _ := inferInstanceAs (Module k (ULift.{v} Unit))
  smul_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  comp_smul _ _ _ _ _ _ := Subsingleton.elim _ _

/-- The object of the zero category is a zero object. -/
theorem isZero (X : ZeroCategory.{v, u}) : IsZero X :=
  ⟨fun _ => ⟨inferInstance⟩, fun _ => ⟨inferInstance⟩⟩

instance hasLimitsOfShape (J : Type*) [Category* J] : HasLimitsOfShape J ZeroCategory.{v, u} where
  has_limit _ := ⟨⟨⟨⟨default, { app := fun _ => default }⟩, { lift := fun _ => default }⟩⟩⟩

instance hasColimitsOfShape (J : Type*) [Category* J] :
    HasColimitsOfShape J ZeroCategory.{v, u} where
  has_colimit _ := ⟨⟨⟨⟨default, { app := fun _ => default }⟩, { desc := fun _ => default }⟩⟩⟩

instance abelian : Abelian ZeroCategory.{v, u} where
  has_finite_products := ⟨fun _ => inferInstance⟩
  has_kernels := ⟨inferInstance⟩
  has_cokernels := ⟨inferInstance⟩
  normalMonoOfMono _ _ := ⟨⟨default, default, Subsingleton.elim _ _,
    ⟨fun _ => default, fun _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩⟩⟩
  normalEpiOfEpi _ _ := ⟨⟨default, default, Subsingleton.elim _ _,
    ⟨fun _ => default, fun _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩⟩⟩

instance isFiniteAbelian (k : Type w) [Field k] : IsFiniteAbelian k ZeroCategory.{v, u} where
  abelian := ⟨abelian, rfl⟩
  finite_hom _ _ := inferInstanceAs (Module.Finite k (ULift.{v} Unit))
  hasFiniteLength X := .zero X (isZero X)
  enoughProjectives := ⟨fun X => ⟨{ p := X
                                    projective := ⟨fun _ _ _ => ⟨default, Subsingleton.elim _ _⟩⟩
                                    f := 𝟙 X }⟩⟩
  finite_simples := ⟨0, Fin.elim0, fun i => i.elim0,
    fun X _ => (Simple.not_isZero X (isZero X)).elim⟩

instance leftAction (C : Type*) [Category* C] [MonoidalCategory C] :
    MonoidalLeftAction C ZeroCategory.{v, u} where
  actionObj _ X := X
  actionHomLeft _ X := 𝟙 X
  actionHomRight _ _ _ f := f
  actionAssocIso _ _ X := Iso.refl X
  actionUnitIso X := Iso.refl X

instance rightAction (C : Type*) [Category* C] [MonoidalCategory C] :
    MonoidalRightAction C ZeroCategory.{v, u} where
  actionObj X _ := X
  actionHomRight X _ _ _ := 𝟙 X
  actionHomLeft f _ := f
  actionAssocIso X _ _ := Iso.refl X
  actionUnitIso X := Iso.refl X

end ZeroCategory

variable {k : Type w} [Field k]

/-- A functor all of whose values are zero objects is right exact and linear. -/
theorem isRightExactLinear_of_isZero {A B : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
    [Category.{v} B] [Preadditive B] [Linear k B] (F : A ⥤ B) (h : ∀ X, IsZero (F.obj X)) :
    IsRightExactLinear k F :=
  ⟨⟨(h _).eq_of_src _ _⟩, ⟨fun _ _ => (h _).eq_of_src _ _⟩,
    ⟨fun _ _ _ => ⟨⟨fun _ => ⟨fun _ => (h _).to_ _, fun _ _ => (h _).eq_of_src _ _,
      fun _ _ _ => (h _).eq_of_src _ _⟩⟩⟩⟩⟩

/-- The zero bimodule category between two finite tensor categories `C` and `D`: the zero category,
on which `C` and `D` act in the only possible way.

See more: standard textbooks -/
def zero (C D : FinTensorCat.{w, v, u} k) : FinBimodCat k C D where
  carrier := ZeroCategory.{v, u}
  bimodule :=
    { middleAssocIso := fun _ X _ => Iso.refl X
      middleAssocIso_hom_naturality := fun _ _ _ => Subsingleton.elim _ _
      pentagon_left := fun _ _ _ _ => Subsingleton.elim _ _
      pentagon_right := fun _ _ _ _ => Subsingleton.elim _ _
      triangle_left := fun _ _ => Subsingleton.elim _ _
      triangle_right := fun _ _ => Subsingleton.elim _ _ }
  isFiniteAbelian := inferInstance
  leftAction_bilinear := ⟨fun _ => isRightExactLinear_of_isZero _ fun _ => ZeroCategory.isZero _,
    fun _ => isRightExactLinear_of_isZero _ fun _ => ZeroCategory.isZero _⟩
  rightAction_bilinear := ⟨fun _ => isRightExactLinear_of_isZero _ fun _ => ZeroCategory.isZero _,
    fun _ => isRightExactLinear_of_isZero _ fun _ => ZeroCategory.isZero _⟩

variable {C D : FinTensorCat.{w, v, u} k}

/-- A finite bimodule category has a zero object. -/
theorem exists_isZero (N : FinBimodCat k C D) : ∃ z : N.carrier, IsZero z := by
  obtain ⟨_, -⟩ := N.isFiniteAbelian.abelian
  exact HasZeroObject.zero

/-- The left action sends zero objects to zero objects. -/
theorem isZero_left (N : FinBimodCat k C D) (c : C.carrier) {z : N.carrier} (hz : IsZero z) :
    IsZero (c ⊙ₗ z) :=
  have := (N.leftAction_bilinear.1 c).1
  ((MonoidalLeftAction.curriedAction C.carrier N.carrier).obj c).map_isZero hz

/-- The right action sends zero objects to zero objects. -/
theorem isZero_right (N : FinBimodCat k C D) {z : N.carrier} (hz : IsZero z) (d : D.carrier) :
    IsZero (z ⊙ᵣ d) :=
  have := (N.rightAction_bilinear.1 d).1
  ((MonoidalRightAction.curriedAction D.carrier N.carrier).obj d).map_isZero hz

/-- The zero functor between two finite bimodule categories: it sends every object to one zero
object, and commutes with the two actions in the only possible way. For the zero bimodule category
as the target or as the source, it is the only bimodule functor up to isomorphism.

See more: standard textbooks
Convention: the zero object is chosen; another choice gives an isomorphic functor. -/
noncomputable def zeroFunctor (M N : FinBimodCat k C D) : M ⟶ N :=
  let z := (exists_isZero N).choose
  have hz : IsZero z := (exists_isZero N).choose_spec
  { toFunctor := (Functor.const M.carrier).obj z
    leftLinear :=
      { μₗ := fun c _ => (isZero_left N c hz).to_ z
        μₗ_naturality_left := fun _ _ => (isZero_left N _ hz).eq_of_src _ _
        μₗ_naturality_right := fun _ _ _ _ => (isZero_left N _ hz).eq_of_src _ _
        μₗ_associativity := fun _ _ _ => (isZero_left N _ hz).eq_of_src _ _
        μₗ_unitality := fun _ => (isZero_left N _ hz).eq_of_src _ _
        δₗ := fun c _ => hz.to_ (c ⊙ₗ z)
        δₗ_naturality_left := fun _ _ => hz.eq_of_src _ _
        δₗ_naturality_right := fun _ _ _ _ => hz.eq_of_src _ _
        δₗ_associativity := fun _ _ _ => hz.eq_of_src _ _
        δₗ_unitality_inv := fun _ => hz.eq_of_src _ _
        μₗ_comp_δₗ := fun _ _ => (isZero_left N _ hz).eq_of_src _ _
        δₗ_comp_μₗ := fun _ _ => hz.eq_of_src _ _ }
    rightLinear :=
      { μᵣ := fun _ d => (isZero_right N hz d).to_ z
        μᵣ_naturality_right := fun _ _ _ _ => (isZero_right N hz _).eq_of_src _ _
        μᵣ_naturality_left := fun _ _ => (isZero_right N hz _).eq_of_src _ _
        μᵣ_associativity := fun _ _ _ => (isZero_right N hz _).eq_of_src _ _
        μᵣ_unitality := fun _ => (isZero_right N hz _).eq_of_src _ _
        δᵣ := fun _ d => hz.to_ (z ⊙ᵣ d)
        δᵣ_naturality_right := fun _ _ _ _ => hz.eq_of_src _ _
        δᵣ_naturality_left := fun _ _ => hz.eq_of_src _ _
        δᵣ_associativity := fun _ _ _ => hz.eq_of_src _ _
        δᵣ_unitality_inv := fun _ => hz.eq_of_src _ _
        μᵣ_comp_δᵣ := fun _ _ => (isZero_right N hz _).eq_of_src _ _
        δᵣ_comp_μᵣ := fun _ _ => hz.eq_of_src _ _ }
    isRightExactLinear := isRightExactLinear_of_isZero _ fun _ => hz
    middle := fun _ _ _ => hz.eq_of_src _ _ }

end Published2.ZeroBimodule

/-
Tests for the action of finite-dimensional vector spaces on a linear category.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.GradedCopower
import Canon.Lemmas.Links.TensorCategory.VectModule
import Canon.Lemmas.TensorCat.FiniteCopower
import Canon.Published.TensorCategory.VectAction
import Canon.TensorCat.FiniteCopower
import Mathlib

/-!
# Tests for the action of finite-dimensional vector spaces on a linear category

* Both actions are linear in each variable, and they are the only ones up to a unique isomorphism.
* On the category of finite-dimensional vector spaces they are the tensor product.
* The space of morphisms from `V ⊙ X` to `Y` has the dimension of `V` times that of the space of
  morphisms from `X` to `Y`.
* The left action is a tensoring by finite-dimensional vector spaces in the sense of
  `TensorCat.IsFiniteCopower`.
-/

namespace Published.TensorCategory

namespace VectActionSanity

open CategoryTheory Limits MonoidalCategory Module TensorProduct

universe w v u

variable {k : Type w} [Field k]

section Left

open MonoidalLeftAction

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]

/-- The left action is linear in each variable. -/
theorem isLinearLeftAction :
    letI := vectLeftAction k C
    IsLinearLeftAction k (FGModuleCat.{w} k) C :=
  letI := vectLeftAction k C
  { add_actionHomLeft a b X := copowerMap_add_left a b (𝟙 X)
    smul_actionHomLeft c _ _ a X := copowerMap_smul_left c a (𝟙 X)
    actionHomRight_add V _ _ f g := copowerMap_add_right (𝟙 V) f g
    actionHomRight_smul c V _ _ f := copowerMap_smul_right c (𝟙 V) f }

/-- A linear functor from `C` to a linear left module category over the category of
finite-dimensional vector spaces is a module functor in exactly one way. -/
theorem unique_leftLinear {M : Type*} [Category* M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction (FGModuleCat.{w} k) M] [IsLinearLeftAction k (FGModuleCat.{w} k) M]
    (F : C ⥤ M) [F.Additive] [F.Linear k] :
    letI := vectLeftAction k C
    Nonempty (Unique (F.LeftLinear (FGModuleCat.{w} k))) :=
  letI := vectLeftAction k C
  haveI := isLinearLeftAction (k := k) (C := C)
  nonempty_unique_leftLinear F

/-- The left action is the only linear one, up to a unique isomorphism. -/
theorem vectLeftAction_unique (A : MonoidalLeftAction (FGModuleCat.{w} k) C)
    [IsLinearLeftAction k (FGModuleCat.{w} k) C] :
    Nonempty (Unique (@Functor.LeftLinear C C _ _ (𝟭 C) (FGModuleCat.{w} k) _ _
      (vectLeftAction k C) A)) :=
  unique_leftLinear (𝟭 C)

/-- The left action is a tensoring by finite-dimensional vector spaces. -/
theorem isFiniteCopower :
    letI := vectLeftAction k C
    TensorCat.IsFiniteCopower k (curriedAction (FGModuleCat.{w} k) C) := by
  let := vectLeftAction k C
  have h (X : C) : ((curriedAction (FGModuleCat.{w} k) C).flip.obj X).Additive ∧
      ((curriedAction (FGModuleCat.{w} k) C).flip.obj X).Linear k :=
    ⟨⟨copowerMap_add_left _ _ _⟩, ⟨fun a r => copowerMap_smul_left r a _⟩⟩
  let ψ : (curriedAction (FGModuleCat.{w} k) C).obj (FGModuleCat.of k k) ≅ 𝟭 C :=
    actionUnitNatIso (FGModuleCat.{w} k) C
  obtain ⟨e, hY, hX, hV⟩ := TensorCat.exists_homEquiv_of_unitIso h ψ
  exact ⟨TensorCat.additive_linear_of_unitIso (fun X => (h X).1) ψ, h,
    TensorCat.exists_bicone_of_unitIso (fun X => (h X).1) ψ, ⟨ψ⟩, e, hY, hX, hV,
    FurtherTheory.mem_homDeg_iff_of_homEquiv e hY⟩

/-- The morphisms from `V ⊙ X` to `Y` are the linear maps from `V` to the morphisms from `X` to `Y`. -/
theorem finrank_hom (V : FGModuleCat.{w} k) (X Y : C) :
    finrank k ((vectLeftAction k C).actionObj V X ⟶ Y) = finrank k V * finrank k (X ⟶ Y) :=
  copowerDesc.finrank_eq.symm.trans (finrank_linearMap k k V (X ⟶ Y))

/-- A linear monoidal category is a linear left module category over itself. -/
theorem isLinearLeftAction_self {A : Type*} [Category* A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] : IsLinearLeftAction k A A where
  add_actionHomLeft f g _ := MonoidalPreadditive.add_whiskerRight f g
  smul_actionHomLeft c _ _ f X := MonoidalLinear.smul_whiskerRight c f X
  actionHomRight_add _ _ _ f g := MonoidalPreadditive.whiskerLeft_add f g
  actionHomRight_smul c X _ _ f := MonoidalLinear.whiskerLeft_smul X c f

attribute [local instance] Abelian.hasFiniteBiproducts

/-- On the category of finite-dimensional vector spaces, the left action is the tensor product. -/
theorem nonempty_tensor (V W : FGModuleCat.{w} k) :
    Nonempty ((vectLeftAction k (FGModuleCat.{w} k)).actionObj V W ≅ V ⊗ W) := by
  have := isLinearLeftAction_self (k := k) (A := FGModuleCat.{w} k)
  obtain ⟨h⟩ := vectLeftAction_unique (selfLeftAction (FGModuleCat.{w} k))
  exact ⟨(@Functor.LeftLinear.μₗIso _ _ _ _ (𝟭 (FGModuleCat.{w} k)) _ _ _
    (vectLeftAction k _) (selfLeftAction _) h.default V W).symm⟩

/-- The plane sends a line to a plane. -/
theorem finrank_left :
    finrank ℚ ((vectLeftAction ℚ (FGModuleCat.{0} ℚ)).actionObj (FGModuleCat.of ℚ (Fin 2 → ℚ))
      (FGModuleCat.of ℚ ℚ)) = 2 := by
  obtain ⟨e⟩ := nonempty_tensor (FGModuleCat.of ℚ (Fin 2 → ℚ)) (FGModuleCat.of ℚ ℚ)
  refine (FGModuleCat.isoToLinearEquiv e).finrank_eq.trans ((finrank_tensorProduct ..).trans ?_)
  simp

end Left

section Right

open MonoidalRightAction

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]

/-- The right action is linear in each variable. -/
theorem isLinearRightAction :
    letI := vectRightAction k C
    IsLinearRightAction k (FGModuleCat.{w} k) C :=
  letI := vectRightAction k C
  { add_actionHomLeft f g V := copowerMap_add_right (𝟙 V) f g
    smul_actionHomLeft c _ _ f V := copowerMap_smul_right c (𝟙 V) f
    actionHomRight_add X _ _ a b := copowerMap_add_left a b (𝟙 X)
    actionHomRight_smul c X _ _ a := copowerMap_smul_left c a (𝟙 X) }

/-- A linear functor from `C` to a linear right module category over the category of
finite-dimensional vector spaces is a module functor in exactly one way. -/
theorem unique_rightLinear {M : Type*} [Category* M] [Preadditive M] [Linear k M]
    [MonoidalRightAction (FGModuleCat.{w} k) M] [IsLinearRightAction k (FGModuleCat.{w} k) M]
    (F : C ⥤ M) [F.Additive] [F.Linear k] :
    letI := vectRightAction k C
    Nonempty (Unique (F.RightLinear (FGModuleCat.{w} k))) :=
  letI := vectRightAction k C
  haveI := isLinearRightAction (k := k) (C := C)
  nonempty_unique_rightLinear F

/-- The right action is the only linear one, up to a unique isomorphism. -/
theorem vectRightAction_unique (A : MonoidalRightAction (FGModuleCat.{w} k) C)
    [IsLinearRightAction k (FGModuleCat.{w} k) C] :
    Nonempty (Unique (@Functor.RightLinear C C _ _ (𝟭 C) (FGModuleCat.{w} k) _ _
      (vectRightAction k C) A)) :=
  unique_rightLinear (𝟭 C)

/-- The right action sends two objects to the same object as the left action. -/
theorem vectRightAction_actionObj (V : FGModuleCat.{w} k) (X : C) :
    (vectRightAction k C).actionObj X V = (vectLeftAction k C).actionObj V X :=
  rfl

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The plane sends a line to a plane. -/
theorem finrank_right :
    finrank ℚ ((vectRightAction ℚ (FGModuleCat.{0} ℚ)).actionObj (FGModuleCat.of ℚ ℚ)
      (FGModuleCat.of ℚ (Fin 2 → ℚ))) = 2 :=
  finrank_left

end Right

end VectActionSanity

end Published.TensorCategory

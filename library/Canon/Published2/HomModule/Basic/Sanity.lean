/-
Tests for the pseudofunctor of 1-morphisms out of an object.
-/
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat.Linear
import Canon.Lemmas.Links2.HomModule.Vect
import Canon.Published2.HomModule.Basic

/-!
# Tests for the pseudofunctor `Hom(a, -)`

The pseudofunctor `Hom(a, -)` is linear, and fully faithful on the 2-morphisms between 1-morphisms
out of `a`. In the 2-category with one object and the vector spaces as 1-morphisms, dimensions
multiply.
-/

namespace Published2.HomModule.Sanity

open CategoryTheory MonoidalOpposite Bicategory

universe w w' v u

section General

variable (k : Type w) [Field k] {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] (a : B)
  [∀ b : B, TensorCat.IsFiniteAbelian k (a ⟶ b)] [∀ b : B, TensorCat.IsSemisimple (a ⟶ b)]

/-- The pseudofunctor is linear. -/
theorem isLinear_homPseudofunctor : (homPseudofunctor k a).IsLinear k where
  additive _ _ := ⟨fun {_ _ η θ} => Subtype.ext (NatTrans.ext (funext fun m =>
    LocallyLinear.whiskerLeft_add k m η θ))⟩
  linear _ _ := ⟨fun η r => Subtype.ext (NatTrans.ext (funext fun m =>
    LocallyLinear.whiskerLeft_smul m r η))⟩

/-- The 2-morphisms between 1-morphisms out of `a` are the transformations of module functors. -/
theorem bijective_map₂ {b : B} (f g : a ⟶ b) :
    Function.Bijective ((homPseudofunctor k a).map₂ : (f ⟶ g) → _) := by
  refine ⟨fun η θ h => ?_, fun η => ?_⟩
  · have h : 𝟙 a ◁ η = 𝟙 a ◁ θ := congrArg (fun t => t.1.app (𝟙 a)) h
    simpa using h
  · let t (m : a ⟶ a) : m ≫ f ⟶ m ≫ g := η.1.app m
    refine ⟨(λ_ f).inv ≫ t (𝟙 a) ≫ (λ_ g).hom,
      Subtype.ext (NatTrans.ext (funext fun (m : a ⟶ a) => ?_))⟩
    have h₁ : t (m ≫ 𝟙 a) ≫ (α_ m (𝟙 a) g).hom = (α_ m (𝟙 a) f).hom ≫ m ◁ t (𝟙 a) :=
      SemisimpleModuleCat.app_act η (𝟙 a) (mop m)
    have h₂ : (ρ_ m).hom ▷ f ≫ t m = t (m ≫ 𝟙 a) ≫ (ρ_ m).hom ▷ g := η.1.naturality (ρ_ m).hom
    change m ◁ ((λ_ f).inv ≫ t (𝟙 a) ≫ (λ_ g).hom) = t m
    rw [← cancel_epi ((ρ_ m).hom ▷ f), h₂, (Iso.eq_comp_inv _).2 h₁, ← Bicategory.triangle,
      ← Bicategory.triangle]
    simp only [Bicategory.whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc,
      Iso.inv_hom_id_assoc]

end General

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom
  DeloopVect.locallyLinear isFiniteAbelian_hom isSemisimple_hom

/-- The module functor of a vector space multiplies dimensions. -/
theorem dim_map (K : Type) [Field K] (V W : pt K ⟶ pt K) :
    dim K (((homPseudofunctor K (pt K)).map V).functor.obj W) = dim K W * dim K V :=
  dim_comp K W V

end Published2.HomModule.Sanity

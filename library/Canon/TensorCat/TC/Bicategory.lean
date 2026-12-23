/-
The bicategory of finite bimodule categories between two finite tensor categories,
right exact bimodule functors and bimodule transformations.
-/
import Canon.TensorCat.BimoduleFunctorCategory
import Canon.TensorCat.TC.Cells
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The bicategory of finite bimodule categories

For finite tensor categories `C` and `D`, the finite `C`–`D`-bimodule categories, the
right exact bimodule functors between them and the bimodule transformations form a
bicategory: composition is composition of functors, and the associators and unitors have
identity components. In the 3-category of finite tensor categories this is the bicategory
of 1-morphisms from `C` to `D`, of 2-morphisms and of 3-morphisms.

Adjunctions between 2-morphisms are Mathlib's adjunctions in this bicategory
(`CategoryTheory.Bicategory.Adjunction`): a unit and a counit that are bimodule
transformations and satisfy the two triangle identities.

* `TensorCat.FinBimodCat.bicategory`: the bicategory structure.
* `TensorCat.FinBimodCat.HasAdjointChain f`: the 2-morphism `f` is part of an infinite
  chain of adjunctions `⋯ ⊣ fᴸ ⊣ f ⊣ fᴿ ⊣ fᴿᴿ ⊣ ⋯`.
-/

namespace TensorCat

open CategoryTheory

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k}

namespace FinBimodCat

/-- The bicategory whose objects are the finite bimodule categories between the finite
tensor categories `C` and `D`, whose 1-morphisms are the right exact bimodule functors and
whose 2-morphisms are the bimodule transformations. Composition of 1-morphisms is
composition of functors, in diagrammatic order.

See more: dsps-dualizable-tensor-categories p.89
See more: dsps-dualizable-tensor-categories p.42 -/
instance bicategory : Bicategory (FinBimodCat k C D) where
  Hom M N := BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier
  id M := BimoduleFunctor.id k C.carrier D.carrier M.carrier
  comp F G := BimoduleFunctor.comp F G
  homCategory _ _ := BimoduleFunctor.category
  whiskerLeft F _ _ η := BimoduleFunctor.whiskerLeft F η
  whiskerRight η H := BimoduleFunctor.whiskerRight η H
  associator F G H := BimoduleFunctor.associator F G H
  leftUnitor F := BimoduleFunctor.leftUnitor F
  rightUnitor F := BimoduleFunctor.rightUnitor F
  whiskerLeft_id F G := by
    apply BimoduleFunctor.hom_ext
    ext m
    simp
  whiskerLeft_comp F _ _ _ η θ := by
    apply BimoduleFunctor.hom_ext
    ext m
    simp
  id_whiskerLeft η := by
    apply BimoduleFunctor.hom_ext
    ext m
    simp
  comp_whiskerLeft F G _ _ η := by
    apply BimoduleFunctor.hom_ext
    ext m
    simp
  id_whiskerRight F G := by
    apply BimoduleFunctor.hom_ext
    ext m
    simp
  comp_whiskerRight η θ H := by
    apply BimoduleFunctor.hom_ext
    ext m
    simp
  whiskerRight_id η := by
    apply BimoduleFunctor.hom_ext
    ext m
    simp
  whiskerRight_comp η G H := by
    apply BimoduleFunctor.hom_ext
    ext m
    simp
  whisker_assoc F _ _ η H := by
    apply BimoduleFunctor.hom_ext
    ext m
    simp
  whisker_exchange η θ := by
    apply BimoduleFunctor.hom_ext
    ext m
    simp
  pentagon F G H I := by
    apply BimoduleFunctor.hom_ext
    ext m
    simp
  triangle F G := by
    apply BimoduleFunctor.hom_ext
    ext m
    simp

section Components

open Bicategory

variable {M N P Q : FinBimodCat k C D}

@[simp]
theorem id₂_val_app (f : M ⟶ N) (m : M.carrier) :
    (𝟙 f : f ⟶ f).1.app m = 𝟙 (f.toFunctor.obj m) :=
  rfl

@[simp]
theorem comp₂_val_app {f g h : M ⟶ N} (η : f ⟶ g) (θ : g ⟶ h) (m : M.carrier) :
    (η ≫ θ).1.app m = η.1.app m ≫ θ.1.app m :=
  rfl

@[simp]
theorem whiskerLeft_val_app (f : M ⟶ N) {g h : N ⟶ P} (η : g ⟶ h) (m : M.carrier) :
    (f ◁ η).1.app m = η.1.app (f.toFunctor.obj m) :=
  rfl

@[simp]
theorem whiskerRight_val_app {f g : M ⟶ N} (η : f ⟶ g) (h : N ⟶ P) (m : M.carrier) :
    (η ▷ h).1.app m = h.toFunctor.map (η.1.app m) :=
  rfl

@[simp]
theorem associator_hom_val_app (f : M ⟶ N) (g : N ⟶ P) (h : P ⟶ Q) (m : M.carrier) :
    (α_ f g h).hom.1.app m = 𝟙 (h.toFunctor.obj (g.toFunctor.obj (f.toFunctor.obj m))) :=
  rfl

@[simp]
theorem associator_inv_val_app (f : M ⟶ N) (g : N ⟶ P) (h : P ⟶ Q) (m : M.carrier) :
    (α_ f g h).inv.1.app m = 𝟙 (h.toFunctor.obj (g.toFunctor.obj (f.toFunctor.obj m))) :=
  rfl

@[simp]
theorem leftUnitor_hom_val_app (f : M ⟶ N) (m : M.carrier) :
    (λ_ f).hom.1.app m = 𝟙 (f.toFunctor.obj m) :=
  rfl

@[simp]
theorem leftUnitor_inv_val_app (f : M ⟶ N) (m : M.carrier) :
    (λ_ f).inv.1.app m = 𝟙 (f.toFunctor.obj m) :=
  rfl

@[simp]
theorem rightUnitor_hom_val_app (f : M ⟶ N) (m : M.carrier) :
    (ρ_ f).hom.1.app m = 𝟙 (f.toFunctor.obj m) :=
  rfl

@[simp]
theorem rightUnitor_inv_val_app (f : M ⟶ N) (m : M.carrier) :
    (ρ_ f).inv.1.app m = 𝟙 (f.toFunctor.obj m) :=
  rfl

end Components

/-- A 2-morphism `f` between finite bimodule categories (a right exact bimodule functor)
is part of an infinite chain of adjunctions `⋯ ⊣ fᴸᴸ ⊣ fᴸ ⊣ f ⊣ fᴿ ⊣ fᴿᴿ ⊣ ⋯`: there are
2-morphisms `F n` parallel to `f` and `G n` in the opposite direction, for every integer
`n`, with `F 0 = f` and adjunctions `F n ⊣ G n` and `G n ⊣ F (n + 1)`. The adjunctions are
those of the bicategory of bimodule categories, bimodule functors and bimodule
transformations: units and counits are bimodule transformations and satisfy the two
triangle identities.

See more: dsps-dualizable-tensor-categories p.21
See more: dsps-dualizable-tensor-categories p.90 -/
def HasAdjointChain {M N : FinBimodCat k C D} (f : M ⟶ N) : Prop :=
  ∃ (F : ℤ → (M ⟶ N)) (G : ℤ → (N ⟶ M)), F 0 = f ∧
    ∀ n : ℤ, Nonempty (Bicategory.Adjunction (F n) (G n)) ∧
      Nonempty (Bicategory.Adjunction (G n) (F (n + 1)))

end FinBimodCat

end TensorCat

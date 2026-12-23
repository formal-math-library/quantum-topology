/-
Composition of 1-morphisms in a linear bicategory as a balanced functor.
-/
import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Canon.Published3.TensorCat.HomBimodule
import Canon.TensorCat.Balanced

/-!
# Composition in a linear bicategory is balanced

Let `a`, `b` and `c` be objects of a `k`-linear bicategory.  The monoidal category `b ⟶ b` acts on
`a ⟶ b` from the right and on `b ⟶ c` from the left, by composition.  The associator of the
bicategory makes composition `(a ⟶ b) × (b ⟶ c) → (a ⟶ c)` a balanced functor.

## Main definition

* `Published3.bicategoryComposition k a b c`.
-/

namespace Published3

open CategoryTheory Bicategory Limits MonoidalCategory TensorCat

universe w₁ w v u

attribute [local instance] homLeftAction homRightAction

/-- **Composition in a linear bicategory as a balanced functor**. For objects `a`, `b` and `c` of a
`k`-linear bicategory in which composition of 1-morphisms `a ⟶ b` and `b ⟶ c` is right exact in each
variable, it is the functor `(f, g) ↦ f ≫ g` from `(a ⟶ b) × (b ⟶ c)` to `a ⟶ c`, balanced over the
monoidal category `b ⟶ b` of endomorphisms of `b`, which acts on both factors by composition. The
balancing `(f ≫ e) ≫ g ≅ f ≫ (e ≫ g)` is the associator.

See more: dsps-dualizable-tensor-categories p.41
See more: standard notion (composition in a linear bicategory, balanced by its associator)
Convention: `f ≫ g` is `f` followed by `g`. -/
def bicategoryComposition (k : Type w₁) [Field k] {B : Type u} [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [BicategoryLinear k B]
    (a b c : B) [∀ f : a ⟶ b, PreservesFiniteColimits (precomp c f)]
    [∀ g : b ⟶ c, PreservesFiniteColimits (postcomp a g)] :
    BalancedFunctor k (b ⟶ b) (a ⟶ b) (b ⟶ c) (a ⟶ c) where
  functor := precomposing a b c
  isRightExactBilinear :=
    ⟨fun f => ⟨⟨BicategoryLinear.whiskerLeft_add (k := k) f _ _⟩,
        ⟨fun η r => BicategoryLinear.whiskerLeft_smul f r η⟩,
        inferInstanceAs (PreservesFiniteColimits (precomp c f))⟩,
      fun g => ⟨⟨BicategoryLinear.add_whiskerRight (k := k) _ _ g⟩,
        ⟨fun η r => BicategoryLinear.smul_whiskerRight r η g⟩,
        inferInstanceAs (PreservesFiniteColimits (postcomp a g))⟩⟩
  balancing f e g := α_ f e g
  balancing_naturality {f f' e e' g g'} η θ ζ := by
    change (η ▷ e ≫ f' ◁ θ) ▷ g ≫ (f' ≫ e') ◁ ζ ≫ (α_ f' e' g').hom =
      (α_ f e g).hom ≫ η ▷ (e ≫ g) ≫ f' ◁ (θ ▷ g ≫ e' ◁ ζ)
    simp
  pentagon f e e' g := by
    change (α_ f e e').inv ▷ g ≫ (α_ (f ≫ e) e' g).hom ≫ (α_ f e (e' ≫ g)).hom =
      (α_ f (e ≫ e') g).hom ≫ f ◁ (α_ e e' g).hom
    simp
  triangle f g := by
    change (α_ f (𝟙 b) g).hom ≫ f ◁ (Bicategory.leftUnitor g).hom =
      (Bicategory.rightUnitor f).hom ▷ g
    simp

end Published3

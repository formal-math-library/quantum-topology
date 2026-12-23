/-
Adjunctions between finite bimodule categories: adjoints of 1-morphisms in the 3-category
of finite tensor categories.
-/
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.TensorCat.BimoduleAssociator
import Canon.TensorCat.BimoduleBalancedAction
import Canon.TensorCat.TC.Composite

/-!
# Adjunctions of finite bimodule categories

In the 3-category of finite tensor categories a 1-morphism from `A` to `B` is a finite
`A`–`B`-bimodule category, and 1-morphisms are composed by the relative Deligne tensor
product (`TensorCat.FinBimodCat.Composite`). An adjunction between two 1-morphisms consists
of a unit and a counit, bimodule functors from and to identity bimodule categories, whose
zigzag composites are isomorphic to identities. The zigzag composites are formed with the
relation `TensorCat.FinBimodCat.Composite.IsInduced`, for the horizontal composites, with
the relation `TensorCat.FinBimodCat.Composite.IsAssociator`, for the associativity
equivalences, and with the unit laws of composition.

* `TensorCat.FinBimodCat.Composite.leftUnit M`, `TensorCat.FinBimodCat.Composite.rightUnit M`:
  the unit laws of composition, which present `M` as the composite of an identity bimodule
  category and `M`, through the actions.
* `TensorCat.FinBimodCat.Adjunction F G`: an adjunction `F ⊣ G` between 1-morphisms
  `F : A → B` and `G : B → A`, in the 2-category of finite tensor categories, finite
  bimodule categories and isomorphism classes of bimodule functors.
* `TensorCat.FinBimodCat.AdjunctionChain F`: an infinite chain of adjunctions
  `⋯ ⊣ Fᴸ ⊣ F ⊣ Fᴿ ⊣ ⋯` through `F`.
* `TensorCat.FinBimodCat.AdjunctionChain.HasAdjointChains`: the units and counits of all
  the adjunctions of the chain are themselves part of infinite chains of adjunctions.
-/

namespace TensorCat

open CategoryTheory

universe w v u

variable {k : Type w} [Field k]

namespace FinBimodCat

variable {A B : FinTensorCat.{w, v, u} k}

/-- The left unit law for composition: a finite bimodule category `M` from `A` to `B` is the
composite of the identity bimodule category of `A` and `M`, through the left action
`(a, m) ↦ a ⊙ₗ m`. The lineators of the action functor are the associator of the action,
for the left actions of `A`, and the inverse of the middle associator, for the right
actions of `B`. -/
def Composite.leftUnit (M : FinBimodCat k A B) : Composite (regular A) M M where
  functor := BalancedFunctor.ofLeftAction k A.carrier M.carrier M.leftAction_bilinear
  isRelativeDeligneProduct :=
    isRelativeDeligneProduct_ofLeftAction M.leftAction_bilinear M.isFiniteAbelian.abelian
  leftLinear :=
    BalancedFunctor.ofLeftAction.leftLinear k A.carrier M.carrier M.leftAction_bilinear
  rightLinear :=
    BalancedFunctor.ofLeftAction.rightLinear k A.carrier B.carrier M.carrier
      M.leftAction_bilinear
  isBimoduleBalanced :=
    BalancedFunctor.isBimoduleBalanced_ofLeftAction k A.carrier B.carrier M.carrier
      M.leftAction_bilinear

/-- The right unit law for composition: a finite bimodule category `M` from `A` to `B` is
the composite of `M` and the identity bimodule category of `B`, through the right action
`(m, b) ↦ m ⊙ᵣ b`. The lineators of the action functor are the middle associator, for the
left actions of `A`, and the associator of the action, for the right actions of `B`. -/
def Composite.rightUnit (M : FinBimodCat k A B) : Composite M (regular B) M where
  functor := BalancedFunctor.ofRightAction k B.carrier M.carrier M.rightAction_bilinear
  isRelativeDeligneProduct :=
    isRelativeDeligneProduct_ofRightAction M.rightAction_bilinear M.isFiniteAbelian.abelian
  leftLinear :=
    BalancedFunctor.ofRightAction.leftLinear k A.carrier B.carrier M.carrier
      M.rightAction_bilinear
  rightLinear :=
    BalancedFunctor.ofRightAction.rightLinear k B.carrier M.carrier M.rightAction_bilinear
  isBimoduleBalanced :=
    BalancedFunctor.isBimoduleBalanced_ofRightAction k A.carrier B.carrier M.carrier
      M.rightAction_bilinear

/-- An adjunction `F ⊣ G` between 1-morphisms `F : A → B` and `G : B → A` of the 3-category
of finite tensor categories, that is, between an `A`–`B`-bimodule category `F` and a
`B`–`A`-bimodule category `G`. It consists of
* composites `GF` of `F` followed by `G` and `FG` of `G` followed by `F`;
* a unit, a bimodule functor from the identity bimodule category of `A` to `GF`, and a
  counit, a bimodule functor from `FG` to the identity bimodule category of `B`;

such that the two zigzag composites are isomorphic to identity functors:
* `F ≃ A ⊠ F → GF ⊠ F ≃ F ⊠ FG → F ⊠ B ≃ F`, the unit on the first factor, then the
  associativity equivalence, then the counit on the second factor, is isomorphic to the
  identity of `F`;
* `G ≃ G ⊠ A → G ⊠ GF ≃ FG ⊠ G → B ⊠ G ≃ G`, the unit on the second factor, then the
  inverse of the associativity equivalence, then the counit on the first factor, is
  isomorphic to the identity of `G`.

The zigzag equations are asked only up to isomorphism of bimodule functors, with no
coherence condition on the isomorphisms. The maps induced on composites are described by
`Composite.IsInduced` and the associativity equivalences by `Composite.IsAssociator`; the
identifications `A ⊠ F ≃ F` and `F ⊠ B ≃ F` are the unit laws `Composite.leftUnit` and
`Composite.rightUnit`.

See more: dsps-dualizable-tensor-categories p.90
See more: dsps-dualizable-tensor-categories p.21
See more: dsps-dualizable-tensor-categories p.89 -/
structure Adjunction (F : FinBimodCat k A B) (G : FinBimodCat k B A) where
  /-- The composite of `F` followed by `G`, a bimodule category from `A` to `A`. -/
  GF : FinBimodCat k A A
  /-- `GF` is the composite of `F` and `G`. -/
  compGF : Composite F G GF
  /-- The composite of `G` followed by `F`, a bimodule category from `B` to `B`. -/
  FG : FinBimodCat k B B
  /-- `FG` is the composite of `G` and `F`. -/
  compFG : Composite G F FG
  /-- The unit, from the identity 1-morphism of `A` to `GF`. -/
  unit : regular A ⟶ GF
  /-- The counit, from `FG` to the identity 1-morphism of `B`. -/
  counit : FG ⟶ regular B
  /-- The zigzag composite on `F` is isomorphic to the identity. -/
  left_zigzag : ∃ (X Y : FinBimodCat k A B) (cX : Composite GF F X) (cY : Composite F FG Y)
      (h₁ : F ⟶ X) (a : X ⟶ Y) (h₂ : Y ⟶ F),
    (Composite.leftUnit F).IsInduced cX unit (𝟙 F) h₁ ∧
      Composite.IsAssociator compGF cX compFG cY a ∧
        cY.IsInduced (Composite.rightUnit F) (𝟙 F) counit h₂ ∧
          Nonempty (h₁ ≫ a ≫ h₂ ≅ 𝟙 F)
  /-- The zigzag composite on `G` is isomorphic to the identity. -/
  right_zigzag : ∃ (X Y : FinBimodCat k B A) (cX : Composite G GF X) (cY : Composite FG G Y)
      (h₁ : G ⟶ X) (a : Y ⟶ X) (a' : X ⟶ Y) (h₂ : Y ⟶ G),
    (Composite.rightUnit G).IsInduced cX (𝟙 G) unit h₁ ∧
      Composite.IsAssociator compFG cY compGF cX a ∧
        Nonempty (a' ≫ a ≅ 𝟙 X) ∧ Nonempty (a ≫ a' ≅ 𝟙 Y) ∧
          cY.IsInduced (Composite.leftUnit G) counit (𝟙 G) h₂ ∧
            Nonempty (h₁ ≫ a' ≫ h₂ ≅ 𝟙 G)

/-- An infinite chain of adjunctions `⋯ ⊣ Fᴸᴸ ⊣ Fᴸ ⊣ F ⊣ Fᴿ ⊣ Fᴿᴿ ⊣ ⋯` through a
1-morphism `F : A → B` of the 3-category of finite tensor categories: 1-morphisms
`forward n : A → B` and `backward n : B → A` for every integer `n`, with `forward 0 = F`,
and adjunctions `forward n ⊣ backward n` and `backward n ⊣ forward (n + 1)`, each with its
unit and counit.

See more: dsps-dualizable-tensor-categories p.21 -/
structure AdjunctionChain (F : FinBimodCat k A B) where
  /-- The 1-morphisms of the chain parallel to `F`. -/
  forward : ℤ → FinBimodCat k A B
  /-- The 1-morphisms of the chain in the direction opposite to `F`. -/
  backward : ℤ → FinBimodCat k B A
  /-- The chain passes through `F`. -/
  forward_zero : forward 0 = F
  /-- The adjunction `forward n ⊣ backward n`. -/
  adjunction (n : ℤ) : Adjunction (forward n) (backward n)
  /-- The adjunction `backward n ⊣ forward (n + 1)`. -/
  adjunction' (n : ℤ) : Adjunction (backward n) (forward (n + 1))

/-- In an infinite chain of adjunctions of 1-morphisms, the unit and the counit of every
adjunction of the chain are themselves part of infinite chains of adjunctions of
2-morphisms. -/
def AdjunctionChain.HasAdjointChains {F : FinBimodCat k A B} (c : AdjunctionChain F) : Prop :=
  ∀ n : ℤ, HasAdjointChain (c.adjunction n).unit ∧ HasAdjointChain (c.adjunction n).counit ∧
    HasAdjointChain (c.adjunction' n).unit ∧ HasAdjointChain (c.adjunction' n).counit

end FinBimodCat

end TensorCat

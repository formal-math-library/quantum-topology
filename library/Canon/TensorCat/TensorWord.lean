/-
Tensor products of finite words of objects and the elementary morphisms between them.
-/
import Canon.Skein.Spider.WordProduct
import Canon.TensorCat.Ribbon
import Mathlib.Data.List.OfFn

/-!
# Tensor products of words

The tensor product of a word `[V₁, …, Vₙ]` is bracketed to the right and ends in the unit object.
The morphisms here act in one place of a word: the twist, the braiding of two neighbours, the
contraction of a neighbouring dual pair, and the morphism of the S-move between two dual pairs.

## Main definitions

* `TensorCat.tensorWord`, `TensorCat.tensorWordMap`: the product and its functoriality.
* `TensorCat.braidAt`, `TensorCat.twistAt`, `TensorCat.contractWord`.
* `TensorCat.rightEval θ X : X ⊗ Xᘁ ⟶ 𝟙`: the evaluation on the other side.
* `TensorCat.loopMap θ X Y : X ⊗ Xᘁ ⟶ Y ⊗ Yᘁ`: a strand of colour `X` linked by one of colour
  `Y`.
-/

universe v u

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor product of a word of objects, bracketed to the right and ending in the unit. -/
abbrev tensorWord (w : List C) : C :=
  Skein.tensorWord id w

/-- The tensor product of the morphisms between the letters of two words of one length. -/
def tensorWordMap : ∀ {n : ℕ} {f g : Fin n → C}, (∀ k, f k ⟶ g k) →
    (tensorWord (List.ofFn f) ⟶ tensorWord (List.ofFn g))
  | 0, _, _, _ => eqToHom (by rw [List.ofFn_zero, List.ofFn_zero])
  | _ + 1, f, g, η =>
    eqToHom (congrArg tensorWord List.ofFn_succ) ≫
      (η 0 ⊗ₘ tensorWordMap fun k => η k.succ) ≫
        eqToHom (congrArg tensorWord List.ofFn_succ).symm

/-- The automorphism `θ` acting on the letter `V` of the word `A V B`. -/
def twistAt (θ : 𝟭 C ≅ 𝟭 C) (A : List C) (V : C) (B : List C) :
    tensorWord (A ++ V :: B) ⟶ tensorWord (A ++ V :: B) :=
  match A with
  | [] => θ.hom.app V ▷ tensorWord B
  | U :: A => U ◁ twistAt θ A V B

variable [BraidedCategory C]

/-- The braiding of the neighbours `V`, `W` in the word `A V W B`. -/
def braidAt (A : List C) (V W : C) (B : List C) :
    tensorWord (A ++ V :: W :: B) ⟶ tensorWord (A ++ W :: V :: B) :=
  match A with
  | [] => (α_ V W (tensorWord B)).inv ≫ (β_ V W).hom ▷ tensorWord B ≫
      (α_ W V (tensorWord B)).hom
  | U :: A => U ◁ braidAt A V W B

variable [RightRigidCategory C]

/-- The contraction `(A Xᘁ) ⊗ (X B) ⟶ A B` by the evaluation of `X`. -/
def contractWord (A : List C) (X : C) (B : List C) :
    tensorWord (A ++ [Xᘁ]) ⊗ tensorWord (X :: B) ⟶ tensorWord (A ++ B) :=
  match A with
  | [] => (ρ_ Xᘁ).hom ▷ (X ⊗ tensorWord B) ≫ (α_ Xᘁ X (tensorWord B)).inv ≫
      ε_ X Xᘁ ▷ tensorWord B ≫ (λ_ (tensorWord B)).hom
  | U :: A => (α_ U (tensorWord (A ++ [Xᘁ])) (tensorWord (X :: B))).hom ≫
      U ◁ contractWord A X B

/-- The evaluation `X ⊗ Xᘁ ⟶ 𝟙` on the other side which a twist `θ` gives: the twist of `X`,
the braiding and the evaluation of `X`. -/
def rightEval (θ : 𝟭 C ≅ 𝟭 C) (X : C) : X ⊗ Xᘁ ⟶ 𝟙_ C :=
  θ.hom.app X ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ

/-- The morphism `X ⊗ Xᘁ ⟶ Y ⊗ Yᘁ` in which the arc coloured `X` is closed around a new arc
coloured `Y` with linking number one: a coevaluation of `Y` inside, the two braidings of `X` past
`Y`, and the evaluation of `X` on the other side. -/
def loopMap (θ : 𝟭 C ≅ 𝟭 C) (X Y : C) : X ⊗ Xᘁ ⟶ Y ⊗ Yᘁ :=
  X ◁ ((λ_ Xᘁ).inv ≫ η_ Y Yᘁ ▷ Xᘁ ≫ (α_ Y Yᘁ Xᘁ).hom) ≫ (α_ X Y (Yᘁ ⊗ Xᘁ)).inv ≫
    ((β_ X Y).hom ⊗ₘ (β_ Yᘁ Xᘁ).hom) ≫ (α_ Y X (Xᘁ ⊗ Yᘁ)).hom ≫
      Y ◁ ((α_ X Xᘁ Yᘁ).inv ≫ rightEval θ X ▷ Yᘁ ≫ (λ_ Yᘁ).hom)

/-- `loopMap` on the words `[V, X, Xᘁ]` and `[V, Y, Yᘁ]`, under the letter `V`. -/
def loopWord (θ : 𝟭 C ≅ 𝟭 C) (V X Y : C) :
    tensorWord [V, X, Xᘁ] ⟶ tensorWord [V, Y, Yᘁ] :=
  V ◁ (X ◁ (ρ_ Xᘁ).hom ≫ loopMap θ X Y ≫ Y ◁ (ρ_ Yᘁ).inv)

end TensorCat

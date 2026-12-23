/-
Tests for the networks of a 4-simplex.
-/
import Canon.CraneYetter.FifteenJ.Sanity
import Canon.Published3.CraneYetter.SimplexNetwork

/-!
# Tests for the networks of a 4-simplex

* The 15j symbol of a coloured 4-simplex is the scalar of its network, the coupons carrying the
  dumbbells of the five tetrahedra.
* When the coupons are braidings, the network is an unknotted circle beside a circle with a positive
  kink, and the mirror image has a negative kink.
* When the coupons are double braidings, the network is a circle beside two circles linked once.
* When the coupons are braidings followed by other morphisms, the network can be drawn with a single
  crossing, of the strands of `012` and `234`; the mirror image has the inverse crossing.
* In the category of graded lines with a bicharacter the network is the product of its coupons, the
  dimension of the three strands that are closed, and its two crossings.
-/

namespace Published3

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex CraneYetter

universe w v u

section Symbol

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
  {I : Type*} (S : I → C) {ι : I → I → I → Type*}
  (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (c : Colouring K I ι)
  (ξ : K.OrdFourSimplex)

/-- The 15j symbol of a positive 4-simplex is the scalar of its network. -/
theorem symbol_positive :
    fifteenJ.symbol k θ S B c ξ True =
      endScalar k (simplexNetwork θ (fifteenJ.inward k S B c ξ.face4)
        (fifteenJ.inward k S B c ξ.face2) (fifteenJ.inward k S B c ξ.face0)
        (fifteenJ.outward k S B c ξ.face3) (fifteenJ.outward k S B c ξ.face1)) :=
  if_pos trivial

/-- The 15j symbol of a negative 4-simplex is the scalar of its network. -/
theorem symbol_negative :
    fifteenJ.symbol k θ S B c ξ False =
      endScalar k (simplexNetworkMirror θ (fifteenJ.inward k S B c ξ.face1)
        (fifteenJ.inward k S B c ξ.face3) (fifteenJ.outward k S B c ξ.face0)
        (fifteenJ.outward k S B c ξ.face2) (fifteenJ.outward k S B c ξ.face4)) :=
  if_neg not_false

end Symbol

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- With braidings on the coupons the network is a circle `X` beside a circle `Y` with a positive
kink. -/
theorem simplexNetwork_id (hθ : IsTwist θ) (X Y : C) :
    simplexNetwork θ (β_ Y Y).hom (β_ Y X).hom (β_ Y Y).hom ((β_ Y X).invᘁ) ((β_ Y X).invᘁ) =
      ribbonDim θ X ≫ ribbonTrace θ (θ.hom.app Y) :=
  network_id hθ X Y

/-- With braidings on the coupons the mirror image is a circle `X` beside a circle `Y` with a
negative kink. -/
theorem simplexNetworkMirror_id (hθ : IsRibbon θ) (X Y : C) :
    simplexNetworkMirror θ (β_ Y X).hom (β_ Y X).hom ((β_ Y Y).invᘁ) ((β_ Y X).invᘁ)
        ((β_ Y Y).invᘁ) =
      ribbonDim θ X ≫ ribbonTrace θ (θ.inv.app Y) :=
  networkMirror_id hθ X Y

/-- With double braidings on the coupons the network is a circle beside two circles linked once. -/
theorem simplexNetwork_braiding (X : C) :
    simplexNetwork θ ((β_ X X).hom ≫ (β_ X X).hom) ((β_ X X).hom ≫ (β_ X X).hom)
        ((β_ X X).hom ≫ (β_ X X).hom) (((β_ X X).inv ≫ (β_ X X).inv)ᘁ)
        (((β_ X X).inv ≫ (β_ X X).inv)ᘁ) =
      ribbonTrace θ (X ◁ ((β_ X X).hom ≫ (β_ X X).hom)) :=
  network_braiding θ X

variable {X₀₁₂ X₀₁₃ X₀₁₄ X₀₂₃ X₀₂₄ X₀₃₄ X₁₂₃ X₁₂₄ X₁₃₄ X₂₃₄ : C}

/-- The network drawn with a single crossing. -/
theorem simplexNetwork_braiding_comp (a₄ : X₀₂₃ ⊗ X₀₁₂ ⟶ X₀₁₃ ⊗ X₁₂₃)
    (a₂ : X₀₃₄ ⊗ X₀₁₃ ⟶ X₀₁₄ ⊗ X₁₃₄) (a₀ : X₁₃₄ ⊗ X₁₂₃ ⟶ X₁₂₄ ⊗ X₂₃₄)
    (e₃ : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₂₄ ⊗ X₀₁₂) (e₁ : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₃₄ ⊗ X₀₂₃) :
    simplexNetwork θ ((β_ X₀₁₂ X₀₂₃).hom ≫ a₄) ((β_ X₀₁₃ X₀₃₄).hom ≫ a₂)
        ((β_ X₁₂₃ X₁₃₄).hom ≫ a₀) ((e₃ ≫ (β_ X₀₁₂ X₀₂₄).inv)ᘁ) ((e₁ ≫ (β_ X₀₂₃ X₀₃₄).inv)ᘁ) =
      ribbonTrace θ
        (X₀₃₄ ◁ a₄ ≫ (α_ X₀₃₄ X₀₁₃ X₁₂₃).inv ≫ a₂ ▷ X₁₂₃ ≫ (α_ X₀₁₄ X₁₃₄ X₁₂₃).hom ≫
          X₀₁₄ ◁ a₀ ≫ (α_ X₀₁₄ X₁₂₄ X₂₃₄).inv ≫ e₃ ▷ X₂₃₄ ≫ (α_ X₀₂₄ X₀₁₂ X₂₃₄).hom ≫
          X₀₂₄ ◁ (β_ X₀₁₂ X₂₃₄).hom ≫ (α_ X₀₂₄ X₂₃₄ X₀₁₂).inv ≫ e₁ ▷ X₀₁₂ ≫
          (α_ X₀₃₄ X₀₂₃ X₀₁₂).hom) :=
  network_braiding_comp θ a₄ a₂ a₀ e₃ e₁

/-- The mirror image drawn with a single crossing. -/
theorem simplexNetworkMirror_braiding_comp (hθ : IsRibbon θ) (a₁ : X₀₃₄ ⊗ X₀₂₃ ⟶ X₀₂₄ ⊗ X₂₃₄)
    (a₃ : X₀₂₄ ⊗ X₀₁₂ ⟶ X₀₁₄ ⊗ X₁₂₄) (e₀ : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₃₄ ⊗ X₁₂₃)
    (e₂ : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₃₄ ⊗ X₀₁₃) (e₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₂₃ ⊗ X₀₁₂) :
    simplexNetworkMirror θ ((β_ X₀₂₃ X₀₃₄).hom ≫ a₁) ((β_ X₀₁₂ X₀₂₄).hom ≫ a₃)
        ((e₀ ≫ (β_ X₁₂₃ X₁₃₄).inv)ᘁ) ((e₂ ≫ (β_ X₀₁₃ X₀₃₄).inv)ᘁ)
        ((e₄ ≫ (β_ X₀₁₂ X₀₂₃).inv)ᘁ) =
      ribbonTrace θ
        ((α_ X₀₃₄ X₀₂₃ X₀₁₂).inv ≫ a₁ ▷ X₀₁₂ ≫ (α_ X₀₂₄ X₂₃₄ X₀₁₂).hom ≫
          X₀₂₄ ◁ (β_ X₀₁₂ X₂₃₄).inv ≫ (α_ X₀₂₄ X₀₁₂ X₂₃₄).inv ≫ a₃ ▷ X₂₃₄ ≫
          (α_ X₀₁₄ X₁₂₄ X₂₃₄).hom ≫ X₀₁₄ ◁ e₀ ≫ (α_ X₀₁₄ X₁₃₄ X₁₂₃).inv ≫ e₂ ▷ X₁₂₃ ≫
          (α_ X₀₃₄ X₀₁₃ X₁₂₃).hom ≫ X₀₃₄ ◁ e₄) :=
  networkMirror_braiding_comp θ hθ a₁ a₃ e₀ e₂ e₄

section Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}
  (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b))
  {X₀₁₂ X₀₁₃ X₀₁₄ X₀₂₃ X₀₂₄ X₀₃₄ X₁₂₃ X₁₂₄ X₁₃₄ X₂₃₄ : Pointed b}

/-- The network of graded lines with the bicharacter `b`: the crossings of the strand of `123`
contribute `b(X₁₂₃, X₀₃₄)` and the inverse of `b(X₁₂₃, X₁₃₄)`. -/
theorem endScalar_simplexNetwork (u₄ : X₀₁₂ ⊗ X₀₂₃ ⟶ X₀₁₃ ⊗ X₁₂₃)
    (u₂ : X₀₁₃ ⊗ X₀₃₄ ⟶ X₀₁₄ ⊗ X₁₃₄) (u₀ : X₁₂₃ ⊗ X₁₃₄ ⟶ X₁₂₄ ⊗ X₂₃₄)
    (d₃ : (X₀₁₂ ⊗ X₀₂₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₂₄)ᘁ) (d₁ : (X₀₂₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₂₄ ⊗ X₂₃₄)ᘁ) :
    endScalar k (simplexNetwork θ u₄ u₂ u₀ d₃ d₁) =
      Pointed.scalar u₄ * Pointed.scalar u₂ * Pointed.scalar u₀ *
        Pointed.scalar (ᘁd₃ : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₁₂ ⊗ X₀₂₄) *
        Pointed.scalar (ᘁd₁ : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₂₃ ⊗ X₀₃₄) *
        ((b.toFun X₁₂₃.deg X₀₃₄.deg : k) * (b.toFun X₁₂₃.deg X₁₃₄.deg : k)⁻¹) *
        ribbonScalarDim k θ (X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄) :=
  endScalar_network_pointed θ u₄ u₂ u₀ d₃ d₁

/-- The mirror image for graded lines: both crossings are inverted. -/
theorem endScalar_simplexNetworkMirror (hθ : IsRibbon θ) (u₁ : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄)
    (u₃ : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄) (d₀ : (X₁₂₃ ⊗ X₁₃₄)ᘁ ⟶ (X₁₂₄ ⊗ X₂₃₄)ᘁ)
    (d₂ : (X₀₁₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₃₄)ᘁ) (d₄ : (X₀₁₂ ⊗ X₀₂₃)ᘁ ⟶ (X₀₁₃ ⊗ X₁₂₃)ᘁ) :
    endScalar k (simplexNetworkMirror θ u₁ u₃ d₀ d₂ d₄) =
      Pointed.scalar u₁ * Pointed.scalar u₃ *
        Pointed.scalar (ᘁd₀ : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₂₃ ⊗ X₁₃₄) *
        Pointed.scalar (ᘁd₂ : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₁₃ ⊗ X₀₃₄) *
        Pointed.scalar (ᘁd₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₁₂ ⊗ X₀₂₃) *
        ((b.toFun X₁₂₃.deg X₀₃₄.deg : k)⁻¹ * (b.toFun X₁₂₃.deg X₁₃₄.deg : k)) *
        ribbonScalarDim k θ (X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄) :=
  endScalar_networkMirror_pointed θ hθ u₁ u₃ d₀ d₂ d₄

end Pointed

end Published3

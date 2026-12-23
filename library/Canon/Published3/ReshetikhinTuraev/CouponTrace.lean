/-
Closed braids with coupons.
-/
import Canon.ReshetikhinTuraev.Invariant

/-!
# Closed braids with coupons

The diagrams of a ribbon category contain coupons, boxes labelled by morphisms.  A coupon on a
strand of a closed braid is an endomorphism of the object that colours the strand.

## Main definitions

* `Published3.ReshetikhinTuraev.couponTrace θ w f`: the invariant of the closure of the braid word
  `w` with the coupon `f a` on the strand at the position `a`.
-/

universe v u

open CategoryTheory MonoidalCategory ReshetikhinTuraev

namespace Published3.ReshetikhinTuraev

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The invariant `F(Γ)` of the ribbon graph `Γ` made of a closed braid and coupons, as an
endomorphism of the unit object.  The graph `Γ` is the closure of the braid word `w` on `n` strands,
with its blackboard framing; all strands have the colour `X`, and at its lower end the strand at the
position `a` carries a coupon labelled by the endomorphism `f a` of `X`.

See more: bbc-spin-modular-categories p.12
See more: barenz-barrett-dichromatic-state-sum p.13
Convention: a letter of positive sign acts by the braiding; the strands are directed upwards, and the trace is taken with the twist `θ` of the ribbon category. -/
noncomputable def couponTrace (θ : 𝟭 C ≅ 𝟭 C) {X : C} {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (f : Fin n → (X ⟶ X)) : End (𝟙_ C) :=
  TensorCat.ribbonTrace θ (braidClosureValue.tensorPowMap n f ≫
    (BraidRep.rep X n (Braid.BraidGroup.mk n (FreeGroup.mk w))).hom)

end Published3.ReshetikhinTuraev

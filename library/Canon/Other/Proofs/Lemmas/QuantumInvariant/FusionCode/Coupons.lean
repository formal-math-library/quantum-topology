import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Strand
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.DrawnMap

/-!
# The coupons at a tunnel

At a crossing on induced objects the strand over, with three ends `o, x, o'` below and `n, x, n'`
above, crosses the three ends `u, y, u'` of the strand under by two coupons, one on either side of
`x`. A vector on the word of a side of the meridian of the tunnel gives the coupon of that side,
with the ends below bent down. The ends are named; on objects the names are the objects.

## Main definitions

* `Canon.FusionCode.tripleIso`: a line of three ends as a summand;
* `Canon.FusionCode.overLeft`, `Canon.FusionCode.overRight`: the coupons when the strand over
  comes from the lower left;
* `Canon.FusionCode.underLeft`, `Canon.FusionCode.underRight`: the coupons when it comes from the
  lower right.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.FusionCode

open StringNet.Block (bendBoth)

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The three ends of a summand. -/
abbrev triple {κ : Type w} (u y u' : κ) : List (TangleEnd κ) := [(u, true), (y, true), (u', false)]

/-- A line of three ends is a summand. -/
def tripleIso {κ : Type w} (F : κ → C) (u y u' : κ) :
    endsObject F (triple u y u') ≅ (F u ⊗ F y) ⊗ ((F u')ᘁ : C) :=
  whiskerLeftIso (F u) (whiskerLeftIso (F y) (ρ_ ((F u')ᘁ : C))) ≪≫
    (α_ (F u) (F y) ((F u')ᘁ : C)).symm

/-- The word of the right side of a meridian whose tunnel is entered from the lower left. -/
abbrev overWord (O N B Y : C) : List (TangleEnd C) :=
  [(O, true), (N, false), (B, true), (Y, false), (B, false)]

/-- The word of the right side of a meridian whose tunnel is entered from the lower right. -/
abbrev underWord (O N B Y : C) : List (TangleEnd C) :=
  [(O, true), (N, false), (B, true), (Y, true), (B, false)]

variable [PivotalCategory C] {κ : Type w} {F : κ → C} {o n u y u' : κ}

/-- The left coupon of a tunnel entered from the lower left. -/
def overLeft
    (ψ : 𝟙_ C ⟶ endsObject F [(u, true), (y, true), (u', false), (n, true), (o, false)]) :
    F o ⟶ ((F u ⊗ F y) ⊗ ((F u')ᘁ : C)) ⊗ F n :=
  (ρ_ (F o)).inv ≫ bendBoth (F := F) [] [(o, true)] (triple u y u' ++ [(n, true)]) ψ ≫
    (tensorListAppendIso (endObject F) (triple u y u') [(n, true)]).hom ≫
      ((tripleIso F u y u').hom ⊗ₘ (ρ_ (F n)).hom)

/-- The right coupon of a tunnel entered from the lower left. -/
def overRight
    (φ : 𝟙_ C ⟶ endsObject F [(o, true), (n, false), (u', true), (y, false), (u, false)]) :
    ((F o)ᘁ : C) ⊗ ((F u ⊗ F y) ⊗ ((F u')ᘁ : C)) ⟶ ((F n)ᘁ : C) :=
  ((F o)ᘁ : C) ◁ (tripleIso F u y u').inv ≫
    bendBoth (F := F) [(o, false)] (triple u y u') [(n, false)] φ ≫ (ρ_ ((F n)ᘁ : C)).hom

/-- The left coupon of a tunnel entered from the lower right. -/
def underLeft
    (ψ : 𝟙_ C ⟶ endsObject F [(u', true), (y, false), (u, false), (n, true), (o, false)]) :
    ((F u ⊗ F y) ⊗ ((F u')ᘁ : C)) ⊗ F o ⟶ F n :=
  ((tripleIso F u y u').inv ⊗ₘ (ρ_ (F o)).inv) ≫
    (tensorListAppendIso (endObject F) (triple u y u') [(o, true)]).inv ≫
      bendBoth (F := F) (triple u y u') [(o, true)] [(n, true)] ψ ≫ (ρ_ (F n)).hom

/-- The right coupon of a tunnel entered from the lower right. -/
def underRight
    (φ : 𝟙_ C ⟶ endsObject F [(o, true), (n, false), (u, true), (y, true), (u', false)]) :
    ((F o)ᘁ : C) ⟶ ((F n)ᘁ : C) ⊗ ((F u ⊗ F y) ⊗ ((F u')ᘁ : C)) :=
  (ρ_ ((F o)ᘁ : C)).inv ≫
    bendBoth (F := F) [(o, false)] [] ((n, false) :: triple u y u') φ ≫
      ((F n)ᘁ : C) ◁ (tripleIso F u y u').hom

end Canon.FusionCode

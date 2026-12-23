import Canon.TensorCat.RestrictTwist
import Canon.TensorCat.Ribbon
import Canon.Lemmas.TensorCat.FullSubcategory
import Canon.Lemmas.TensorCat.Pointed
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the restriction of a twist to a full subcategory

General properties: the restriction is the only automorphism of the identity functor of the
subcategory that the inclusion functor carries to `θ`; it is compatible with identities and
composition; the restriction of a twist or of a ribbon structure to a monoidal subcategory
(closed under duals) is again one, and traces are computed in the ambient category.

Example: the pointed braided category of the bicharacter `b(x, y) = 3^(xy)` on `ℤ/6` with
values in `(ℤ/7)ˣ`, with the twist `θ_x = b(x, x)` of its quadratic form. On the subcategory of
the objects of even degree the inherited twist has the values `1`, `4`, `4`; on the subcategory
of the objects of degree zero it is the identity.
-/

namespace TensorCat

namespace RestrictTwistSanity

open CategoryTheory MonoidalCategory Pointed

universe v u

/-! ### General properties -/

section General

variable {C : Type u} [Category.{v} C] (P : ObjectProperty C) (θ : 𝟭 C ≅ 𝟭 C)

/-- The inclusion functor carries the components of the restriction to those of `θ`. -/
theorem ι_map_restrictTwist_hom_app (X : P.FullSubcategory) :
    P.ι.map ((restrictTwist P θ).hom.app X) = θ.hom.app (P.ι.obj X) :=
  rfl

/-- The inclusion functor carries the inverse components of the restriction to those of
`θ`. -/
theorem ι_map_restrictTwist_inv_app (X : P.FullSubcategory) :
    P.ι.map ((restrictTwist P θ).inv.app X) = θ.inv.app (P.ι.obj X) :=
  rfl

/-- The restriction is the only automorphism of the identity functor of the subcategory whose
components the inclusion functor carries to those of `θ`. -/
theorem eq_restrictTwist_of_ι_map (θ' : 𝟭 P.FullSubcategory ≅ 𝟭 P.FullSubcategory)
    (h : ∀ X : P.FullSubcategory, P.ι.map (θ'.hom.app X) = θ.hom.app (P.ι.obj X)) :
    θ' = restrictTwist P θ := by
  ext X : 3
  exact P.ι.map_injective (h X)

/-- The restriction of the identity automorphism is the identity automorphism. -/
theorem restrictTwist_refl : restrictTwist P (Iso.refl (𝟭 C)) = Iso.refl _ := by
  ext X : 3
  exact P.ι.map_injective rfl

/-- The restriction of a composite is the composite of the restrictions. -/
theorem restrictTwist_trans (θ₁ θ₂ : 𝟭 C ≅ 𝟭 C) :
    restrictTwist P (θ₁ ≪≫ θ₂) = restrictTwist P θ₁ ≪≫ restrictTwist P θ₂ := by
  ext X : 3
  exact P.ι.map_injective rfl

end General

/-! ### Twists and ribbon structures -/

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (P : ObjectProperty C) [P.IsMonoidal] (θ : 𝟭 C ≅ 𝟭 C)

/-- The inclusion of a full monoidal subcategory, with the restriction of `θ`, preserves the
ribbon structure. -/
theorem preservesTwist_ι_restrictTwist : PreservesTwist P.ι (restrictTwist P θ) θ :=
  fun _ => rfl

/-- The restriction of a twist to a full monoidal subcategory is a twist. -/
theorem isTwist_restrictTwist (hθ : IsTwist θ) : IsTwist (restrictTwist P θ) := by
  intro X Y
  ext
  exact hθ X.obj Y.obj

variable [RightRigidCategory C] (h : ∀ X : C, P X → P Xᘁ)

/-- The restriction of a ribbon structure to a full monoidal subcategory that contains the
dual of each of its objects is a ribbon structure. -/
theorem isRibbon_restrictTwist (hθ : IsRibbon θ) :
    letI := P.rightRigidFullSubcategory h
    IsRibbon (restrictTwist P θ) := by
  refine ⟨isTwist_restrictTwist P θ hθ.1, fun X => ?_⟩
  ext
  exact hθ.2 X.obj

/-- The trace of an endomorphism of the subcategory for the restriction of `θ` is its trace
in the ambient category. -/
theorem ribbonTrace_restrictTwist_hom {X : P.FullSubcategory} (f : X ⟶ X) :
    letI := P.rightRigidFullSubcategory h
    (ribbonTrace (restrictTwist P θ) f).hom = ribbonTrace θ f.hom :=
  rfl

/-- The trace of the double braiding of two objects of the subcategory for the restriction of
`θ` is the one of the ambient category. -/
theorem sPairing_restrictTwist_hom (X Y : P.FullSubcategory) :
    letI := P.rightRigidFullSubcategory h
    (sPairing (restrictTwist P θ) X Y).hom = sPairing θ X.obj Y.obj :=
  rfl

end Braided

/-! ### A pointed category on `ℤ/6` -/

section ZSix

/-- The unit `3` of `ℤ/7`, a primitive sixth root of unity. -/
def three : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩

/-- The bicharacter `b(x, y) = 3^(xy)` on `ℤ/6` with values in `(ℤ/7)ˣ`. -/
def b67 : Bicharacter (ZMod 6) (ZMod 7) where
  toFun x y := three ^ (x.val * y.val)
  map_add_left := by decide
  map_add_right := by decide

/-- The object of degree `x` of the example category. -/
def ob (x : ZMod 6) : Pointed b67 := ⟨x⟩

/-- The twist of the quadratic form: `θ_x = b(x, x)`. -/
def qTwist : 𝟭 (Pointed b67) ≅ 𝟭 (Pointed b67) := autOfUnits fun x => b67.toFun x x

/-- The objects of even degree. -/
def evenDeg : ObjectProperty (Pointed b67) := fun x => 3 • x.deg = 0

/-- The objects of degree zero. -/
def zeroDeg : ObjectProperty (Pointed b67) := fun x => x.deg = 0

/-- The object of even degree `x` as an object of the subcategory. -/
def even (x : ZMod 6) (h : 3 • x = 0) : evenDeg.FullSubcategory := ⟨ob x, h⟩

/-- The quadratic form of the bicharacter is a twist. -/
theorem isTwist_qTwist : IsTwist qTwist := by
  intro X Y
  apply hom_ext
  have h : ∀ x y : ZMod 6, b67.toFun (x + y) (x + y) =
      b67.toFun x y * b67.toFun y x * (b67.toFun x x * b67.toFun y y) := by decide
  simp [qTwist, h X.deg Y.deg, mul_assoc]

/-- The quadratic form of the bicharacter is a ribbon structure. -/
theorem isRibbon_qTwist : IsRibbon qTwist := by
  refine ⟨isTwist_qTwist, fun X => hom_ext ?_⟩
  have h₁ : scalar (rightAdjointMate (qTwist.hom.app X)) = scalar (qTwist.hom.app X) := by
    simp [rightAdjointMate]
  have h₂ : ∀ x : ZMod 6, b67.toFun (-x) (-x) = b67.toFun x x := by decide
  rw [h₁]
  simp [qTwist, h₂ X.deg]

/-- The twist that the objects of even degree inherit has the values `1`, `4`, `4`. -/
theorem scalar_restrictTwist_evenDeg_values :
    scalar ((restrictTwist evenDeg qTwist).hom.app (even 0 (by decide))).hom = 1 ∧
      scalar ((restrictTwist evenDeg qTwist).hom.app (even 2 (by decide))).hom = 4 ∧
      scalar ((restrictTwist evenDeg qTwist).hom.app (even 4 (by decide))).hom = 4 := by
  decide

/-- The twist that the objects of even degree inherit is not the identity. -/
theorem restrictTwist_evenDeg_ne_refl :
    restrictTwist evenDeg qTwist ≠ Iso.refl (𝟭 evenDeg.FullSubcategory) := by
  intro h
  have h₁ := scalar_restrictTwist_evenDeg_values.2.1
  rw [h] at h₁
  exact absurd h₁ (by decide)

/-- The twist of the ambient category is not the identity, but its restriction to the objects
of degree zero is: restriction forgets the twist outside the subcategory. -/
theorem restrictTwist_zeroDeg_eq_refl :
    qTwist ≠ Iso.refl (𝟭 (Pointed b67)) ∧
      restrictTwist zeroDeg qTwist = Iso.refl (𝟭 zeroDeg.FullSubcategory) := by
  constructor
  · intro h
    have h₁ : scalar (qTwist.hom.app (ob 1)) = 3 := by decide
    rw [h] at h₁
    exact absurd h₁ (by decide)
  · ext X : 3
    apply zeroDeg.ι.map_injective
    apply hom_ext
    have hX : X.obj.deg = 0 := X.property
    show ((b67.toFun X.obj.deg X.obj.deg : (ZMod 7)ˣ) : ZMod 7) = 1
    rw [hX]
    decide

/-- The objects of even degree contain the unit object and are closed under tensor
products. -/
theorem evenDeg_isMonoidal : evenDeg.IsMonoidal where
  prop_unit := by
    show 3 • (0 : ZMod 6) = 0
    decide
  prop_tensor X Y hX hY := by
    show 3 • (X.deg + Y.deg) = 0
    rw [smul_add, show 3 • X.deg = 0 from hX, show 3 • Y.deg = 0 from hY, add_zero]

/-- The dual of an object of even degree has even degree. -/
theorem evenDeg_rightDual (X : Pointed b67) (hX : evenDeg X) : evenDeg Xᘁ := by
  show 3 • (-X.deg) = 0
  rw [smul_neg, show 3 • X.deg = 0 from hX, neg_zero]

/-- The twist that the objects of even degree inherit is a ribbon structure of their
subcategory. -/
theorem isRibbon_restrictTwist_evenDeg :
    haveI := evenDeg_isMonoidal
    letI := evenDeg.rightRigidFullSubcategory evenDeg_rightDual
    IsRibbon (restrictTwist evenDeg qTwist) :=
  haveI := evenDeg_isMonoidal
  isRibbon_restrictTwist evenDeg qTwist evenDeg_rightDual isRibbon_qTwist

end ZSix

end RestrictTwistSanity

end TensorCat

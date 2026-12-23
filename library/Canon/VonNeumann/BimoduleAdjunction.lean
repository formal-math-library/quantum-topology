/-
Adjunctions of bimodules over von Neumann algebras.
-/
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule.Bicategory

/-!
# Adjunctions of bimodules

In the bicategory of bimodules over von Neumann algebras the 1-morphisms are bimodules, composed by
Connes fusion, and the 2-morphisms are intertwiners, composed as operators.

An `M`-`N`-bimodule `X` and an `N`-`M`-bimodule `Y` are adjoint when there are a unit
`s : L²N → Y ⊠_M X` and a counit `r : X ⊠_N Y → L²M` whose zigzag composites
`X → X ⊠ L²N → X ⊠ (Y ⊠ X) → (X ⊠ Y) ⊠ X → L²M ⊠ X → X` and
`Y → L²N ⊠ Y → (Y ⊠ X) ⊠ Y → Y ⊠ (X ⊠ Y) → Y ⊠ L²M → Y` are identities.

## Main definitions

* `VonNeumannAlgebra.Bimodule.IsLeftZigzag`, `VonNeumannAlgebra.Bimodule.IsRightZigzag`: the
  two zigzag identities.
* `VonNeumannAlgebra.Bimodule.Adjunction`: unit and counit with both zigzag identities.
* `VonNeumannAlgebra.Bimodule.IsDualizable`: an adjoint exists.
-/

universe u

open CategoryTheory

noncomputable section

namespace VonNeumannAlgebra.Bimodule

open StandardForm

variable {H K L L' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {Q : VonNeumannAlgebra L'}

section Zigzag

variable {X : Bimodule M N} {Y : Bimodule N M} {S : StandardForm M} {T : StandardForm N}
  (XY : RelativeTensorProduct T X Y) (YX : RelativeTensorProduct S Y X)
  (r : XY.toBimodule ⟶ S.toBimodule) (s : T.toBimodule ⟶ YX.toBimodule)

/-- The zigzag identity on `X`: `X` whiskered with `s`, reassociated, followed by `r` whiskered
with `X` is the identity of `X`, both ends being joined to `X` by unitors. -/
def IsLeftZigzag : Prop :=
  ∃ (XT : RelativeTensorProduct T X T.toBimodule)
    (X_YX : RelativeTensorProduct T X YX.toBimodule)
    (XY_X : RelativeTensorProduct S XY.toBimodule X)
    (SX : RelativeTensorProduct S S.toBimodule X)
    (ρ : XT.toBimodule ≅ X) (α : XY_X.toBimodule ≅ X_YX.toBimodule) (l : SX.toBimodule ≅ X)
    (Xs : XT.toBimodule ⟶ X_YX.toBimodule) (rX : XY_X.toBimodule ⟶ SX.toBimodule),
    IsRightUnitor XT ρ ∧ IsAssociator XY YX XY_X X_YX α ∧ IsLeftUnitor SX l ∧
      IsWhiskerLeft XT X_YX s Xs ∧ IsWhiskerRight XY_X SX r rX ∧
        ρ.inv ≫ Xs ≫ α.inv ≫ rX ≫ l.hom = 𝟙 X

/-- The zigzag identity on `Y`: `s` whiskered with `Y`, reassociated, followed by `Y` whiskered
with `r` is the identity of `Y`, both ends being joined to `Y` by unitors. -/
def IsRightZigzag : Prop :=
  ∃ (TY : RelativeTensorProduct T T.toBimodule Y)
    (YX_Y : RelativeTensorProduct T YX.toBimodule Y)
    (Y_XY : RelativeTensorProduct S Y XY.toBimodule)
    (YS : RelativeTensorProduct S Y S.toBimodule)
    (l : TY.toBimodule ≅ Y) (α : YX_Y.toBimodule ≅ Y_XY.toBimodule) (ρ : YS.toBimodule ≅ Y)
    (sY : TY.toBimodule ⟶ YX_Y.toBimodule) (Yr : Y_XY.toBimodule ⟶ YS.toBimodule),
    IsLeftUnitor TY l ∧ IsAssociator YX XY YX_Y Y_XY α ∧ IsRightUnitor YS ρ ∧
      IsWhiskerRight TY YX_Y s sY ∧ IsWhiskerLeft Y_XY YS r Yr ∧
        l.inv ≫ sY ≫ α.hom ≫ Yr ≫ ρ.hom = 𝟙 Y

end Zigzag

/-- An adjunction of the 1-morphisms `X : M → N` and `Y : N → M` of the bicategory of bimodules:
their two Connes fusions, a unit `L²N → Y ⊠_M X` and a counit `X ⊠_N Y → L²M`, and the two zigzag
identities `(r ⊠ 1) ∘ (1 ⊠ s) = 1_X` and `(1 ⊠ r) ∘ (s ⊠ 1) = 1_Y` of whiskered composites.

See more: bdh-conformal-nets-v p.5
Convention: 2-morphisms are intertwiners, so equivalent to the identity means equal to it; fusions, unitors and associators are any with their values on elementary tensors, which fix them up to unique unitaries. -/
structure Adjunction (S : StandardForm M) (T : StandardForm N)
    (X : BimoduleBicategory.of S ⟶ BimoduleBicategory.of T)
    (Y : BimoduleBicategory.of T ⟶ BimoduleBicategory.of S) where
  /-- The fusion `X ⊠_N Y`. -/
  fusion : RelativeTensorProduct (M := M) (N := N) (P := M) T X Y
  /-- The fusion `Y ⊠_M X`. -/
  fusion' : RelativeTensorProduct (M := N) (N := M) (P := N) S Y X
  /-- The unit. -/
  unit : T.toBimodule ⟶ fusion'.toBimodule
  /-- The counit. -/
  counit : fusion.toBimodule ⟶ S.toBimodule
  /-- The zigzag identity on `X`. -/
  left_zigzag : IsLeftZigzag (X := X) (Y := Y) fusion fusion' counit unit
  /-- The zigzag identity on `Y`. -/
  right_zigzag : IsRightZigzag (X := X) (Y := Y) fusion fusion' counit unit

/-- A bimodule is dualizable when it has an adjoint; a single adjoint is one on
both sides, as the adjoint operators of unit and counit show.

See more: bdh-conformal-nets-v p.6
Convention: the standard forms are existentially quantified, any two being isomorphic. -/
def IsDualizable (X : Bimodule M N) : Prop :=
  ∃ (Y : Bimodule N M) (S : StandardForm M) (T : StandardForm N),
    Nonempty (Adjunction S T X Y)

end VonNeumannAlgebra.Bimodule

end

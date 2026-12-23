import Canon.TensorCat.DualCoend
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The monodromies of the coend of `X ⊗ X∨`

Let `C` be a braided monoidal category with duals and `ι : C ⥤ Ĉ` a monoidal functor to a
monoidal category in which the coend `F = ∫^{L ∈ C} L ⊗ L∨` exists, with its morphisms
`i_L : L ⊗ L∨ ⟶ F` (`TensorCat.IsDualCoend`).  Lyubashenko's monodromies are the endomorphisms
of `X ⊗ F`, `F ⊗ X` and `F ⊗ F` that, on each component `L ⊗ L∨` of `F`, braid one strand of
the component twice with the other factor.

## Main definitions

* `TensorCat.IsLeftMonodromy ι F i X Ω`: `Ω` is the left monodromy `Ω^l_{X,F}` of `X ⊗ F`.
* `TensorCat.IsRightMonodromy ι F i X Ω`: `Ω` is the right monodromy `Ω^r_{F,X}` of `F ⊗ X`.
* `TensorCat.IsCoendMonodromy ι F i Ω`: `Ω` is the monodromy `Ω_{F,F}` of `F ⊗ F`.

The objects of `C` have duals, so tensoring with them preserves the coend and the first two
monodromies exist and are unique as soon as `F` is the coend.  The third asks in addition that
the morphisms `i_L ⊗ i_M` determine the morphisms out of `F ⊗ F`, which holds when tensoring
with `F` preserves the coend.
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (ι : C ⥤ D) [ι.Monoidal]

/-- The endomorphism of `ι A ⊗ ι B` that an endomorphism `t` of `A ⊗ B` induces through the
monoidal functor `ι`: the isomorphism `ι A ⊗ ι B ≅ ι (A ⊗ B)`, then `ι t`, then the
isomorphism back. -/
def onTensor {A B : C} (t : A ⊗ B ⟶ A ⊗ B) : ι.obj A ⊗ ι.obj B ⟶ ι.obj A ⊗ ι.obj B :=
  μ ι A B ≫ ι.map t ≫ δ ι A B

/-- The endomorphism `Ω` of `X ⊗ F` is the left monodromy `Ω^l_{X,F}` of the object `X` of `C`
and the coend `F = ∫^{L ∈ C} L ⊗ L∨` of `Ĉ`: the object `F` with the morphisms
`i_L : L ⊗ L∨ ⟶ F` is the coend, and
`Ω ∘ (X ⊗ i_L) = (X ⊗ i_L) ∘ ((c_{L,X} ∘ c_{X,L}) ⊗ L∨)` for every object `L` of `C`, where
`c` is the braiding of `C`: on the component `L ⊗ L∨`, the object `X` is braided twice with
the strand `L`, and the strand `L∨` is left alone.  These equations determine `Ω`, and an `Ω`
that satisfies them exists, because `X` has a dual, so that tensoring with `X` preserves the
coend.

Convention: `L∨` with `ev : L ⊗ L∨ ⟶ 𝟙` is Mathlib's left dual `ᘁL`; `Ĉ` is any monoidal category with a monoidal functor `ι` from `C`, in the source a cocompletion of `C`; `X` has a dual, so tensoring with `X` preserves the coend and the equations determine `Ω`; the twist of `C` is not used.

See more: lyubashenko-invariants-mcg p.7
See more: lyubashenko-invariants-mcg p.7 -/
def IsLeftMonodromy (F : D) (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F) (X : C)
    (Ω : ι.obj X ⊗ F ⟶ ι.obj X ⊗ F) : Prop :=
  IsDualCoend ι F i ∧ ∀ L : C, ι.obj X ◁ i L ≫ Ω =
    onTensor ι ((α_ X L (ᘁL : C)).inv ≫ ((β_ X L).hom ≫ (β_ L X).hom) ▷ (ᘁL : C) ≫
      (α_ X L (ᘁL : C)).hom) ≫ ι.obj X ◁ i L

/-- The endomorphism `Ω` of `F ⊗ X` is the right monodromy `Ω^r_{F,X}` of the coend
`F = ∫^{L ∈ C} L ⊗ L∨` of `Ĉ` and the object `X` of `C`: the object `F` with the morphisms
`i_L : L ⊗ L∨ ⟶ F` is the coend, and
`Ω ∘ (i_L ⊗ X) = (i_L ⊗ X) ∘ (L ⊗ (c_{X,L∨} ∘ c_{L∨,X}))` for every object `L` of `C`, where
`c` is the braiding of `C`: on the component `L ⊗ L∨`, the object `X` is braided twice with
the strand `L∨`, and the strand `L` is left alone.  These equations determine `Ω`, and an `Ω`
that satisfies them exists, because `X` has a dual, so that tensoring with `X` preserves the
coend.

Convention: `L∨` with `ev : L ⊗ L∨ ⟶ 𝟙` is Mathlib's left dual `ᘁL`; `Ĉ` is any monoidal category with a monoidal functor `ι` from `C`, in the source a cocompletion of `C`; `X` has a dual, so tensoring with `X` preserves the coend and the equations determine `Ω`; the twist of `C` is not used.

See more: lyubashenko-invariants-mcg p.7
See more: lyubashenko-invariants-mcg p.7 -/
def IsRightMonodromy (F : D) (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F) (X : C)
    (Ω : F ⊗ ι.obj X ⟶ F ⊗ ι.obj X) : Prop :=
  IsDualCoend ι F i ∧ ∀ L : C, i L ▷ ι.obj X ≫ Ω =
    onTensor ι ((α_ L (ᘁL : C) X).hom ≫ L ◁ ((β_ (ᘁL : C) X).hom ≫ (β_ X (ᘁL : C)).hom) ≫
      (α_ L (ᘁL : C) X).inv) ≫ i L ▷ ι.obj X

/-- The endomorphism `Ω` of `F ⊗ F` is the monodromy `Ω_{F,F}` of the coend
`F = ∫^{L ∈ C} L ⊗ L∨` of `Ĉ` with itself: the object `F` with the morphisms
`i_L : L ⊗ L∨ ⟶ F` is the coend, the morphisms out of `F ⊗ F` are determined by their
restrictions along the morphisms `i_L ⊗ i_M`, and
`Ω ∘ (i_L ⊗ i_M) = (i_L ⊗ i_M) ∘ (L ⊗ (c_{M,L∨} ∘ c_{L∨,M}) ⊗ M∨)` for all objects `L` and `M`
of `C`, where `c` is the braiding of `C`: the strand `L∨` of the first component and the strand
`M` of the second are braided twice with each other, and the strands `L` and `M∨` are left
alone.  The second condition holds when tensoring with `F` preserves the coend, as it does in
the source; with it, the equations determine `Ω`.

Convention: `L∨` with `ev : L ⊗ L∨ ⟶ 𝟙` is Mathlib's left dual `ᘁL`; `Ĉ` is any monoidal category with a monoidal functor `ι` from `C`, in the source a cocompletion of `C`, and the morphisms of `C` are read in `Ĉ` through `ι`; the twist of `C` is not used.

See more: lyubashenko-invariants-mcg p.7
See more: lyubashenko-invariants-mcg p.7 -/
def IsCoendMonodromy (F : D) (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F)
    (Ω : F ⊗ F ⟶ F ⊗ F) : Prop :=
  IsDualCoend ι F i ∧
    (∀ ⦃Z : D⦄ (a b : F ⊗ F ⟶ Z),
      (∀ L M : C, (i L ⊗ₘ i M) ≫ a = (i L ⊗ₘ i M) ≫ b) → a = b) ∧
    ∀ L M : C, (i L ⊗ₘ i M) ≫ Ω =
      onTensor ι ((α_ L (ᘁL : C) (M ⊗ (ᘁM : C))).hom ≫
        L ◁ ((α_ (ᘁL : C) M (ᘁM : C)).inv ≫
          ((β_ (ᘁL : C) M).hom ≫ (β_ M (ᘁL : C)).hom) ▷ (ᘁM : C) ≫
          (α_ (ᘁL : C) M (ᘁM : C)).hom) ≫
        (α_ L (ᘁL : C) (M ⊗ (ᘁM : C))).inv) ≫ (i L ⊗ₘ i M)

end TensorCat

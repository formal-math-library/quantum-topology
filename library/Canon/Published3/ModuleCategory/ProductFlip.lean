/-
Module categories over a Deligne product that are flips of bimodule categories.
-/
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat
import Canon.Published3.ModuleCategory.Flip
import Canon.TensorCat.TC.Product

/-!
# Flips of bimodule categories over a Deligne product

A `C`–`D`-bimodule category `M` is a left module category over the pairs of `C × Dᴹᵒᵖ`
(`Published3.flipToLeft`) and a right module category over those of `Cᴹᵒᵖ × D`
(`Published3.flipToRight`). For finite tensor categories it is a module category over the Deligne
product of the two categories, which is known up to equivalence only, and so is the flipped module
category. The structures here say what it means that a given module category is the flip of `M`.

* `Published3.LeftFlip P M N`: the left module category `N` over `C ⊠ Dᴹᵒᵖ` is the flip of `M`.
* `Published3.RightFlip P M N`: the right module category `N` over `Cᴹᵒᵖ ⊠ D` is the flip of `M`.
-/

namespace Published3

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxMonoidal

universe w

variable {k : Type w} [Field k] {C D A : FinTensorCat.{w, w, w + 1} k}

attribute [local instance] flipToLeft flipToRight

/-- The left module category `N` over `A = C ⊠ Dᴹᵒᵖ` is the *flip* of the `C`–`D`-bimodule category
`M`, the right action being moved to the left: an equivalence `E : M ⥤ N` and isomorphisms
`E ((c ⊙ₗ m) ⊙ᵣ d) ≅ (c ⊠ d) ⊙ₗ E m`, natural in `c`, `m` and `d` and compatible with the
associators and the unitors of the two actions.

See more: dsps-dualizable-tensor-categories p.47
See more: egno-tensor-categories p.153
Convention: for finite tensor categories and finite bimodule categories, which have Deligne products; a module category is a bimodule category on whose other side vector spaces act; the flip is given up to equivalence, as the Deligne product is. -/
structure LeftFlip (P : FinTensorCat.Product C D.mop A) (M : FinBimodCat k C D)
    (N : FinBimodCat k A (FinTensorCat.vect k)) where
  /-- The functor from the bimodule category to the module category. -/
  functor : M.carrier ⥤ N.carrier
  isEquivalence : functor.IsEquivalence
  /-- The functor takes the action of `C × Dᴹᵒᵖ` to the action of the Deligne product. -/
  iso (x : C.carrier × D.carrierᴹᵒᵖ) (m : M.carrier) :
    functor.obj (x ⊙ₗ m) ≅ P.functor.obj x ⊙ₗ functor.obj m
  naturality_left {x x' : C.carrier × D.carrierᴹᵒᵖ} (f : x ⟶ x') (m : M.carrier) :
    functor.map (f ⊵ₗ m) ≫ (iso x' m).hom = (iso x m).hom ≫ P.functor.map f ⊵ₗ functor.obj m
  naturality_right (x : C.carrier × D.carrierᴹᵒᵖ) {m m' : M.carrier} (g : m ⟶ m') :
    functor.map (x ⊴ₗ g) ≫ (iso x m').hom = (iso x m).hom ≫ P.functor.obj x ⊴ₗ functor.map g
  associativity (x x' : C.carrier × D.carrierᴹᵒᵖ) (m : M.carrier) :
    (iso (x ⊗ x') m).hom ≫ δ P.functor x x' ⊵ₗ functor.obj m ≫
        (αₗ (P.functor.obj x) (P.functor.obj x') (functor.obj m)).hom =
      functor.map (αₗ x x' m).hom ≫ (iso x (x' ⊙ₗ m)).hom ≫ P.functor.obj x ⊴ₗ (iso x' m).hom
  unitality (m : M.carrier) :
    (iso (𝟙_ (C.carrier × D.carrierᴹᵒᵖ)) m).hom ≫ η P.functor ⊵ₗ functor.obj m ≫
        (λₗ (functor.obj m)).hom =
      functor.map (λₗ m).hom

/-- The right module category `N` over `A = Cᴹᵒᵖ ⊠ D` is the *flip* of the `C`–`D`-bimodule category
`M`, the left action being moved to the right: an equivalence `E : M ⥤ N` and isomorphisms
`E ((c ⊙ₗ m) ⊙ᵣ d) ≅ E m ⊙ᵣ (c ⊠ d)`, natural in `c`, `m` and `d` and compatible with the
associators and the unitors of the two actions.

See more: dsps-dualizable-tensor-categories p.47
Convention: for finite tensor categories and finite bimodule categories, which have Deligne products; a module category is a bimodule category on whose other side vector spaces act; the flip is given up to equivalence, as the Deligne product is. -/
structure RightFlip (P : FinTensorCat.Product C.mop D A) (M : FinBimodCat k C D)
    (N : FinBimodCat k (FinTensorCat.vect k) A) where
  /-- The functor from the bimodule category to the module category. -/
  functor : M.carrier ⥤ N.carrier
  isEquivalence : functor.IsEquivalence
  /-- The functor takes the action of `Cᴹᵒᵖ × D` to the action of the Deligne product. -/
  iso (m : M.carrier) (x : C.carrierᴹᵒᵖ × D.carrier) :
    functor.obj (m ⊙ᵣ x) ≅ functor.obj m ⊙ᵣ P.functor.obj x
  naturality_left {m m' : M.carrier} (g : m ⟶ m') (x : C.carrierᴹᵒᵖ × D.carrier) :
    functor.map (g ⊵ᵣ x) ≫ (iso m' x).hom = (iso m x).hom ≫ functor.map g ⊵ᵣ P.functor.obj x
  naturality_right (m : M.carrier) {x x' : C.carrierᴹᵒᵖ × D.carrier} (f : x ⟶ x') :
    functor.map (m ⊴ᵣ f) ≫ (iso m x').hom = (iso m x).hom ≫ functor.obj m ⊴ᵣ P.functor.map f
  associativity (m : M.carrier) (x x' : C.carrierᴹᵒᵖ × D.carrier) :
    (iso m (x ⊗ x')).hom ≫ functor.obj m ⊴ᵣ δ P.functor x x' ≫
        (αᵣ (functor.obj m) (P.functor.obj x) (P.functor.obj x')).hom =
      functor.map (αᵣ m x x').hom ≫ (iso (m ⊙ᵣ x) x').hom ≫ (iso m x).hom ⊵ᵣ P.functor.obj x'
  unitality (m : M.carrier) :
    (iso m (𝟙_ (C.carrierᴹᵒᵖ × D.carrier))).hom ≫ functor.obj m ⊴ᵣ η P.functor ≫
        (ρᵣ (functor.obj m)).hom =
      functor.map (ρᵣ m).hom

end Published3

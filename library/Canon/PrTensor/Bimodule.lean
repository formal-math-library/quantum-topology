/-
Bimodule categories over tensor categories in the presentable setting, cocontinuous bimodule
functors between them, and the relative Deligne–Kelly tensor product.
-/
import Canon.PrTensor.Cells
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.BimoduleFunctorCategory
import Canon.TensorCat.RelativeDeligne
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Bimodule categories in the presentable setting

The Morita theory of tensor categories of Brochier, Jordan and Snyder has tensor categories
in the presentable setting as objects, bimodule categories as 1-morphisms, bimodule functors
as 2-morphisms and bimodule transformations as 3-morphisms; 1-morphisms are composed by the
relative Deligne–Kelly tensor product. This file bundles these cells.

* `PrTensor.BimodCatB C D`: a bimodule category, with `C` acting on the left and `D` on the
  right, both actions cocontinuous and linear in each variable.
* `PrTensor.BimodCatB.regular C`: the tensor category `C` as a bimodule category over itself.
* `PrTensor.BimodCatB.Hom M N`: cocontinuous bimodule functors.
* `PrTensor.BimodCatB.bicategory`: the bicategory of bimodule categories, cocontinuous
  bimodule functors `M ⟶ N` and bimodule transformations.
* `PrTensor.IsRelativeDeligneKellyProduct k B`: the balanced functor `B : M × N → Q` is
  universal among cocontinuous balanced functors.
* `PrTensor.BimodCatB.Composite M N Q`: a presentation of `Q` as the composite of `M` and
  `N`, their relative Deligne–Kelly tensor product over the middle tensor category.

The coherence data are those of `TensorCat.BimoduleCategory`, `TensorCat.BimoduleFunctor`,
`TensorCat.IsBimoduleTransformation`, `TensorCat.BalancedFunctor` and
`TensorCat.BalancedFunctor.BimoduleStructure`.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

/-- A bimodule category between tensor categories `C` and `D` in the presentable setting: a
locally presentable `k`-linear category with a left action of `C` and a right action of `D`,
each of them cocontinuous and linear in each variable, and with a middle associator
`(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)` compatible with the associators and unitors of the two
actions. These are the 1-morphisms of the Morita theory of tensor categories.

See more: brochier-jordan-snyder-dualizability p.26 -/
structure BimodCatB (C D : TensCat k) where
  /-- The type of objects. -/
  carrier : Type (u + 1)
  [category : Category.{u} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear k carrier]
  [leftAction : MonoidalLeftAction C.carrier carrier]
  [rightAction : MonoidalRightAction D.carrier carrier]
  [bimodule : TensorCat.BimoduleCategory C.carrier D.carrier carrier]
  /-- The underlying category is locally presentable. -/
  isLocallyPresentable : IsLocallyPresentable.{u} carrier
  /-- The left action is cocontinuous and linear in each variable. -/
  leftAction_bilinear :
    IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction C.carrier carrier)
  /-- The right action is cocontinuous and linear in each variable. -/
  rightAction_bilinear :
    IsCocontinuousBilinear k (MonoidalRightAction.curriedAction D.carrier carrier)

namespace BimodCatB

variable {C D : TensCat k}

instance instCategory (M : BimodCatB C D) : Category.{u} M.carrier :=
  M.category

instance instPreadditive (M : BimodCatB C D) : Preadditive M.carrier :=
  M.preadditive

instance instLinear (M : BimodCatB C D) : Linear k M.carrier :=
  M.linear

instance instMonoidalLeftAction (M : BimodCatB C D) : MonoidalLeftAction C.carrier M.carrier :=
  M.leftAction

instance instMonoidalRightAction (M : BimodCatB C D) :
    MonoidalRightAction D.carrier M.carrier :=
  M.rightAction

instance instBimoduleCategory (M : BimodCatB C D) :
    TensorCat.BimoduleCategory C.carrier D.carrier M.carrier :=
  M.bimodule

/-- The identity bimodule category of a tensor category `C` in the presentable setting: the
category `C` itself, with `C` acting on both sides by the tensor product and the associator
as middle associator. It is the identity 1-morphism of `C`. -/
@[reducible]
def regular (C : TensCat k) : BimodCatB C C where
  carrier := C.carrier
  isLocallyPresentable := C.isPrTensor.locallyPresentable
  leftAction_bilinear := C.isPrTensor.isCocontinuousBilinear_curriedTensor
  rightAction_bilinear :=
    ⟨C.isPrTensor.isCocontinuousBilinear_curriedTensor.2,
      C.isPrTensor.isCocontinuousBilinear_curriedTensor.1⟩

/-- A morphism of bimodule categories in the presentable setting: a bimodule functor, that
is a functor with isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m` and `F (m ⊙ᵣ d) ≅ F m ⊙ᵣ d` that
are natural, satisfy the associativity and unit laws of the two actions and are compatible
with the middle associators, whose underlying functor is linear and preserves small
colimits. These are the 2-morphisms of the Morita theory of tensor categories.

See more: brochier-jordan-snyder-dualizability p.26 -/
structure Hom (M N : BimodCatB C D) where
  /-- The underlying bimodule functor. -/
  toBimoduleFunctor : TensorCat.BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier
  /-- The underlying functor preserves small colimits. -/
  preservesColimits : PreservesColimitsOfSize.{u, u} toBimoduleFunctor.toFunctor

/-- Cocontinuous bimodule functors from `M` to `N` form a category whose morphisms are the
bimodule transformations of the underlying bimodule functors. -/
instance homCategory (M N : BimodCatB C D) : Category (Hom M N) where
  Hom F G := F.toBimoduleFunctor ⟶ G.toBimoduleFunctor
  id F := 𝟙 F.toBimoduleFunctor
  comp η θ := η ≫ θ

@[simp]
theorem Hom.id_val_app {M N : BimodCatB C D} (F : Hom M N) (m : M.carrier) :
    (𝟙 F : F ⟶ F).1.app m = 𝟙 (F.toBimoduleFunctor.toFunctor.obj m) :=
  rfl

@[simp]
theorem Hom.comp_val_app {M N : BimodCatB C D} {F G H : Hom M N} (η : F ⟶ G) (θ : G ⟶ H)
    (m : M.carrier) : (η ≫ θ).1.app m = η.1.app m ≫ θ.1.app m :=
  rfl

/-- The bicategory whose objects are the bimodule categories between the tensor categories
`C` and `D` in the presentable setting, whose 1-morphisms are the cocontinuous bimodule
functors and whose 2-morphisms are the bimodule transformations: the natural transformations
of the underlying functors that commute with the lineators of both actions. Composition of
1-morphisms is composition of functors, in diagrammatic order; the associators and unitors
have identity components. These are the 1-, 2- and 3-morphisms of the Morita theory of
tensor categories between two of its objects.

See more: dsps-dualizable-tensor-categories p.40 -/
instance bicategory : Bicategory (BimodCatB C D) where
  Hom := Hom
  id M :=
    ⟨TensorCat.BimoduleFunctor.id k C.carrier D.carrier M.carrier,
      (inferInstance : PreservesColimitsOfSize.{u, u} (𝟭 M.carrier))⟩
  comp F G :=
    ⟨F.toBimoduleFunctor.comp G.toBimoduleFunctor, by
      have := F.preservesColimits
      have := G.preservesColimits
      exact (inferInstance : PreservesColimitsOfSize.{u, u}
        (F.toBimoduleFunctor.toFunctor ⋙ G.toBimoduleFunctor.toFunctor))⟩
  homCategory M N := homCategory M N
  whiskerLeft F _ _ η := TensorCat.BimoduleFunctor.whiskerLeft F.toBimoduleFunctor η
  whiskerRight η H := TensorCat.BimoduleFunctor.whiskerRight η H.toBimoduleFunctor
  associator F G H :=
    { hom := (TensorCat.BimoduleFunctor.associator F.toBimoduleFunctor G.toBimoduleFunctor
        H.toBimoduleFunctor).hom
      inv := (TensorCat.BimoduleFunctor.associator F.toBimoduleFunctor G.toBimoduleFunctor
        H.toBimoduleFunctor).inv
      hom_inv_id := (TensorCat.BimoduleFunctor.associator F.toBimoduleFunctor
        G.toBimoduleFunctor H.toBimoduleFunctor).hom_inv_id
      inv_hom_id := (TensorCat.BimoduleFunctor.associator F.toBimoduleFunctor
        G.toBimoduleFunctor H.toBimoduleFunctor).inv_hom_id }
  leftUnitor F :=
    { hom := (TensorCat.BimoduleFunctor.leftUnitor F.toBimoduleFunctor).hom
      inv := (TensorCat.BimoduleFunctor.leftUnitor F.toBimoduleFunctor).inv
      hom_inv_id := (TensorCat.BimoduleFunctor.leftUnitor F.toBimoduleFunctor).hom_inv_id
      inv_hom_id := (TensorCat.BimoduleFunctor.leftUnitor F.toBimoduleFunctor).inv_hom_id }
  rightUnitor F :=
    { hom := (TensorCat.BimoduleFunctor.rightUnitor F.toBimoduleFunctor).hom
      inv := (TensorCat.BimoduleFunctor.rightUnitor F.toBimoduleFunctor).inv
      hom_inv_id := (TensorCat.BimoduleFunctor.rightUnitor F.toBimoduleFunctor).hom_inv_id
      inv_hom_id := (TensorCat.BimoduleFunctor.rightUnitor F.toBimoduleFunctor).inv_hom_id }
  whiskerLeft_id F G := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  whiskerLeft_comp F _ _ _ η θ := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  id_whiskerLeft η := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  comp_whiskerLeft F G _ _ η := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  id_whiskerRight F G := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  comp_whiskerRight η θ H := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  whiskerRight_id η := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  whiskerRight_comp η G H := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  whisker_assoc F _ _ η H := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  whisker_exchange η θ := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  pentagon F G H I := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp
  triangle F G := by
    apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    simp

@[simp]
theorem id_toBimoduleFunctor (M : BimodCatB C D) :
    (𝟙 M : M ⟶ M).toBimoduleFunctor =
      TensorCat.BimoduleFunctor.id k C.carrier D.carrier M.carrier :=
  rfl

@[simp]
theorem comp_toBimoduleFunctor {M N P : BimodCatB C D} (F : M ⟶ N) (G : N ⟶ P) :
    (F ≫ G).toBimoduleFunctor = F.toBimoduleFunctor.comp G.toBimoduleFunctor :=
  rfl

end BimodCatB

section RelativeProduct

variable (k)
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction C M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]

variable (C M N) in
/-- The property of a balanced functor `M × N → L` of being cocontinuous in each variable.
Its full subcategory is the category of cocontinuous balanced functors and balanced
transformations. -/
def cocontinuousBalanced (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L] :
    ObjectProperty (TensorCat.BalancedFunctor k C M N L) :=
  fun F => IsCocontinuousBilinear k F.functor

/-- Composition with a cocontinuous balanced functor `B : M × N → Q`, as a functor from the
category of cocontinuous linear functors `Q ⥤ L` to the category of cocontinuous balanced
functors `M × N → L`: `G ↦ G ∘ B` on objects, with balancing the image under `G` of that
of `B`, and whiskering on morphisms. -/
def postcompBalanced (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
    (B : TensorCat.BalancedFunctor k C M N Q) (hB : IsCocontinuousBilinear k B.functor) :
    (cocontinuousLinear k Q L).FullSubcategory ⥤
      (cocontinuousBalanced k C M N L).FullSubcategory :=
  (cocontinuousBalanced k C M N L).lift
    (ObjectProperty.ιOfLE
        (show cocontinuousLinear k Q L ≤ TensorCat.rightExactLinear k Q L from
          fun _ hG => IsCocontinuousLinear.isRightExactLinear k hG) ⋙
      B.postcompFunctor L)
    fun G => ⟨fun m => (hB.1 m).comp k G.property, fun n => (hB.2 n).comp k G.property⟩

/-- A balanced functor `B : M × N → Q`, where the monoidal category `C` acts on `M` from
the right and on `N` from the left, exhibits `Q` as a relative Deligne–Kelly tensor product
of `M` and `N` over `C` when `Q` is locally presentable, `B` is cocontinuous and linear in
each variable and, for every locally presentable `k`-linear category `L`, composition with
`B` is an equivalence from the category of cocontinuous linear functors `Q ⥤ L` to the
category of cocontinuous `C`-balanced functors `M × N → L`.

Convention: balanced functors are given on the product `M × N` in curried form, which for cocontinuous bilinear functors is the same as a functor out of the Deligne–Kelly product of `M` and `N`.

See more: brochier-jordan-snyder-dualizability p.26 -/
structure IsRelativeDeligneKellyProduct (B : TensorCat.BalancedFunctor k C M N Q) : Prop where
  /-- The target is locally presentable. -/
  isLocallyPresentable : IsLocallyPresentable.{u} Q
  /-- The functor is cocontinuous and `k`-linear in each variable. -/
  isCocontinuousBilinear : IsCocontinuousBilinear k B.functor
  /-- Composition with `B` is an equivalence onto balanced functors, for each target. -/
  isEquivalence (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
    [IsLocallyPresentable.{u} L] : (postcompBalanced k L B isCocontinuousBilinear).IsEquivalence

end RelativeProduct

/-- A presentation of the bimodule category `Q`, from `A` to `C`, as the composite of the
bimodule categories `M`, from `A` to `B`, and `N`, from `B` to `C`: a `B`-balanced functor
`M × N → Q` that exhibits `Q` as the relative Deligne–Kelly tensor product of `M` and `N`
over `B`, together with lineators `(a ⊙ₗ m) ⊠ n ≅ a ⊙ₗ (m ⊠ n)` and
`m ⊠ (n ⊙ᵣ c) ≅ (m ⊠ n) ⊙ᵣ c` that make it commute with the outer actions. The lineators
are given as linear structures, in the sense of Mathlib, on the functors `- ⊠ n` and
`m ⊠ -`. This is the composition of 1-morphisms of the Morita theory of tensor categories.

Convention: the induced outer actions on `M ⊠_B N` are recorded as actions with which the universal functor commutes through lineators coherent with the balancing and the middle associators; every relative product of bimodule categories carries such actions (`PrTensor.BimodCatB.exists_composite_of_isRelativeDeligneKellyProduct`), unique up to bimodule equivalence (`PrTensor.BimodCatB.Composite.exists_hom_isEquivalence`).

See more: brochier-jordan-snyder-dualizability p.41
See more: brochier-jordan-snyder-dualizability p.42
See more: brochier-jordan-snyder-dualizability p.4 -/
structure BimodCatB.Composite {A B C : TensCat k} (M : BimodCatB A B) (N : BimodCatB B C)
    (Q : BimodCatB A C) where
  /-- The balanced functor `(m, n) ↦ m ⊠ n`. -/
  functor : TensorCat.BalancedFunctor k B.carrier M.carrier N.carrier Q.carrier
  /-- The balanced functor commutes with the left actions of `A` and the right actions of
  `C`, compatibly with each other and with the balancing. -/
  bimoduleStructure : functor.BimoduleStructure A.carrier C.carrier
  /-- The balanced functor is universal. -/
  isRelativeDeligneKellyProduct : IsRelativeDeligneKellyProduct k functor

/-- In a composite, for every `n` the functor `m ↦ m ⊠ n` commutes with the left actions of
`A`. -/
instance BimodCatB.Composite.leftLinear {A B C : TensCat k} {M : BimodCatB A B}
    {N : BimodCatB B C} {Q : BimodCatB A C} (c : BimodCatB.Composite M N Q) (n : N.carrier) :
    Functor.LeftLinear (c.functor.functor.flip.obj n) A.carrier :=
  c.bimoduleStructure.1.1 n

/-- In a composite, for every `m` the functor `n ↦ m ⊠ n` commutes with the right actions of
`C`. -/
instance BimodCatB.Composite.rightLinear {A B C : TensCat k} {M : BimodCatB A B}
    {N : BimodCatB B C} {Q : BimodCatB A C} (c : BimodCatB.Composite M N Q) (m : M.carrier) :
    Functor.RightLinear (c.functor.functor.obj m) C.carrier :=
  c.bimoduleStructure.1.2 m

end PrTensor

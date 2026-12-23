/-
The Deligne–Kelly product of bimodule categories, of bimodule functors and of bimodule
transformations in the presentable setting, as relations.
-/
import Canon.PrTensor.Bimodule

/-!
# The monoidal product of bimodule categories, bimodule functors and transformations

The monoidal product of the Morita theory of tensor categories of Brochier, Jordan and
Snyder is the Deligne–Kelly tensor product. No construction of it is chosen here. Instead:

* `PrTensor.BimodCatB.ExternalProduct M N TA TB P` is a presentation of the bimodule category
  `P` as the product of the bimodule categories `M` and `N`: a universal functor
  `M × N → P`, cocontinuous and linear in each variable, that carries the componentwise
  actions on `M × N` to the actions on `P` of the products presented by `TA` and `TB`;
* `PrTensor.BimodCatB.IsProductVia E E' F G H e`: the isomorphisms
  `e m n : H (m ⊠ n) ≅ F m ⊠ G n` (`PrTensor.BimodCatB.ProductComparison`) present the
  bimodule functor `H` as a product of the bimodule functors `F` and `G`;
* `PrTensor.BimodCatB.IsProductFunctor E E' F G H`: the bimodule functor `H` is a product of
  the bimodule functors `F` and `G`, presented as such by some isomorphisms;
* `PrTensor.BimodCatB.IsProductTransformation E E' e e' α β γ`: the bimodule transformation
  `γ` is the product of the bimodule transformations `α` and `β`, through presentations `e`
  and `e'` of its source and of its target as products.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.OplaxMonoidal

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A₁ A₂ A B₁ B₂ B : TensCat k}

/-- A presentation of the bimodule category `P` as the Deligne–Kelly product of the
bimodule categories `M`, from `A₁` to `B₁`, and `N`, from `A₂` to `B₂`, where the tensor
categories `A` and `B` acting on `P` are presented as `A₁ ⊠ A₂` and `B₁ ⊠ B₂` by `TA` and
`TB`. It consists of
* a functor of two variables `(m, n) ↦ m ⊠ n` from `M × N` to `P` that is universal among
  the functors cocontinuous and linear in each variable;
* isomorphisms `(a₁ ⊙ₗ m) ⊠ (a₂ ⊙ₗ n) ≅ (a₁ ⊠ a₂) ⊙ₗ (m ⊠ n)` and
  `(m ⊙ᵣ b₁) ⊠ (n ⊙ᵣ b₂) ≅ (m ⊠ n) ⊙ᵣ (b₁ ⊠ b₂)`, natural in all variables, compatible
  with the associators and unitors of the actions through the monoidal structures of `TA`
  and `TB`, and with the middle associators of `M`, `N` and `P`.

This is the monoidal product of 1-morphisms of the Morita theory of tensor categories.

Convention: `M ⊠ N` is of bimodules alone (centrings: `CenteredBimod.Product`) and taken through a presentation: a universal bilinear `M ⥤ N ⥤ P` (curried) with which `P`'s actions commute by coherent isomorphisms; these are forced (proved: `exists_iso_curriedLeftAction`, `isLeftActionAssoc_iff`).

See more: brochier-jordan-snyder-dualizability p.4
See more: brochier-jordan-snyder-dualizability p.22 -/
structure BimodCatB.ExternalProduct (M : BimodCatB A₁ B₁) (N : BimodCatB A₂ B₂)
    (TA : TensCat.Product A₁ A₂ A) (TB : TensCat.Product B₁ B₂ B) (P : BimodCatB A B) where
  /-- The functor `(m, n) ↦ m ⊠ n`. -/
  functor : M.carrier ⥤ N.carrier ⥤ P.carrier
  /-- The functor is a universal cocontinuous bilinear functor. -/
  isDeligneKellyProduct : IsDeligneKellyProduct k functor
  /-- The isomorphism `(a₁ ⊙ₗ m) ⊠ (a₂ ⊙ₗ n) ≅ (a₁ ⊠ a₂) ⊙ₗ (m ⊠ n)`. -/
  leftIso (a₁ : A₁.carrier) (a₂ : A₂.carrier) (m : M.carrier) (n : N.carrier) :
    (functor.obj (a₁ ⊙ₗ m)).obj (a₂ ⊙ₗ n) ≅ TA.functor.obj (a₁, a₂) ⊙ₗ (functor.obj m).obj n
  /-- The isomorphism `(m ⊙ᵣ b₁) ⊠ (n ⊙ᵣ b₂) ≅ (m ⊠ n) ⊙ᵣ (b₁ ⊠ b₂)`. -/
  rightIso (m : M.carrier) (n : N.carrier) (b₁ : B₁.carrier) (b₂ : B₂.carrier) :
    (functor.obj (m ⊙ᵣ b₁)).obj (n ⊙ᵣ b₂) ≅ (functor.obj m).obj n ⊙ᵣ TB.functor.obj (b₁, b₂)
  leftIso_naturality {a₁ a₁' : A₁.carrier} {a₂ a₂' : A₂.carrier} {m m' : M.carrier}
      {n n' : N.carrier} (f₁ : a₁ ⟶ a₁') (f₂ : a₂ ⟶ a₂') (g : m ⟶ m') (h : n ⟶ n') :
    (functor.map (f₁ ⊙ₗₘ g)).app (a₂ ⊙ₗ n) ≫ (functor.obj (a₁' ⊙ₗ m')).map (f₂ ⊙ₗₘ h) ≫
        (leftIso a₁' a₂' m' n').hom =
      (leftIso a₁ a₂ m n).hom ≫
        (TA.functor.map (Prod.mkHom f₁ f₂) ⊙ₗₘ ((functor.map g).app n ≫ (functor.obj m').map h))
  rightIso_naturality {m m' : M.carrier} {n n' : N.carrier} {b₁ b₁' : B₁.carrier}
      {b₂ b₂' : B₂.carrier} (g : m ⟶ m') (h : n ⟶ n') (f₁ : b₁ ⟶ b₁') (f₂ : b₂ ⟶ b₂') :
    (functor.map (g ⊙ᵣₘ f₁)).app (n ⊙ᵣ b₂) ≫ (functor.obj (m' ⊙ᵣ b₁')).map (h ⊙ᵣₘ f₂) ≫
        (rightIso m' n' b₁' b₂').hom =
      (rightIso m n b₁ b₂).hom ≫
        (((functor.map g).app n ≫ (functor.obj m').map h) ⊙ᵣₘ TB.functor.map (Prod.mkHom f₁ f₂))
  leftIso_associativity (a₁ a₁' : A₁.carrier) (a₂ a₂' : A₂.carrier) (m : M.carrier)
      (n : N.carrier) :
    (functor.map (αₗ a₁ a₁' m).hom).app ((a₂ ⊗ a₂') ⊙ₗ n) ≫
        (functor.obj (a₁ ⊙ₗ a₁' ⊙ₗ m)).map (αₗ a₂ a₂' n).hom ≫
          (leftIso a₁ a₂ (a₁' ⊙ₗ m) (a₂' ⊙ₗ n)).hom ≫
            (TA.functor.obj (a₁, a₂) ⊴ₗ (leftIso a₁' a₂' m n).hom) =
      (leftIso (a₁ ⊗ a₁') (a₂ ⊗ a₂') m n).hom ≫
        (δ TA.functor (a₁, a₂) (a₁', a₂') ⊵ₗ (functor.obj m).obj n) ≫
          (αₗ (TA.functor.obj (a₁, a₂)) (TA.functor.obj (a₁', a₂')) ((functor.obj m).obj n)).hom
  leftIso_unitality (m : M.carrier) (n : N.carrier) :
    (leftIso (𝟙_ A₁.carrier) (𝟙_ A₂.carrier) m n).hom ≫
        (η TA.functor ⊵ₗ (functor.obj m).obj n) ≫ (λₗ ((functor.obj m).obj n)).hom =
      (functor.map (λₗ m).hom).app (𝟙_ A₂.carrier ⊙ₗ n) ≫ (functor.obj m).map (λₗ n).hom
  rightIso_associativity (m : M.carrier) (n : N.carrier) (b₁ b₁' : B₁.carrier)
      (b₂ b₂' : B₂.carrier) :
    (functor.map (αᵣ m b₁ b₁').hom).app (n ⊙ᵣ (b₂ ⊗ b₂')) ≫
        (functor.obj ((m ⊙ᵣ b₁) ⊙ᵣ b₁')).map (αᵣ n b₂ b₂').hom ≫
          (rightIso (m ⊙ᵣ b₁) (n ⊙ᵣ b₂) b₁' b₂').hom ≫
            ((rightIso m n b₁ b₂).hom ⊵ᵣ TB.functor.obj (b₁', b₂')) =
      (rightIso m n (b₁ ⊗ b₁') (b₂ ⊗ b₂')).hom ≫
        ((functor.obj m).obj n ⊴ᵣ δ TB.functor (b₁, b₂) (b₁', b₂')) ≫
          (αᵣ ((functor.obj m).obj n) (TB.functor.obj (b₁, b₂)) (TB.functor.obj (b₁', b₂'))).hom
  rightIso_unitality (m : M.carrier) (n : N.carrier) :
    (rightIso m n (𝟙_ B₁.carrier) (𝟙_ B₂.carrier)).hom ≫
        ((functor.obj m).obj n ⊴ᵣ η TB.functor) ≫ (ρᵣ ((functor.obj m).obj n)).hom =
      (functor.map (ρᵣ m).hom).app (n ⊙ᵣ 𝟙_ B₂.carrier) ≫ (functor.obj m).map (ρᵣ n).hom
  middle (a₁ : A₁.carrier) (a₂ : A₂.carrier) (m : M.carrier) (n : N.carrier)
      (b₁ : B₁.carrier) (b₂ : B₂.carrier) :
    (functor.map (TensorCat.BimoduleCategory.middleAssocIso a₁ m b₁).hom).app
          ((a₂ ⊙ₗ n) ⊙ᵣ b₂) ≫
        (functor.obj (a₁ ⊙ₗ m ⊙ᵣ b₁)).map
            (TensorCat.BimoduleCategory.middleAssocIso a₂ n b₂).hom ≫
          (leftIso a₁ a₂ (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).hom ≫
            (TA.functor.obj (a₁, a₂) ⊴ₗ (rightIso m n b₁ b₂).hom) =
      (rightIso (a₁ ⊙ₗ m) (a₂ ⊙ₗ n) b₁ b₂).hom ≫
        ((leftIso a₁ a₂ m n).hom ⊵ᵣ TB.functor.obj (b₁, b₂)) ≫
          (TensorCat.BimoduleCategory.middleAssocIso (TA.functor.obj (a₁, a₂))
            ((functor.obj m).obj n) (TB.functor.obj (b₁, b₂))).hom

namespace BimodCatB

variable {M M' : BimodCatB A₁ B₁} {N N' : BimodCatB A₂ B₂} {TA : TensCat.Product A₁ A₂ A}
  {TB : TensCat.Product B₁ B₂ B} {P P' : BimodCatB A B}

/-- The type of the families of isomorphisms `H (m ⊠ n) ≅ F m ⊠ G n`, one for each object
`m` of `M` and each object `n` of `N`, that compare the bimodule functor `H : P ⟶ P'` at the
objects `m ⊠ n` with the bimodule functors `F : M ⟶ M'` and `G : N ⟶ N'`, where `E` presents
`P` as the product of `M` and `N` and `E'` presents `P'` as the product of `M'` and `N'`. -/
abbrev ProductComparison (E : ExternalProduct M N TA TB P)
    (E' : ExternalProduct M' N' TA TB P') (F : M ⟶ M') (G : N ⟶ N') (H : P ⟶ P') :
    Type (u + 1) :=
  ∀ (m : M.carrier) (n : N.carrier),
    H.toBimoduleFunctor.toFunctor.obj ((E.functor.obj m).obj n) ≅
      (E'.functor.obj (F.toBimoduleFunctor.toFunctor.obj m)).obj
        (G.toBimoduleFunctor.toFunctor.obj n)

/-- The isomorphisms `e m n : H (m ⊠ n) ≅ F m ⊠ G n` present the bimodule functor
`H : P ⟶ P'` as a Deligne–Kelly product of the bimodule functors `F : M ⟶ M'` and
`G : N ⟶ N'`, where `E` presents `P` as the product of `M` and `N` and `E'` presents `P'`
as the product of `M'` and `N'`, over the same presentations `TA` and `TB` of the acting
tensor categories:
* `e` is natural in `m` and `n`;
* `e` takes the lineator of `H` for the left action of `a₁ ⊠ a₂` to the lineators of `F`
  for `a₁` and of `G` for `a₂`, through the isomorphisms
  `(a₁ ⊙ₗ m) ⊠ (a₂ ⊙ₗ n) ≅ (a₁ ⊠ a₂) ⊙ₗ (m ⊠ n)` of `E` and `E'`;
* `e` takes the lineator of `H` for the right action of `b₁ ⊠ b₂` to the lineators of `F`
  for `b₁` and of `G` for `b₂`, through the isomorphisms
  `(m ⊙ᵣ b₁) ⊠ (n ⊙ᵣ b₂) ≅ (m ⊠ n) ⊙ᵣ (b₁ ⊠ b₂)` of `E` and `E'`.

This is the monoidal product of 2-morphisms of the Morita theory of tensor categories,
together with the isomorphisms that exhibit it.

Convention: the source takes the product of functors from `Pr`, where the universal property of Definition 2.8 gives it up to isomorphism only; here a product is a functor with the isomorphisms to `F m ⊠ G n` at the objects `m ⊠ n` that exhibit it, compatible with the lineators.

See more: brochier-jordan-snyder-dualizability p.44
See more: brochier-jordan-snyder-dualizability p.22 -/
def IsProductVia (E : ExternalProduct M N TA TB P) (E' : ExternalProduct M' N' TA TB P')
    (F : M ⟶ M') (G : N ⟶ N') (H : P ⟶ P')
    (e : ProductComparison E E' F G H) : Prop :=
  (∀ {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n'),
      H.toBimoduleFunctor.toFunctor.map ((E.functor.map f).app n ≫ (E.functor.obj m').map g) ≫
          (e m' n').hom =
        (e m n).hom ≫
          (E'.functor.map (F.toBimoduleFunctor.toFunctor.map f)).app
              (G.toBimoduleFunctor.toFunctor.obj n) ≫
            (E'.functor.obj (F.toBimoduleFunctor.toFunctor.obj m')).map
              (G.toBimoduleFunctor.toFunctor.map g)) ∧
    (∀ (a₁ : A₁.carrier) (a₂ : A₂.carrier) (m : M.carrier) (n : N.carrier),
      H.toBimoduleFunctor.toFunctor.map (E.leftIso a₁ a₂ m n).hom ≫
          δₗ H.toBimoduleFunctor.toFunctor (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n) ≫
            (TA.functor.obj (a₁, a₂) ⊴ₗ (e m n).hom) =
        (e (a₁ ⊙ₗ m) (a₂ ⊙ₗ n)).hom ≫
          (E'.functor.map (δₗ F.toBimoduleFunctor.toFunctor a₁ m)).app
              (G.toBimoduleFunctor.toFunctor.obj (a₂ ⊙ₗ n)) ≫
            (E'.functor.obj (a₁ ⊙ₗ F.toBimoduleFunctor.toFunctor.obj m)).map
                (δₗ G.toBimoduleFunctor.toFunctor a₂ n) ≫
              (E'.leftIso a₁ a₂ (F.toBimoduleFunctor.toFunctor.obj m)
                (G.toBimoduleFunctor.toFunctor.obj n)).hom) ∧
    ∀ (m : M.carrier) (n : N.carrier) (b₁ : B₁.carrier) (b₂ : B₂.carrier),
      H.toBimoduleFunctor.toFunctor.map (E.rightIso m n b₁ b₂).hom ≫
          δᵣ H.toBimoduleFunctor.toFunctor ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂)) ≫
            ((e m n).hom ⊵ᵣ TB.functor.obj (b₁, b₂)) =
        (e (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).hom ≫
          (E'.functor.map (δᵣ F.toBimoduleFunctor.toFunctor m b₁)).app
              (G.toBimoduleFunctor.toFunctor.obj (n ⊙ᵣ b₂)) ≫
            (E'.functor.obj (F.toBimoduleFunctor.toFunctor.obj m ⊙ᵣ b₁)).map
                (δᵣ G.toBimoduleFunctor.toFunctor n b₂) ≫
              (E'.rightIso (F.toBimoduleFunctor.toFunctor.obj m)
                (G.toBimoduleFunctor.toFunctor.obj n) b₁ b₂).hom

/-- The bimodule functor `H : P ⟶ P'` is a Deligne–Kelly product of the bimodule functors
`F : M ⟶ M'` and `G : N ⟶ N'`, with respect to presentations `E` of `P` as the product of
`M` and `N` and `E'` of `P'` as the product of `M'` and `N'`: some isomorphisms
`H (m ⊠ n) ≅ F m ⊠ G n`, natural in `m` and `n` and compatible with the lineators of the
three functors, present it as such. This is the monoidal product of 2-morphisms of the
Morita theory of tensor categories.

See more: brochier-jordan-snyder-dualizability p.44
See more: brochier-jordan-snyder-dualizability p.22 -/
def IsProductFunctor (E : ExternalProduct M N TA TB P) (E' : ExternalProduct M' N' TA TB P')
    (F : M ⟶ M') (G : N ⟶ N') (H : P ⟶ P') : Prop :=
  ∃ e : ProductComparison E E' F G H, IsProductVia E E' F G H e

/-- The bimodule transformation `γ : H ⟶ H'` is the Deligne–Kelly product of the bimodule
transformations `α : F ⟶ F'` and `β : G ⟶ G'`, through isomorphisms `e` that present `H` as
a product of `F` and `G` and isomorphisms `e'` that present `H'` as a product of `F'` and
`G'`: they carry the component of `γ` at `m ⊠ n` to the morphism
`α m ⊠ β n : F m ⊠ G n ⟶ F' m ⊠ G' n`. Given such `e` and `e'`, there is exactly one such
`γ`. This is the monoidal product of 3-morphisms of the Morita theory of tensor categories.

See more: brochier-jordan-snyder-dualizability p.44
See more: brochier-jordan-snyder-dualizability p.22 -/
def IsProductTransformation (E : ExternalProduct M N TA TB P)
    (E' : ExternalProduct M' N' TA TB P') {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : P ⟶ P'}
    (e : ProductComparison E E' F G H) (e' : ProductComparison E E' F' G' H')
    (α : F ⟶ F') (β : G ⟶ G') (γ : H ⟶ H') : Prop :=
  IsProductVia E E' F G H e ∧ IsProductVia E E' F' G' H' e' ∧
    ∀ (m : M.carrier) (n : N.carrier),
      γ.1.app ((E.functor.obj m).obj n) ≫ (e' m n).hom =
        (e m n).hom ≫
          (E'.functor.map (α.1.app m)).app (G.toBimoduleFunctor.toFunctor.obj n) ≫
            (E'.functor.obj (F'.toBimoduleFunctor.toFunctor.obj m)).map (β.1.app n)

end BimodCatB

end PrTensor

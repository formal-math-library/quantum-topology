/-
Composition of finite bimodule categories: composition of 1-morphisms, and horizontal
composition of 2-morphisms, in the 3-category of finite tensor categories.
-/
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.RelativeDeligne
import Canon.TensorCat.TC.Bicategory

/-!
# Composites of finite bimodule categories

In the 3-category of finite tensor categories a 1-morphism from `A` to `B` is a finite
`A`–`B`-bimodule category, and 1-morphisms are composed by the relative Deligne tensor
product. No construction of that product is chosen here: composites are presented by their
universal property, and the horizontal composite of two 2-morphisms is described by a
relation between presentations of composites.

* `TensorCat.FinBimodCat.Composite M N P`: a presentation of `P` as the composite of `M`
  and `N`, the relative Deligne tensor product of `M` and `N` over the middle category.
* `TensorCat.FinBimodCat.Composite.IsInduced c c' F G H`: the bimodule functor `H`
  corresponds to the bimodule functors `F` and `G` on the relative Deligne tensor products,
  with respect to presentations `c` and `c'` of its source and target as composites;
  `TensorCat.FinBimodCat.Composite.IsInducedIso c c' F G H e` says that given isomorphisms
  `e` exhibit it as such.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]

namespace FinBimodCat

/-- A presentation of the finite bimodule category `P`, from `A` to `C`, as the relative
Deligne tensor product bimodule of the finite bimodule categories `M`, from `A` to `B`, and
`N`, from `B` to `C`, which is their composite as 1-morphisms of the 3-category of finite
tensor categories: a `B`-balanced functor `M × N → P` that exhibits `P` as the relative
Deligne tensor product of `M` and `N` over `B` and commutes with the outer actions, through
lineators `(a ⊙ₗ m) ⊠ n ≅ a ⊙ₗ (m ⊠ n)` and `m ⊠ (n ⊙ᵣ c) ≅ (m ⊠ n) ⊙ᵣ c`. The lineators are
given as linear structures, in the sense of Mathlib, on the functors `- ⊠ n` and `m ⊠ -`.

See more: dsps-dualizable-tensor-categories p.16
See more: dsps-dualizable-tensor-categories p.42
Convention: the source composes bimodule categories by this product and leaves the bimodule structure of the composite unstated; it is the induced one, stated here by asking that the universal functor commute with the outer actions through lineators compatible with each other and with the balancing. -/
structure Composite {A B C : FinTensorCat.{w, v, u} k} (M : FinBimodCat k A B)
    (N : FinBimodCat k B C) (P : FinBimodCat k A C) where
  /-- The balanced functor `(m, n) ↦ m ⊠ n`. -/
  functor : BalancedFunctor k B.carrier M.carrier N.carrier P.carrier
  /-- The balanced functor is universal. -/
  isRelativeDeligneProduct : IsRelativeDeligneProduct k functor
  /-- For every `n` the functor `m ↦ m ⊠ n` commutes with the left actions of `A`. -/
  leftLinear : ∀ n : N.carrier, Functor.LeftLinear (functor.functor.flip.obj n) A.carrier
  /-- For every `m` the functor `n ↦ m ⊠ n` commutes with the right actions of `C`. -/
  rightLinear : ∀ m : M.carrier, Functor.RightLinear (functor.functor.obj m) C.carrier
  /-- The two families of linear structures are compatible with each other and with the
  balancing. -/
  isBimoduleBalanced : functor.IsBimoduleBalanced A.carrier C.carrier

/-- In a composite, for every `n` the functor `m ↦ m ⊠ n` commutes with the left actions of
`A`. -/
instance Composite.instLeftLinear {A B C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
    {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P) (n : N.carrier) :
    Functor.LeftLinear (c.functor.functor.flip.obj n) A.carrier :=
  c.leftLinear n

/-- In a composite, for every `m` the functor `n ↦ m ⊠ n` commutes with the right actions of
`C`. -/
instance Composite.instRightLinear {A B C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
    {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P) (m : M.carrier) :
    Functor.RightLinear (c.functor.functor.obj m) C.carrier :=
  c.rightLinear m

section Induced

variable {A B C : FinTensorCat.{w, v, u} k} {M M' : FinBimodCat k A B}
  {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}

/-- The isomorphisms `e m n : H (m ⊠ n) ≅ F m ⊠ G n` exhibit the bimodule functor
`H : P → P'` as induced by the bimodule functors `F : M → M'` and `G : N → N'`, where `c`
presents `P` as the composite of `M` and `N` and `c'` presents `P'` as the composite of `M'`
and `N'`:
* `e` is natural in `m` and `n`;
* `e` takes the balancing of `c` to that of `c'`: moving `β` across inside `c` and then
  pulling it out of `G` is the same as pulling it out of `F` and then moving it across
  inside `c'`;
* `e` takes the left lineators of `c` and `H` to those of `F` and `c'`;
* `e` takes the right lineators of `c` and `H` to those of `G` and `c'`.

All lineators are Mathlib's `δₗ` and `δᵣ`; those of a composite are the lineators of its
universal functor in one variable. -/
def Composite.IsInducedIso (c : Composite M N P) (c' : Composite M' N' P') (F : M ⟶ M')
    (G : N ⟶ N') (H : P ⟶ P')
    (e : ∀ (m : M.carrier) (n : N.carrier),
      H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)) : Prop :=
  (∀ {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n'),
    H.toFunctor.map ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g) ≫
        (e m' n').hom =
      (e m n).hom ≫ (c'.functor.functor.map (F.toFunctor.map f)).app (G.toFunctor.obj n) ≫
        (c'.functor.functor.obj (F.toFunctor.obj m')).map (G.toFunctor.map g)) ∧
  (∀ (m : M.carrier) (β : B.carrier) (n : N.carrier),
    H.toFunctor.map (c.functor.balancing m β n).hom ≫ (e m (β ⊙ₗ n)).hom ≫
        (c'.functor.functor.obj (F.toFunctor.obj m)).map (δₗ G.toFunctor β n) =
      (e (m ⊙ᵣ β) n).hom ≫
        (c'.functor.functor.map (δᵣ F.toFunctor m β)).app (G.toFunctor.obj n) ≫
          (c'.functor.balancing (F.toFunctor.obj m) β (G.toFunctor.obj n)).hom) ∧
  (∀ (a : A.carrier) (m : M.carrier) (n : N.carrier),
    H.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) ≫
        δₗ H.toFunctor a ((c.functor.functor.obj m).obj n) ≫ (a ⊴ₗ (e m n).hom) =
      (e (a ⊙ₗ m) n).hom ≫
        (c'.functor.functor.map (δₗ F.toFunctor a m)).app (G.toFunctor.obj n) ≫
          δₗ (c'.functor.functor.flip.obj (G.toFunctor.obj n)) a (F.toFunctor.obj m)) ∧
  ∀ (m : M.carrier) (n : N.carrier) (γ : C.carrier),
    H.toFunctor.map (δᵣ (c.functor.functor.obj m) n γ) ≫
        δᵣ H.toFunctor ((c.functor.functor.obj m).obj n) γ ≫ ((e m n).hom ⊵ᵣ γ) =
      (e m (n ⊙ᵣ γ)).hom ≫
        (c'.functor.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor n γ) ≫
          δᵣ (c'.functor.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) γ

/-- The bimodule functor `H : P → P'` corresponds to the bimodule functors `F : M → M'` and
`G : N → N'`, where `c` presents `P` as the composite of `M` and `N` and `c'` presents `P'`
as the composite of `M'` and `N'`: there are isomorphisms `H (m ⊠ n) ≅ F m ⊠ G n`, natural
in `m` and `n`, that take the balancing and the lineators of `c` to those of `c'`
(`Composite.IsInducedIso`). This is the functoriality of the relative Deligne tensor
product in its two factors, stated as a relation between `F`, `G` and `H`, and it is the
composition of 2-morphisms along an object in the 3-category of finite tensor categories.

See more: dsps-dualizable-tensor-categories p.42
See more: dsps-dualizable-tensor-categories p.41
Convention: the source takes the corresponding functor of a pair of module functors from the universal property; between composites of bimodule categories it is a bimodule functor, so the isomorphisms are asked to respect the lineators of the outer actions as well as the balancing. -/
def Composite.IsInduced (c : Composite M N P) (c' : Composite M' N' P') (F : M ⟶ M')
    (G : N ⟶ N') (H : P ⟶ P') : Prop :=
  ∃ e : ∀ (m : M.carrier) (n : N.carrier),
      H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n),
    c.IsInducedIso c' F G H e

end Induced

end FinBimodCat

end TensorCat

/-
Horizontal composition of centered bimodule categories: the relative Deligne–Kelly product
over the middle braided tensor category, as a relation.
-/
import Canon.PrTensor.Centered

/-!
# Horizontal composition of centered bimodules

In the Morita theory of braided tensor categories of Brochier, Jordan and Snyder the
2-morphisms, centered bimodule categories, are composed in two ways: along a 1-morphism
(`PrTensor.CenteredBimod.Composite`) and along an object. For braided tensor categories
`A₁`, `A₂`, `A₃`, a centered bimodule category `M` between `A₁`–`A₂`-central algebras and a
centered bimodule category `N` between `A₂`–`A₃`-central algebras, the composite along `A₂`
is the relative Deligne–Kelly tensor product of `M` and `N` over `A₂`, a centered bimodule
category between the composites of the central algebras.

* `PrTensor.CenteredBimod.rightAction M`, `PrTensor.CenteredBimod.leftAction N`: the actions
  of the target and of the source braided tensor category on a centered bimodule category,
  through the central functors.
* `PrTensor.CenteredBimod.HComposite M N cC cD Q`: a presentation of `Q` as the composite of
  `M` and `N` along the middle braided tensor category.
* `PrTensor.CenteredBimod.IsHInducedFunctor c c' F G H`: the centered bimodule functor `H`
  is induced on such composites by the centered bimodule functors `F` and `G`.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

namespace CenteredBimod

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal

/-- The right action of the braided tensor category `B` on a centered bimodule category `M`
between `A`–`B`-central algebras `C` and `D`, through the central functor of `D`:
`m ⊙ᵣ b = m ⊙ᵣ F_D (𝟙 ⊠ b)`. -/
@[instance_reducible]
noncomputable def rightAction {A B : BrTensCat k} {C D : CentralAlg A B}
    (M : CenteredBimod C D) : MonoidalRightAction B.carrier M.carrier :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    ((D.right ⋙ Center.forget D.carrier) ⋙
      MonoidalRightAction.curriedAction D.carrier M.carrier)

/-- The left action of the braided tensor category `A` on a centered bimodule category `N`
between `A`–`B`-central algebras `C` and `D`, through the central functor of `C`:
`a ⊙ₗ n = F_C (a ⊠ 𝟙) ⊙ₗ n`. -/
@[instance_reducible]
noncomputable def leftAction {A B : BrTensCat k} {C D : CentralAlg A B}
    (N : CenteredBimod C D) : MonoidalLeftAction A.carrier N.carrier :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    ((C.left ⋙ Center.forget C.carrier) ⋙
      MonoidalLeftAction.curriedActionMop C.carrier N.carrier)

section HComposite

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {A₁ A₂ A₃ : BrTensCat k} {C₁ D₁ : CentralAlg A₁ A₂} {C₂ D₂ : CentralAlg A₂ A₃}
  {CC DD : CentralAlg A₁ A₃}

/-- A presentation of `Q`, between `CC` and `DD`, as the horizontal composite along `A₂` of
centered bimodule categories `M`, between `A₁`–`A₂`-central algebras `C₁` and `D₁`, and
`N`, between `A₂`–`A₃`-central algebras `C₂` and `D₂`; `cC`, `cD` present `CC`, `DD` as the
composites of `C₁`, `C₂` and of `D₁`, `D₂`. Every `M` and `N` have a composite: their relative
Deligne–Kelly product with the induced actions and centered structure is one, and every other is
equivalent to it (`Checks.HorizontalComposite.exists_hcomposite_equivalence_relativeProduct`).
The presentation consists of
* a relative Deligne–Kelly product `(m, n) ↦ m ⊠ n` to `Q`, where `A₂` acts on `M` by
  `m ⊙ᵣ F_D₁ (𝟙 ⊠ a)` and on `N` by `F_C₂ (a ⊠ 𝟙) ⊙ₗ n`;
* isomorphisms `(c₁ ⊙ₗ m) ⊠ (c₂ ⊙ₗ n) ≅ (c₁ ⊠ c₂) ⊙ₗ (m ⊠ n)` and
  `(m ⊙ᵣ d₁) ⊠ (n ⊙ᵣ d₂) ≅ (m ⊠ n) ⊙ᵣ (d₁ ⊠ d₂)`, natural and compatible with the actions and
  the balancings;
* the centered structure of `Q` at `m ⊠ n` is the pair of those of `M` and `N`.

Convention: the composite `M ⊠_{A₂} N` is taken through a presentation: a centered bimodule `Q` that is a relative Deligne–Kelly product of `M` and `N` over `A₂` with the induced actions and centered structure, the latter determined by its values on the objects `m ⊠ n`.

See more: brochier-jordan-snyder-dualizability p.42 -/
structure HComposite (M : CenteredBimod C₁ D₁) (N : CenteredBimod C₂ D₂)
    (cC : CentralAlg.Composite C₁ C₂ CC) (cD : CentralAlg.Composite D₁ D₂ DD)
    (Q : CenteredBimod CC DD) where
  /-- The balanced functor `(m, n) ↦ m ⊠ n`. -/
  functor : TensorCat.BalancedFunctor k A₂.carrier M.carrier N.carrier Q.carrier
  /-- The balanced functor is universal. -/
  isRelativeDeligneKellyProduct : IsRelativeDeligneKellyProduct k functor
  /-- The isomorphism `(c₁ ⊙ₗ m) ⊠ (c₂ ⊙ₗ n) ≅ (c₁ ⊠ c₂) ⊙ₗ (m ⊠ n)`. -/
  leftIso (c₁ : C₁.carrier) (c₂ : C₂.carrier) (m : M.carrier) (n : N.carrier) :
    (functor.functor.obj (c₁ ⊙ₗ m)).obj (c₂ ⊙ₗ n) ≅
      (cC.balanced.functor.obj c₁).obj c₂ ⊙ₗ (functor.functor.obj m).obj n
  /-- The isomorphism `(m ⊙ᵣ d₁) ⊠ (n ⊙ᵣ d₂) ≅ (m ⊠ n) ⊙ᵣ (d₁ ⊠ d₂)`. -/
  rightIso (m : M.carrier) (n : N.carrier) (d₁ : D₁.carrier) (d₂ : D₂.carrier) :
    (functor.functor.obj (m ⊙ᵣ d₁)).obj (n ⊙ᵣ d₂) ≅
      (functor.functor.obj m).obj n ⊙ᵣ (cD.balanced.functor.obj d₁).obj d₂
  leftIso_naturality {c₁ c₁' : C₁.carrier} {c₂ c₂' : C₂.carrier} {m m' : M.carrier}
      {n n' : N.carrier} (f₁ : c₁ ⟶ c₁') (f₂ : c₂ ⟶ c₂') (g : m ⟶ m') (h : n ⟶ n') :
    (functor.functor.map (f₁ ⊙ₗₘ g)).app (c₂ ⊙ₗ n) ≫
        (functor.functor.obj (c₁' ⊙ₗ m')).map (f₂ ⊙ₗₘ h) ≫ (leftIso c₁' c₂' m' n').hom =
      (leftIso c₁ c₂ m n).hom ≫
        (((cC.balanced.functor.map f₁).app c₂ ≫ (cC.balanced.functor.obj c₁').map f₂) ⊙ₗₘ
          ((functor.functor.map g).app n ≫ (functor.functor.obj m').map h))
  rightIso_naturality {m m' : M.carrier} {n n' : N.carrier} {d₁ d₁' : D₁.carrier}
      {d₂ d₂' : D₂.carrier} (g : m ⟶ m') (h : n ⟶ n') (f₁ : d₁ ⟶ d₁') (f₂ : d₂ ⟶ d₂') :
    (functor.functor.map (g ⊙ᵣₘ f₁)).app (n ⊙ᵣ d₂) ≫
        (functor.functor.obj (m' ⊙ᵣ d₁')).map (h ⊙ᵣₘ f₂) ≫ (rightIso m' n' d₁' d₂').hom =
      (rightIso m n d₁ d₂).hom ≫
        (((functor.functor.map g).app n ≫ (functor.functor.obj m').map h) ⊙ᵣₘ
          ((cD.balanced.functor.map f₁).app d₂ ≫ (cD.balanced.functor.obj d₁').map f₂))
  leftIso_associativity (c₁ c₁' : C₁.carrier) (c₂ c₂' : C₂.carrier) (m : M.carrier)
      (n : N.carrier) :
    (functor.functor.map (αₗ c₁ c₁' m).hom).app ((c₂ ⊗ c₂') ⊙ₗ n) ≫
        (functor.functor.obj (c₁ ⊙ₗ c₁' ⊙ₗ m)).map (αₗ c₂ c₂' n).hom ≫
          (leftIso c₁ c₂ (c₁' ⊙ₗ m) (c₂' ⊙ₗ n)).hom ≫
            ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ (leftIso c₁' c₂' m n).hom) =
      (leftIso (c₁ ⊗ c₁') (c₂ ⊗ c₂') m n).hom ≫
        (δ (Functor.uncurry.obj cC.balanced.functor) (c₁, c₂) (c₁', c₂') ⊵ₗ
          (functor.functor.obj m).obj n) ≫
          (αₗ ((cC.balanced.functor.obj c₁).obj c₂) ((cC.balanced.functor.obj c₁').obj c₂')
            ((functor.functor.obj m).obj n)).hom
  leftIso_unitality (m : M.carrier) (n : N.carrier) :
    (leftIso (𝟙_ C₁.carrier) (𝟙_ C₂.carrier) m n).hom ≫
        (η (Functor.uncurry.obj cC.balanced.functor) ⊵ₗ (functor.functor.obj m).obj n) ≫
          (λₗ ((functor.functor.obj m).obj n)).hom =
      (functor.functor.map (λₗ m).hom).app (𝟙_ C₂.carrier ⊙ₗ n) ≫
        (functor.functor.obj m).map (λₗ n).hom
  rightIso_associativity (m : M.carrier) (n : N.carrier) (d₁ d₁' : D₁.carrier)
      (d₂ d₂' : D₂.carrier) :
    (functor.functor.map (αᵣ m d₁ d₁').hom).app (n ⊙ᵣ (d₂ ⊗ d₂')) ≫
        (functor.functor.obj ((m ⊙ᵣ d₁) ⊙ᵣ d₁')).map (αᵣ n d₂ d₂').hom ≫
          (rightIso (m ⊙ᵣ d₁) (n ⊙ᵣ d₂) d₁' d₂').hom ≫
            ((rightIso m n d₁ d₂).hom ⊵ᵣ (cD.balanced.functor.obj d₁').obj d₂') =
      (rightIso m n (d₁ ⊗ d₁') (d₂ ⊗ d₂')).hom ≫
        ((functor.functor.obj m).obj n ⊴ᵣ
          δ (Functor.uncurry.obj cD.balanced.functor) (d₁, d₂) (d₁', d₂')) ≫
          (αᵣ ((functor.functor.obj m).obj n) ((cD.balanced.functor.obj d₁).obj d₂)
            ((cD.balanced.functor.obj d₁').obj d₂')).hom
  rightIso_unitality (m : M.carrier) (n : N.carrier) :
    (rightIso m n (𝟙_ D₁.carrier) (𝟙_ D₂.carrier)).hom ≫
        ((functor.functor.obj m).obj n ⊴ᵣ η (Functor.uncurry.obj cD.balanced.functor)) ≫
          (ρᵣ ((functor.functor.obj m).obj n)).hom =
      (functor.functor.map (ρᵣ m).hom).app (n ⊙ᵣ 𝟙_ D₂.carrier) ≫
        (functor.functor.obj m).map (ρᵣ n).hom
  middle (c₁ : C₁.carrier) (c₂ : C₂.carrier) (m : M.carrier) (n : N.carrier)
      (d₁ : D₁.carrier) (d₂ : D₂.carrier) :
    (functor.functor.map (TensorCat.BimoduleCategory.middleAssocIso c₁ m d₁).hom).app
          ((c₂ ⊙ₗ n) ⊙ᵣ d₂) ≫
        (functor.functor.obj (c₁ ⊙ₗ m ⊙ᵣ d₁)).map
            (TensorCat.BimoduleCategory.middleAssocIso c₂ n d₂).hom ≫
          (leftIso c₁ c₂ (m ⊙ᵣ d₁) (n ⊙ᵣ d₂)).hom ≫
            ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ (rightIso m n d₁ d₂).hom) =
      (rightIso (c₁ ⊙ₗ m) (c₂ ⊙ₗ n) d₁ d₂).hom ≫
        ((leftIso c₁ c₂ m n).hom ⊵ᵣ (cD.balanced.functor.obj d₁).obj d₂) ≫
          (TensorCat.BimoduleCategory.middleAssocIso ((cC.balanced.functor.obj c₁).obj c₂)
            ((functor.functor.obj m).obj n) ((cD.balanced.functor.obj d₁).obj d₂)).hom
  /-- Moving `a` from `c₁` to `c₂` in the acting object is moving it from `m` to `n`, after
  passing it across `m` by the centered structure of `M`. -/
  leftIso_balancing (c₁ : C₁.carrier) (a : A₂.carrier) (c₂ : C₂.carrier) (m : M.carrier)
      (n : N.carrier) :
    (leftIso (c₁ ⊙ᵣ a) c₂ m n).hom ≫
        ((cC.balanced.balancing c₁ a c₂).hom ⊵ₗ (functor.functor.obj m).obj n) =
      (functor.functor.map ((αₗ c₁ (C₁.right.obj a).1 m).hom ≫
            (c₁ ⊴ₗ (M.centering (𝟙_ A₁.carrier, a) m).hom) ≫
              (TensorCat.BimoduleCategory.middleAssocIso c₁ m (D₁.right.obj a).1).inv)).app
          (c₂ ⊙ₗ n) ≫
        (functor.balancing (c₁ ⊙ₗ m) a (c₂ ⊙ₗ n)).hom ≫
          (functor.functor.obj (c₁ ⊙ₗ m)).map (αₗ (C₂.left.obj a).1 c₂ n).inv ≫
            (leftIso c₁ (a ⊙ₗ c₂) m n).hom
  /-- Moving `a` from `m` to `n` commutes with the left actions, up to the half-braiding of
  `C₂`. -/
  balancing_leftIso (c₁ : C₁.carrier) (c₂ : C₂.carrier) (m : M.carrier) (a : A₂.carrier)
      (n : N.carrier) :
    (leftIso c₁ c₂ (m ⊙ᵣ a) n).hom ≫
        ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ (functor.balancing m a n).hom) =
      (functor.functor.map
            (TensorCat.BimoduleCategory.middleAssocIso c₁ m (D₁.right.obj a).1).inv).app
          (c₂ ⊙ₗ n) ≫
        (functor.balancing (c₁ ⊙ₗ m) a (c₂ ⊙ₗ n)).hom ≫
          (functor.functor.obj (c₁ ⊙ₗ m)).map ((αₗ (C₂.left.obj a).1 c₂ n).inv ≫
            (((C₂.left.obj a).2.β c₂).hom ⊵ₗ n) ≫ (αₗ c₂ (C₂.left.obj a).1 n).hom) ≫
            (leftIso c₁ c₂ m (a ⊙ₗ n)).hom
  /-- Moving `a` from `d₁` to `d₂` in the acting object is moving it from `m` to `n`, after
  passing it across `n` by the centered structure of `N`. -/
  rightIso_balancing (m : M.carrier) (n : N.carrier) (d₁ : D₁.carrier) (a : A₂.carrier)
      (d₂ : D₂.carrier) :
    (rightIso m n (d₁ ⊙ᵣ a) d₂).hom ≫
        ((functor.functor.obj m).obj n ⊴ᵣ (cD.balanced.balancing d₁ a d₂).hom) =
      (functor.functor.map (αᵣ m d₁ (D₁.right.obj a).1).hom).app (n ⊙ᵣ d₂) ≫
        (functor.balancing (m ⊙ᵣ d₁) a (n ⊙ᵣ d₂)).hom ≫
          (functor.functor.obj (m ⊙ᵣ d₁)).map
              ((TensorCat.BimoduleCategory.middleAssocIso (C₂.left.obj a).1 n d₂).inv ≫
                ((N.centering (a, 𝟙_ A₃.bop.carrier) n).hom ⊵ᵣ d₂) ≫
                  (αᵣ n (D₂.left.obj a).1 d₂).inv) ≫
            (rightIso m n d₁ (a ⊙ₗ d₂)).hom
  /-- Moving `a` from `m` to `n` commutes with the right actions, up to the half-braiding of
  `D₁`. -/
  balancing_rightIso (m : M.carrier) (a : A₂.carrier) (n : N.carrier) (d₁ : D₁.carrier)
      (d₂ : D₂.carrier) :
    (rightIso (m ⊙ᵣ a) n d₁ d₂).hom ≫
        ((functor.balancing m a n).hom ⊵ᵣ (cD.balanced.functor.obj d₁).obj d₂) =
      (functor.functor.map ((αᵣ m (D₁.right.obj a).1 d₁).inv ≫
            (m ⊴ᵣ ((D₁.right.obj a).2.β d₁).hom) ≫ (αᵣ m d₁ (D₁.right.obj a).1).hom)).app
          (n ⊙ᵣ d₂) ≫
        (functor.balancing (m ⊙ᵣ d₁) a (n ⊙ᵣ d₂)).hom ≫
          (functor.functor.obj (m ⊙ᵣ d₁)).map
              (TensorCat.BimoduleCategory.middleAssocIso (C₂.left.obj a).1 n d₂).inv ≫
            (rightIso m (a ⊙ₗ n) d₁ d₂).hom
  /-- The centered structure of `Q` on `m ⊠ n` is the pair of those of `M` and `N`. -/
  centering_eq (p : A₁.carrier × A₃.bop.carrier) (m : M.carrier) (n : N.carrier) :
    (Q.centering p ((functor.functor.obj m).obj n)).hom =
      (cC.centralIso.inv.app p ⊵ₗ (functor.functor.obj m).obj n) ≫
        (leftIso (C₁.left.obj p.1).1 (C₂.right.obj p.2).1 m n).inv ≫
          (functor.functor.map (M.centering (p.1, 𝟙_ A₂.bop.carrier) m).hom).app
              ((C₂.right.obj p.2).1 ⊙ₗ n) ≫
            (functor.functor.obj (m ⊙ᵣ (D₁.left.obj p.1).1)).map
                (N.centering (𝟙_ A₂.carrier, p.2) n).hom ≫
              (rightIso m n (D₁.left.obj p.1).1 (D₂.right.obj p.2).1).hom ≫
                ((functor.functor.obj m).obj n ⊴ᵣ cD.centralIso.hom.app p)

variable {M M' : CenteredBimod C₁ D₁} {N N' : CenteredBimod C₂ D₂}
  {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
  {Q Q' : CenteredBimod CC DD}

/-- The centered bimodule functor `H : Q ⟶ Q'` is induced by the centered bimodule functors
`F : M ⟶ M'` and `G : N ⟶ N'` between composites along the middle braided tensor category,
where `c` presents `Q` as the composite of `M` and `N` and `c'` presents `Q'` as the
composite of `M'` and `N'`: there are isomorphisms `e m n : H (m ⊠ n) ≅ F m ⊠ G n`, natural
in `m` and `n`, that
* take the balancing of `c` to that of `c'`, through the lineators of `F` and of `G` at the
  central objects `F_D₁ (𝟙 ⊠ a)` and `F_C₂ (a ⊠ 𝟙)`;
* take the lineator of `H` for the left action of `c₁ ⊠ c₂` to the lineators of `F` for
  `c₁` and of `G` for `c₂`, through the isomorphisms
  `(c₁ ⊙ₗ m) ⊠ (c₂ ⊙ₗ n) ≅ (c₁ ⊠ c₂) ⊙ₗ (m ⊠ n)` of `c` and `c'`;
* take the lineator of `H` for the right action of `d₁ ⊠ d₂` to the lineators of `F` for
  `d₁` and of `G` for `d₂`, through the isomorphisms
  `(m ⊙ᵣ d₁) ⊠ (n ⊙ᵣ d₂) ≅ (m ⊠ n) ⊙ᵣ (d₁ ⊠ d₂)` of `c` and `c'`.

This is the horizontal composition, along an object, of 3-morphisms of the Morita theory of
braided tensor categories.

See more: brochier-jordan-snyder-dualizability p.42
See more: brochier-jordan-snyder-dualizability p.43 -/
def IsHInducedFunctor (c : HComposite M N cC cD Q) (c' : HComposite M' N' cC cD Q')
    (F : M ⟶ M') (G : N ⟶ N') (H : Q ⟶ Q') : Prop :=
  ∃ e : ∀ (m : M.carrier) (n : N.carrier),
      H.toHom.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).obj
          (G.toHom.toBimoduleFunctor.toFunctor.obj n),
    (∀ {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n'),
      H.toHom.toBimoduleFunctor.toFunctor.map
            ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g) ≫
          (e m' n').hom =
        (e m n).hom ≫
          (c'.functor.functor.map (F.toHom.toBimoduleFunctor.toFunctor.map f)).app
              (G.toHom.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m')).map
              (G.toHom.toBimoduleFunctor.toFunctor.map g)) ∧
    (∀ (m : M.carrier) (a : A₂.carrier) (n : N.carrier),
      H.toHom.toBimoduleFunctor.toFunctor.map (c.functor.balancing m a n).hom ≫
          (e m (a ⊙ₗ n)).hom ≫
            (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).map
              (δₗ G.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 n) =
        (e (m ⊙ᵣ a) n).hom ≫
          (c'.functor.functor.map
              (δᵣ F.toHom.toBimoduleFunctor.toFunctor m (D₁.right.obj a).1)).app
              (G.toHom.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.balancing (F.toHom.toBimoduleFunctor.toFunctor.obj m) a
              (G.toHom.toBimoduleFunctor.toFunctor.obj n)).hom) ∧
    (∀ (c₁ : C₁.carrier) (c₂ : C₂.carrier) (m : M.carrier) (n : N.carrier),
      H.toHom.toBimoduleFunctor.toFunctor.map (c.leftIso c₁ c₂ m n).hom ≫
          δₗ H.toHom.toBimoduleFunctor.toFunctor ((cC.balanced.functor.obj c₁).obj c₂)
              ((c.functor.functor.obj m).obj n) ≫
            ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ (e m n).hom) =
        (e (c₁ ⊙ₗ m) (c₂ ⊙ₗ n)).hom ≫
          (c'.functor.functor.map (δₗ F.toHom.toBimoduleFunctor.toFunctor c₁ m)).app
              (G.toHom.toBimoduleFunctor.toFunctor.obj (c₂ ⊙ₗ n)) ≫
            (c'.functor.functor.obj (c₁ ⊙ₗ F.toHom.toBimoduleFunctor.toFunctor.obj m)).map
                (δₗ G.toHom.toBimoduleFunctor.toFunctor c₂ n) ≫
              (c'.leftIso c₁ c₂ (F.toHom.toBimoduleFunctor.toFunctor.obj m)
                (G.toHom.toBimoduleFunctor.toFunctor.obj n)).hom) ∧
    ∀ (m : M.carrier) (n : N.carrier) (d₁ : D₁.carrier) (d₂ : D₂.carrier),
      H.toHom.toBimoduleFunctor.toFunctor.map (c.rightIso m n d₁ d₂).hom ≫
          δᵣ H.toHom.toBimoduleFunctor.toFunctor ((c.functor.functor.obj m).obj n)
              ((cD.balanced.functor.obj d₁).obj d₂) ≫
            ((e m n).hom ⊵ᵣ (cD.balanced.functor.obj d₁).obj d₂) =
        (e (m ⊙ᵣ d₁) (n ⊙ᵣ d₂)).hom ≫
          (c'.functor.functor.map (δᵣ F.toHom.toBimoduleFunctor.toFunctor m d₁)).app
              (G.toHom.toBimoduleFunctor.toFunctor.obj (n ⊙ᵣ d₂)) ≫
            (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m ⊙ᵣ d₁)).map
                (δᵣ G.toHom.toBimoduleFunctor.toFunctor n d₂) ≫
              (c'.rightIso (F.toHom.toBimoduleFunctor.toFunctor.obj m)
                (G.toHom.toBimoduleFunctor.toFunctor.obj n) d₁ d₂).hom

end HComposite

end CenteredBimod

end PrTensor

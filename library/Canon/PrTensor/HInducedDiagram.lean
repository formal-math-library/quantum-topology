/-
Diagrams of centered bimodule functors and bimodule transformations induced on composites of
centered bimodule categories along an object.
-/
import Canon.PrTensor.HComposite

/-!
# Diagrams induced on horizontal composites of centered bimodules

In the Morita theory of braided tensor categories of Brochier, Jordan and Snyder the
2-morphisms, centered bimodule categories, are composed along an object by the relative
Deligne–Kelly tensor product over the middle braided tensor category
(`PrTensor.CenteredBimod.HComposite`). This product is functorial in its two factors: two
centered bimodule functors `F : M ⟶ M'` and `G : N ⟶ N'` induce a centered bimodule functor
`F ⊠ G : M ⊠ N ⟶ M' ⊠ N'` (`PrTensor.CenteredBimod.IsHInducedFunctor`), and two bimodule
transformations `α : F ⟶ F'` and `β : G ⟶ G'` induce a bimodule transformation
`α ⊠ β : F ⊠ G ⟶ F' ⊠ G'`. These are the composites along an object of the 3-morphisms and
of the 4-morphisms of the Morita theory.

* `PrTensor.CenteredBimod.IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃`: the diagram `Φ₃` of centered
  bimodule functors between two composites, and of bimodule transformations between them,
  is induced by the diagrams `Φ₁` and `Φ₂` of centered bimodule functors between the
  factors.

As for composites of bimodule categories (`PrTensor.BimodCatB.IsInducedDiagram`), the
relation is stated for diagrams, functors from a category `J`, because induced functors are
determined up to isomorphism only: one family of comparison isomorphisms serves all the
transformations of a diagram, so that induced transformations compose.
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
  CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {A₁ A₂ A₃ : BrTensCat k} {C₁ D₁ : CentralAlg A₁ A₂} {C₂ D₂ : CentralAlg A₂ A₃}
  {CC DD : CentralAlg A₁ A₃} {M M' : CenteredBimod C₁ D₁} {N N' : CenteredBimod C₂ D₂}
  {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
  {Q Q' : CenteredBimod CC DD}

/-- The diagram `Φ₃` of centered bimodule functors `Q ⟶ Q'`, with the bimodule
transformations between them, is induced on composites along the middle braided tensor
category `A₂` by the diagrams `Φ₁`, of centered bimodule functors `M ⟶ M'`, and `Φ₂`, of
centered bimodule functors `N ⟶ N'`; the three are functors from one category `J`, and `c`
presents `Q` as the composite of `M` and `N` along `A₂`, `c'` presents `Q'` as the composite
of `M'` and `N'`. There is one family of isomorphisms
`e j m n : Φ₃ j (m ⊠ n) ≅ Φ₁ j m ⊠ Φ₂ j n`, for the objects `j` of `J`, such that
* for every object `j`, the isomorphisms `e j` exhibit the functor `Φ₃ j` as induced by
  `Φ₁ j` and `Φ₂ j`: they are natural in `m` and `n`, they take the balancing of `c` to that
  of `c'`, through the lineators of `Φ₁ j` and of `Φ₂ j` at the central objects
  `F_D₁ (𝟙 ⊠ a)` and `F_C₂ (a ⊠ 𝟙)`, and they take the lineators of `Φ₃ j` for the left
  action of `c₁ ⊠ c₂` and for the right action of `d₁ ⊠ d₂` to the lineators of `Φ₁ j` for
  `c₁` and `d₁` and of `Φ₂ j` for `c₂` and `d₂`, through the isomorphisms
  `(c₁ ⊙ₗ m) ⊠ (c₂ ⊙ₗ n) ≅ (c₁ ⊠ c₂) ⊙ₗ (m ⊠ n)` and
  `(m ⊙ᵣ d₁) ⊠ (n ⊙ᵣ d₂) ≅ (m ⊠ n) ⊙ᵣ (d₁ ⊠ d₂)` of `c` and `c'`;
* for every morphism `s : i ⟶ j` of `J`, they carry the component of the transformation
  `Φ₃ s` at `m ⊠ n` to `Φ₁ s m ⊠ Φ₂ s n`: that component followed by `e j m n` is `e i m n`
  followed by `Φ₁ s m ⊠ Φ₂ i n` and by `Φ₁ j m ⊠ Φ₂ s n`.

This is the composition along an object of the 3-morphisms and of the 4-morphisms of the
Morita theory of braided tensor categories, as a relation between diagrams: the relative
Deligne–Kelly tensor product over a braided tensor category as a functor of its two
factors. By the universal property of `c`, the diagrams `Φ₁` and `Φ₂` determine the
underlying functors of `Φ₃` up to isomorphisms that carry transformations to
transformations.

Convention: a relation, not a chosen functor, as the relative tensor product is unique up to equivalence only; stated for diagrams of any shape `J`, one family of isomorphisms serving every transformation of the diagram; a constant diagram gives `PrTensor.CenteredBimod.IsHInducedFunctor`.

See more: standard notion (the bimodule transformation induced on relative tensor products of centered bimodule categories by two bimodule transformations) -/
def IsHInducedDiagram (c : HComposite M N cC cD Q) (c' : HComposite M' N' cC cD Q')
    {J : Type*} [Category J] (Φ₁ : J ⥤ (M ⟶ M')) (Φ₂ : J ⥤ (N ⟶ N')) (Φ₃ : J ⥤ (Q ⟶ Q')) :
    Prop :=
  ∃ e : ∀ (j : J) (m : M.carrier) (n : N.carrier),
      (Φ₃.obj j).toHom.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj ((Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.obj m)).obj
          ((Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor.obj n),
    (∀ (j : J) {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n'),
      (Φ₃.obj j).toHom.toBimoduleFunctor.toFunctor.map
            ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g) ≫
          (e j m' n').hom =
        (e j m n).hom ≫
          (c'.functor.functor.map ((Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.map f)).app
              ((Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.functor.obj ((Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.obj m')).map
              ((Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor.map g)) ∧
    (∀ (j : J) (m : M.carrier) (a : A₂.carrier) (n : N.carrier),
      (Φ₃.obj j).toHom.toBimoduleFunctor.toFunctor.map (c.functor.balancing m a n).hom ≫
          (e j m (a ⊙ₗ n)).hom ≫
            (c'.functor.functor.obj ((Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.obj m)).map
              (δₗ (Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 n) =
        (e j (m ⊙ᵣ a) n).hom ≫
          (c'.functor.functor.map
              (δᵣ (Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor m (D₁.right.obj a).1)).app
              ((Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.balancing ((Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.obj m) a
              ((Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor.obj n)).hom) ∧
    (∀ (j : J) (c₁ : C₁.carrier) (c₂ : C₂.carrier) (m : M.carrier) (n : N.carrier),
      (Φ₃.obj j).toHom.toBimoduleFunctor.toFunctor.map (c.leftIso c₁ c₂ m n).hom ≫
          δₗ (Φ₃.obj j).toHom.toBimoduleFunctor.toFunctor ((cC.balanced.functor.obj c₁).obj c₂)
              ((c.functor.functor.obj m).obj n) ≫
            ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ (e j m n).hom) =
        (e j (c₁ ⊙ₗ m) (c₂ ⊙ₗ n)).hom ≫
          (c'.functor.functor.map (δₗ (Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor c₁ m)).app
              ((Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor.obj (c₂ ⊙ₗ n)) ≫
            (c'.functor.functor.obj
                  (c₁ ⊙ₗ (Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.obj m)).map
                (δₗ (Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor c₂ n) ≫
              (c'.leftIso c₁ c₂ ((Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.obj m)
                ((Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor.obj n)).hom) ∧
    (∀ (j : J) (m : M.carrier) (n : N.carrier) (d₁ : D₁.carrier) (d₂ : D₂.carrier),
      (Φ₃.obj j).toHom.toBimoduleFunctor.toFunctor.map (c.rightIso m n d₁ d₂).hom ≫
          δᵣ (Φ₃.obj j).toHom.toBimoduleFunctor.toFunctor ((c.functor.functor.obj m).obj n)
              ((cD.balanced.functor.obj d₁).obj d₂) ≫
            ((e j m n).hom ⊵ᵣ (cD.balanced.functor.obj d₁).obj d₂) =
        (e j (m ⊙ᵣ d₁) (n ⊙ᵣ d₂)).hom ≫
          (c'.functor.functor.map (δᵣ (Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor m d₁)).app
              ((Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor.obj (n ⊙ᵣ d₂)) ≫
            (c'.functor.functor.obj
                  ((Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.obj m ⊙ᵣ d₁)).map
                (δᵣ (Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor n d₂) ≫
              (c'.rightIso ((Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.obj m)
                ((Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor.obj n) d₁ d₂).hom) ∧
    ∀ {i j : J} (s : i ⟶ j) (m : M.carrier) (n : N.carrier),
      (Φ₃.map s).1.app ((c.functor.functor.obj m).obj n) ≫ (e j m n).hom =
        (e i m n).hom ≫
          (c'.functor.functor.map ((Φ₁.map s).1.app m)).app
              ((Φ₂.obj i).toHom.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.functor.obj ((Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.obj m)).map
              ((Φ₂.map s).1.app n)

end CenteredBimod

end PrTensor

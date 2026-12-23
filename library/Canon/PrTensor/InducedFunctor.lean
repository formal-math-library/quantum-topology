/-
The functor induced on composites of bimodule categories, and of centered bimodule
categories, by two bimodule functors.
-/
import Canon.PrTensor.CenteredComposite

/-!
# Functors induced on composites of bimodule categories

In the Morita theory of tensor categories of Brochier, Jordan and Snyder the 1-morphisms,
bimodule categories, are composed by the relative Deligne–Kelly tensor product
(`PrTensor.BimodCatB.Composite`). The 2-morphisms, bimodule functors, are composed along a
1-morphism as functors, and along an object by the functor that two of them induce on the
relative tensor products, `F ⊠ G : M ⊠ N ⟶ M' ⊠ N'`. In the Morita theory of braided tensor
categories the same functor composes 3-morphisms, centered bimodule functors, along a
1-morphism.

* `PrTensor.BimodCatB.IsInducedFunctor c c' F G H`: the bimodule functor `H` is induced on the
  composites presented by `c` and `c'` by the bimodule functors `F` and `G`.
* `PrTensor.CenteredBimod.IsInducedFunctor c c' F G H`: the same for composites of centered
  bimodule categories and centered bimodule functors.

The composition of centered bimodule functors along an object is
`PrTensor.CenteredBimod.IsHInducedFunctor`.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

namespace BimodCatB

variable {A B C : TensCat k} {M M' : BimodCatB A B} {N N' : BimodCatB B C}
  {Q Q' : BimodCatB A C}

/-- The bimodule functor `H : Q → Q'` is induced by the bimodule functors `F : M → M'` and
`G : N → N'` between composites along the middle tensor category `B`, where `c` presents `Q`
as the composite of `M` and `N` and `c'` presents `Q'` as the composite of `M'` and `N'`:
there are isomorphisms `e m n : H (m ⊠ n) ≅ F m ⊠ G n`, natural in `m` and `n`, that
* take the balancing of `c` to that of `c'`: moving `b` across inside `c` and then pulling
  it out of `G` is the same as pulling it out of `F` and then moving it across inside `c'`;
* take the left lineators of `c` and of `H` to those of `F` and of `c'`;
* take the right lineators of `c` and of `H` to those of `G` and of `c'`.

The lineators of a composite are those of the functors `- ⊠ n` and `m ⊠ -`. By the universal
property of `c` the functor `H` is determined up to isomorphism of bimodule functors. This
is the horizontal composition, along an object, of 2-morphisms of the Morita theory of
tensor categories, as a relation.

See more: dsps-dualizable-tensor-categories p.42
See more: dsps-dualizable-tensor-categories p.41
See more: brochier-jordan-snyder-dualizability p.4 -/
def IsInducedFunctor (c : Composite M N Q) (c' : Composite M' N' Q') (F : Hom M M')
    (G : Hom N N') (H : Hom Q Q') : Prop :=
  ∃ e : ∀ (m : M.carrier) (n : N.carrier),
      H.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m)).obj
          (G.toBimoduleFunctor.toFunctor.obj n),
    (∀ {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n'),
      H.toBimoduleFunctor.toFunctor.map
            ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g) ≫
          (e m' n').hom =
        (e m n).hom ≫
          (c'.functor.functor.map (F.toBimoduleFunctor.toFunctor.map f)).app
              (G.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m')).map
              (G.toBimoduleFunctor.toFunctor.map g)) ∧
    (∀ (m : M.carrier) (b : B.carrier) (n : N.carrier),
      H.toBimoduleFunctor.toFunctor.map (c.functor.balancing m b n).hom ≫
          (e m (b ⊙ₗ n)).hom ≫
            (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m)).map
              (δₗ G.toBimoduleFunctor.toFunctor b n) =
        (e (m ⊙ᵣ b) n).hom ≫
          (c'.functor.functor.map (δᵣ F.toBimoduleFunctor.toFunctor m b)).app
              (G.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.balancing (F.toBimoduleFunctor.toFunctor.obj m) b
              (G.toBimoduleFunctor.toFunctor.obj n)).hom) ∧
    (∀ (a : A.carrier) (m : M.carrier) (n : N.carrier),
      H.toBimoduleFunctor.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) ≫
          δₗ H.toBimoduleFunctor.toFunctor a ((c.functor.functor.obj m).obj n) ≫
            (a ⊴ₗ (e m n).hom) =
        (e (a ⊙ₗ m) n).hom ≫
          (c'.functor.functor.map (δₗ F.toBimoduleFunctor.toFunctor a m)).app
              (G.toBimoduleFunctor.toFunctor.obj n) ≫
            δₗ (c'.functor.functor.flip.obj (G.toBimoduleFunctor.toFunctor.obj n)) a
              (F.toBimoduleFunctor.toFunctor.obj m)) ∧
    ∀ (m : M.carrier) (n : N.carrier) (x : C.carrier),
      H.toBimoduleFunctor.toFunctor.map (δᵣ (c.functor.functor.obj m) n x) ≫
          δᵣ H.toBimoduleFunctor.toFunctor ((c.functor.functor.obj m).obj n) x ≫
            ((e m n).hom ⊵ᵣ x) =
        (e m (n ⊙ᵣ x)).hom ≫
          (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m)).map
              (δᵣ G.toBimoduleFunctor.toFunctor n x) ≫
            δᵣ (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m))
              (G.toBimoduleFunctor.toFunctor.obj n) x

end BimodCatB

namespace CenteredBimod

variable {A B : BrTensCat k} {C D E : CentralAlg A B} {M M' : CenteredBimod C D}
  {N N' : CenteredBimod D E} {Q Q' : CenteredBimod C E}

/-- The centered bimodule functor `H : Q ⟶ Q'` is induced by the centered bimodule functors
`F : M ⟶ M'` and `G : N ⟶ N'` between composites of centered bimodule categories along the
middle central algebra `D`: the underlying bimodule functor of `H` is induced by those of
`F` and `G` on the underlying composites of bimodule categories. The centered structures do
not enter the relation; they are carried by `H`, `F` and `G`. This is the horizontal
composition, along a 1-morphism, of 3-morphisms of the Morita theory of braided tensor
categories. -/
def IsInducedFunctor (c : Composite M N Q) (c' : Composite M' N' Q') (F : M ⟶ M')
    (G : N ⟶ N') (H : Q ⟶ Q') : Prop :=
  BimodCatB.IsInducedFunctor c.toComposite c'.toComposite F.toHom G.toHom H.toHom

end CenteredBimod

end PrTensor

/-
The bimodule transformation induced on composites of bimodule categories by two bimodule
transformations.
-/
import Canon.Lemmas.TensorCat.InducedFunctor
import Canon.PrTensor.Bimodule

/-!
# Transformations induced on composites of bimodule categories

In the Morita theories of tensor categories and of braided tensor categories bimodule
categories are composed by the relative Deligne–Kelly tensor product `M ⊠ N`, which is
functorial in its two factors: bimodule functors `F : M ⟶ M'` and `G : N ⟶ N'` induce a
bimodule functor `F ⊠ G : M ⊠ N ⟶ M' ⊠ N'`, and bimodule transformations `α : F ⟶ F'` and
`β : G ⟶ G'` induce a bimodule transformation `α ⊠ β : F ⊠ G ⟶ F' ⊠ G'`. As `M ⊠ N` and
`F ⊠ G` are determined up to equivalence and up to isomorphism only, the transformation
`α ⊠ β` is described relative to presentations of its source and of its target.

* `Published3.CompositeComparison c c' F G H`: the families of isomorphisms
  `H (m ⊠ n) ≅ F m ⊠ G n`.
* `Published3.IsInducedTransformation c c' e e' α β γ`: the bimodule transformation `γ` is
  `α ⊠ β`, through presentations `e` of its source and `e'` of its target as induced functors.
-/

namespace Published3

open CategoryTheory PrTensor

universe u

variable {k : Type u} [Field k] {A B C : TensCat k} {M M' : BimodCatB A B} {N N' : BimodCatB B C}
  {Q Q' : BimodCatB A C}

/-- The type of the families of isomorphisms `H (m ⊠ n) ≅ F m ⊠ G n`, one for each object `m`
of `M` and each object `n` of `N`, that compare the bimodule functor `H : Q ⟶ Q'` at the
objects `m ⊠ n` with the bimodule functors `F : M ⟶ M'` and `G : N ⟶ N'`, where `c` presents
`Q` as the composite of `M` and `N` and `c'` presents `Q'` as the composite of `M'` and
`N'`. -/
abbrev CompositeComparison (c : BimodCatB.Composite M N Q) (c' : BimodCatB.Composite M' N' Q')
    (F : M ⟶ M') (G : N ⟶ N') (H : Q ⟶ Q') : Type (u + 1) :=
  ∀ (m : M.carrier) (n : N.carrier),
    H.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m)).obj
        (G.toBimoduleFunctor.toFunctor.obj n)

/-- The bimodule transformation `γ : H ⟶ H'` is the transformation `α ⊠ β` induced on
composites by the bimodule transformations `α : F ⟶ F'` and `β : G ⟶ G'`. Here `c` presents `Q`
as the composite, the relative Deligne–Kelly tensor product, of the bimodule categories `M` and
`N` along the middle tensor category, `c'` presents `Q'` as the composite of `M'` and `N'`, and
* the isomorphisms `e m n : H (m ⊠ n) ≅ F m ⊠ G n` exhibit the bimodule functor `H : Q ⟶ Q'` as
  induced by `F` and `G`: they are natural in `m` and `n` and compatible with the balancings and
  with the lineators of the three functors;
* the isomorphisms `e' m n : H' (m ⊠ n) ≅ F' m ⊠ G' n` exhibit `H'` as induced by `F'` and `G'`;
* `e` and `e'` carry the component of `γ` at `m ⊠ n` to the morphism
  `α m ⊠ β n : F m ⊠ G n ⟶ F' m ⊠ G' n`.

Given such `e` and `e'`, there is exactly one such `γ`. For the composites of the bimodule
categories that underlie centered bimodule categories this is the composition of 4-morphisms
along a 1-morphism in the Morita theory of braided tensor categories, and for arbitrary bimodule
categories that of 3-morphisms along an object in the Morita theory of tensor categories.

Convention: the relative tensor product is functorial by its universal property, so its value on transformations depends on the choice of the induced functors and of the isomorphisms that exhibit them; these are arguments.

See more: dsps-dualizable-tensor-categories p.41
See more: brochier-jordan-snyder-dualizability p.43 -/
def IsInducedTransformation (c : BimodCatB.Composite M N Q) (c' : BimodCatB.Composite M' N' Q')
    {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : Q ⟶ Q'} (e : CompositeComparison c c' F G H)
    (e' : CompositeComparison c c' F' G' H') (α : F ⟶ F') (β : G ⟶ G') (γ : H ⟶ H') : Prop :=
  TensorCat.IsInducedFunctorIso c.functor c'.functor F.toBimoduleFunctor G.toBimoduleFunctor
      H.toBimoduleFunctor e ∧
    TensorCat.IsInducedFunctorIso c.functor c'.functor F'.toBimoduleFunctor G'.toBimoduleFunctor
      H'.toBimoduleFunctor e' ∧
    ∀ (m : M.carrier) (n : N.carrier),
      γ.1.app ((c.functor.functor.obj m).obj n) ≫ (e' m n).hom =
        (e m n).hom ≫
          (c'.functor.functor.map (α.1.app m)).app (G.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.functor.obj (F'.toBimoduleFunctor.toFunctor.obj m)).map (β.1.app n)

end Published3

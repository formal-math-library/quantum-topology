/-
Diagrams of bimodule functors and bimodule transformations induced on composites of bimodule
categories.
-/
import Canon.Lemmas.TensorCat.InducedFunctor
import Canon.PrTensor.InducedFunctor

/-!
# Diagrams induced on composites of bimodule categories

In the Morita theory of tensor categories of Brochier, Jordan and Snyder the 1-morphisms,
bimodule categories, are composed by the relative Deligne–Kelly tensor product
(`PrTensor.BimodCatB.Composite`). This product is functorial in its two factors: two
bimodule functors `F : M ⟶ M'` and `G : N ⟶ N'` induce a bimodule functor
`F ⊠ G : M ⊠ N ⟶ M' ⊠ N'` (`PrTensor.BimodCatB.IsInducedFunctor`), and two bimodule
transformations `α : F ⟶ F'` and `β : G ⟶ G'` induce a bimodule transformation
`α ⊠ β : F ⊠ G ⟶ F' ⊠ G'`. These are the composites along an object of the 2-morphisms and
of the 3-morphisms of the Morita theory.

* `PrTensor.BimodCatB.IsInducedDiagram c c' Φ₁ Φ₂ Φ₃`: the diagram `Φ₃` of bimodule functors
  between two composites, and of bimodule transformations between them, is induced by the
  diagrams `Φ₁` and `Φ₂` of bimodule functors between the factors.

The relation is stated for diagrams, functors from a category `J`, rather than for single
transformations, because the induced functors are determined up to isomorphism only: one
family of comparison isomorphisms serves all the transformations of a diagram, so that
induced transformations compose.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k]

namespace BimodCatB

variable {A B C : TensCat k} {M M' : BimodCatB A B} {N N' : BimodCatB B C}
  {Q Q' : BimodCatB A C}

/-- The diagram `Φ₃` of bimodule functors `Q ⟶ Q'`, with the bimodule transformations
between them, is induced on composites by the diagrams `Φ₁`, of bimodule functors `M ⟶ M'`,
and `Φ₂`, of bimodule functors `N ⟶ N'`; the three are functors from one category `J`, and
`c` presents `Q` as the composite of `M` and `N` along the middle tensor category `B`, `c'`
presents `Q'` as the composite of `M'` and `N'`. There is one family of isomorphisms
`e j m n : Φ₃ j (m ⊠ n) ≅ Φ₁ j m ⊠ Φ₂ j n`, for the objects `j` of `J`, such that
* for every object `j`, the isomorphisms `e j` exhibit the functor `Φ₃ j` as induced by
  `Φ₁ j` and `Φ₂ j`: they are natural in `m` and `n` and take the balancing of `c` to that
  of `c'`, the left lineators of `c` and `Φ₃ j` to those of `Φ₁ j` and `c'`, and the right
  lineators of `c` and `Φ₃ j` to those of `Φ₂ j` and `c'`;
* for every morphism `s : i ⟶ j` of `J`, they carry the component of the transformation
  `Φ₃ s` at `m ⊠ n` to `Φ₁ s m ⊠ Φ₂ s n`: that component followed by `e j m n` is `e i m n`
  followed by `Φ₁ s m ⊠ Φ₂ i n` and by `Φ₁ j m ⊠ Φ₂ s n`.

This is the composition along an object of the 2-morphisms and of the 3-morphisms of the
Morita theory of tensor categories, as a relation between diagrams: the relative
Deligne–Kelly tensor product as a functor of its two factors. By the universal property of
`c`, the diagrams `Φ₁` and `Φ₂` determine `Φ₃` up to a natural isomorphism.

Convention: a relation, not a chosen functor, as the relative tensor product is unique up to equivalence only; stated for diagrams of any shape `J`, one family of isomorphisms serving every transformation of the diagram; a constant diagram gives `PrTensor.BimodCatB.IsInducedFunctor`.

See more: standard notion (the bimodule transformation induced on relative tensor products of bimodule categories by two bimodule transformations) -/
def IsInducedDiagram (c : Composite M N Q) (c' : Composite M' N' Q') {J : Type*} [Category J]
    (Φ₁ : J ⥤ (M ⟶ M')) (Φ₂ : J ⥤ (N ⟶ N')) (Φ₃ : J ⥤ (Q ⟶ Q')) : Prop :=
  ∃ e : ∀ (j : J) (m : M.carrier) (n : N.carrier),
      (Φ₃.obj j).toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj ((Φ₁.obj j).toBimoduleFunctor.toFunctor.obj m)).obj
          ((Φ₂.obj j).toBimoduleFunctor.toFunctor.obj n),
    (∀ j : J, TensorCat.IsInducedFunctorIso c.functor c'.functor (Φ₁.obj j).toBimoduleFunctor
      (Φ₂.obj j).toBimoduleFunctor (Φ₃.obj j).toBimoduleFunctor (e j)) ∧
    ∀ {i j : J} (s : i ⟶ j) (m : M.carrier) (n : N.carrier),
      (Φ₃.map s).1.app ((c.functor.functor.obj m).obj n) ≫ (e j m n).hom =
        (e i m n).hom ≫
          (c'.functor.functor.map ((Φ₁.map s).1.app m)).app
              ((Φ₂.obj i).toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.functor.obj ((Φ₁.obj j).toBimoduleFunctor.toFunctor.obj m)).map
              ((Φ₂.map s).1.app n)

end BimodCatB

end PrTensor

import Canon.PrTensor.ExternalProduct
import Canon.PrTensor.InducedDiagram
import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedCells

/-!
# Cells of presentable tensor categories in a diagram of spaces

An assignment of cells sends tensor categories, bimodule categories, cocontinuous bimodule
functors and bimodule transformations to cells of dimensions zero to three of a diagram of
3-fold simplicial spaces over finite pointed sets, respecting sources and targets. It is
exhaustive when it reaches every component in dimensions zero to two, is bijective on components
in dimension three, and these components are contractible.

* `BraidedDualizability.TensModel.TensCells`: an assignment of cells;
* `BraidedDualizability.TensModel.TensCells.IsExhaustive`: exhaustiveness;
* `BraidedDualizability.TensModel.TensCells.FunctorComposites`, `BimoduleComposites`,
  `ProductCells`: cells that exhibit composites and products with the prescribed faces.
-/

universe u

noncomputable section

open CategoryTheory Limits Simplicial Opposite

namespace BraidedDualizability.TensModel

open Canon Canon.MultiSimplicialSpace PrTensor

/-- An assignment of cells of a diagram of 3-fold simplicial spaces to tensor categories,
bimodule categories, cocontinuous bimodule functors and bimodule transformations, with the
ends of each cell the cells of its source and target. -/
structure TensCells (k : Type u) [Field k] (X : GammaSpace.{u + 1} 3) where
  /-- The object of a tensor category. -/
  obj : TensCat k → (X.level 1).Object
  /-- The 1-morphism of a bimodule category. -/
  bimodule {C D : TensCat k} : BimodCatB C D → (Hom (obj C) (obj D)).Object
  /-- The 2-morphism of a cocontinuous bimodule functor. -/
  functor {C D : TensCat k} {M N : BimodCatB C D} :
    (M ⟶ N) → (Hom (bimodule M) (bimodule N)).Object
  /-- The 3-morphism of a bimodule transformation. -/
  transformation {C D : TensCat k} {M N : BimodCatB C D} {F G : M ⟶ N} :
    (F ⟶ G) → (Hom (functor F) (functor G)).Object

namespace TensCells

variable {k : Type u} [Field k] {X : GammaSpace.{u + 1} 3} (A : TensCells k X)

/-- Every component of objects, of 1-morphisms and of 2-morphisms contains a cell of the
assignment, transformations correspond to the components of 3-morphisms, and these components
are contractible. -/
structure IsExhaustive : Prop where
  /-- Tensor categories reach every component of objects. -/
  obj_surjective : Function.Surjective fun C ↦ SSet.π₀.mk (A.obj C)
  /-- Bimodule categories reach every component of 1-morphisms. -/
  bimodule_surjective (C D : TensCat k) :
    Function.Surjective fun M : BimodCatB C D ↦ SSet.π₀.mk (A.bimodule M)
  /-- Bimodule functors reach every component of 2-morphisms. -/
  functor_surjective {C D : TensCat k} (M N : BimodCatB C D) :
    Function.Surjective fun F : M ⟶ N ↦ SSet.π₀.mk (A.functor F)
  /-- Transformations correspond to the components of 3-morphisms. -/
  transformation_bijective {C D : TensCat k} {M N : BimodCatB C D} (F G : M ⟶ N) :
    Function.Bijective fun η : F ⟶ G ↦ SSet.π₀.mk (A.transformation η)
  /-- The component of the 3-morphism of a transformation is contractible. -/
  isWeakEquivalence_component {C D : TensCat k} {M N : BimodCatB C D} {F G : M ⟶ N}
    (η : F ⟶ G) : Canon.IsWeakEquivalence
      (terminal.from (componentsSubcomplex _ {SSet.π₀.mk (A.transformation η)} : SSet))

/-- Cells exhibiting composition of bimodule functors, horizontal composition and composition
of transformations, with the prescribed faces. -/
structure FunctorComposites where
  /-- The identity transformation is sent to the identity 3-morphism. -/
  identity_functor {C D : TensCat k} {M N : BimodCatB C D} (F : M ⟶ N) :
    MultiSimplicialSpace.identity (A.functor F) = A.transformation (𝟙 F)
  /-- A triangle exhibits the composite of two transformations. -/
  exists_comp_transformation {C D : TensCat k} {M N : BimodCatB C D} {F G H : M ⟶ N}
    (η : F ⟶ G) (θ : G ⟶ H) :
    ∃ σ, IsComposite (A.transformation η) (A.transformation θ) (A.transformation (η ≫ θ)) σ
  /-- The triangle of the composite of two bimodule functors. -/
  comp {C D : TensCat k} {M N R : BimodCatB C D} :
    (M ⟶ N) → (N ⟶ R) → (Hom (A.obj C) (A.obj D)).Simplices 2
  /-- Its faces are the two functors and their composite. -/
  isComposite_comp {C D : TensCat k} {M N R : BimodCatB C D} (F : M ⟶ N) (G : N ⟶ R) :
    IsComposite (A.functor F) (A.functor G) (A.functor (F ≫ G)) (comp F G)
  /-- Two transformations give a morphism of triangles over their horizontal composite. -/
  exists_whisker {C D : TensCat k} {M N R : BimodCatB C D} {F F' : M ⟶ N} {G G' : N ⟶ R}
    (η : F ⟶ F') (θ : G ⟶ G') :
    ∃ ω : (Hom (comp F G) (comp F' G')).Object,
      mapCell₁ (faceMap _ 2) ω.1 = cell (A.transformation η) ∧
        mapCell₁ (faceMap _ 0) ω.1 = cell (A.transformation θ) ∧
        mapCell₁ (faceMap _ 1) ω.1 = cell (A.transformation
          (Bicategory.whiskerRight η G ≫ Bicategory.whiskerLeft F' θ))

end TensCells

/-- Comparison isomorphisms `H (m ⊠ n) ≅ F m ⊠ G n` between composites of bimodule
categories. -/
abbrev InducedComparison {k : Type u} [Field k] {A B C : TensCat k} {M M' : BimodCatB A B}
    {N N' : BimodCatB B C} {Q Q' : BimodCatB A C} (c : BimodCatB.Composite M N Q)
    (c' : BimodCatB.Composite M' N' Q') (F : M ⟶ M') (G : N ⟶ N') (H : Q ⟶ Q') :
    Type (u + 1) :=
  ∀ (m : M.carrier) (n : N.carrier),
    H.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m)).obj
        (G.toBimoduleFunctor.toFunctor.obj n)

namespace InducedComparison

variable {k : Type u} [Field k] {A B C : TensCat k} {M M' : BimodCatB A B}
  {N N' : BimodCatB B C} {Q Q' : BimodCatB A C} {c : BimodCatB.Composite M N Q}
  {c' : BimodCatB.Composite M' N' Q'} {F F₁ : M ⟶ M'} {G G₁ : N ⟶ N'} {H H₁ : Q ⟶ Q'}

/-- The comparisons exhibit `H` as induced by `F` and `G`. -/
abbrev IsInduced (e : InducedComparison c c' F G H) : Prop :=
  TensorCat.IsInducedFunctorIso c.functor c'.functor F.toBimoduleFunctor G.toBimoduleFunctor
    H.toBimoduleFunctor e

/-- Two comparisons carry the component of `ζ` at `m ⊠ n` to `η m ⊠ θ n`. -/
abbrev IsInducedTransformation (e : InducedComparison c c' F G H)
    (e₁ : InducedComparison c c' F₁ G₁ H₁) (η : F ⟶ F₁) (θ : G ⟶ G₁) (ζ : H ⟶ H₁) : Prop :=
  ∀ (m : M.carrier) (n : N.carrier),
    ζ.1.app ((c.functor.functor.obj m).obj n) ≫ (e₁ m n).hom =
      (e m n).hom ≫
        (c'.functor.functor.map (η.1.app m)).app (G.toBimoduleFunctor.toFunctor.obj n) ≫
          (c'.functor.functor.obj (F₁.toBimoduleFunctor.toFunctor.obj m)).map (θ.1.app n)

end InducedComparison

namespace TensCells

variable {k : Type u} [Field k] {X : GammaSpace.{u + 1} 3} (A : TensCells k X)

/-- Cells exhibiting composition along objects, with the prescribed faces. -/
structure BimoduleComposites where
  /-- The triangle of a composite of bimodule categories. -/
  comp {C D E : TensCat k} {M : BimodCatB C D} {N : BimodCatB D E} {R : BimodCatB C E} :
    BimodCatB.Composite M N R → (X.level 1).Simplices 2
  /-- Its faces are the bimodule categories. -/
  isComposite_comp {C D E : TensCat k} {M : BimodCatB C D} {N : BimodCatB D E}
    {R : BimodCatB C E} (c : BimodCatB.Composite M N R) :
    IsComposite (A.bimodule M) (A.bimodule N) (A.bimodule R) (comp c)
  /-- The morphism of triangles of an induced bimodule functor. -/
  square {C D E : TensCat k} {M M' : BimodCatB C D} {N N' : BimodCatB D E}
    {R R' : BimodCatB C E} {c : BimodCatB.Composite M N R} {c' : BimodCatB.Composite M' N' R'}
    {F : M ⟶ M'} {G : N ⟶ N'} {H : R ⟶ R'} (e : InducedComparison c c' F G H) :
    e.IsInduced → (Hom (comp c) (comp c')).Object
  /-- Its faces are the three functors. -/
  faces_square {C D E : TensCat k} {M M' : BimodCatB C D} {N N' : BimodCatB D E}
    {R R' : BimodCatB C E} {c : BimodCatB.Composite M N R} {c' : BimodCatB.Composite M' N' R'}
    {F : M ⟶ M'} {G : N ⟶ N'} {H : R ⟶ R'} (e : InducedComparison c c' F G H)
    (he : e.IsInduced) :
    mapCell₁ (faceMap _ 2) (square e he).1 = cell (A.functor F) ∧
      mapCell₁ (faceMap _ 0) (square e he).1 = cell (A.functor G) ∧
      mapCell₁ (faceMap _ 1) (square e he).1 = cell (A.functor H)
  /-- An induced transformation gives a morphism of squares over the three transformations. -/
  exists_cube {C D E : TensCat k} {M M' : BimodCatB C D} {N N' : BimodCatB D E}
    {R R' : BimodCatB C E} {c : BimodCatB.Composite M N R} {c' : BimodCatB.Composite M' N' R'}
    {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : R ⟶ R'} (e : InducedComparison c c' F G H)
    (he : e.IsInduced) (e' : InducedComparison c c' F' G' H') (he' : e'.IsInduced)
    (η : F ⟶ F') (θ : G ⟶ G') (ζ : H ⟶ H') :
    e.IsInducedTransformation e' η θ ζ →
      ∃ ω : (Hom (square e he) (square e' he')).Object,
        mapCell₂ (faceMap _ 2) (cell ω) = cell₃ (A.transformation η) ∧
          mapCell₂ (faceMap _ 0) (cell ω) = cell₃ (A.transformation θ) ∧
          mapCell₂ (faceMap _ 1) (cell ω) = cell₃ (A.transformation ζ)

set_option genSizeOf false in
set_option genInjectivity false in
/-- Cells over two points exhibiting Deligne–Kelly products, with the prescribed components
and products. -/
structure ProductCells where
  /-- The pair of a product of tensor categories. -/
  objProd {C C' Q : TensCat k} : TensCat.Product C C' Q → (X.level 2).Object
  /-- Its components and product. -/
  faces_objProd {C C' Q : TensCat k} (T : TensCat.Product C C' Q) :
    Object.map X.pairFst (objProd T) = A.obj C ∧ Object.map X.pairSnd (objProd T) = A.obj C' ∧
      Object.map X.pairMul (objProd T) = A.obj Q
  /-- The pair of a product of bimodule categories. -/
  bimoduleProd {C C' Q D D' Q' : TensCat k} {TC : TensCat.Product C C' Q}
    {TD : TensCat.Product D D' Q'} {M : BimodCatB C D} {M' : BimodCatB C' D'}
    {R : BimodCatB Q Q'} :
    BimodCatB.ExternalProduct M M' TC TD R → (Hom (objProd TC) (objProd TD)).Object
  /-- Its components and product. -/
  faces_bimoduleProd {C C' Q D D' Q' : TensCat k} {TC : TensCat.Product C C' Q}
    {TD : TensCat.Product D D' Q'} {M : BimodCatB C D} {M' : BimodCatB C' D'}
    {R : BimodCatB Q Q'} (E : BimodCatB.ExternalProduct M M' TC TD R) :
    mapCell₁ X.pairFst (bimoduleProd E).1 = (A.bimodule M).1 ∧
      mapCell₁ X.pairSnd (bimoduleProd E).1 = (A.bimodule M').1 ∧
      mapCell₁ X.pairMul (bimoduleProd E).1 = (A.bimodule R).1
  /-- The pair of a product of bimodule functors. -/
  functorProd {C C' Q D D' Q' : TensCat k} {TC : TensCat.Product C C' Q}
    {TD : TensCat.Product D D' Q'} {M N : BimodCatB C D} {M' N' : BimodCatB C' D'}
    {R S : BimodCatB Q Q'} {E : BimodCatB.ExternalProduct M M' TC TD R}
    {E' : BimodCatB.ExternalProduct N N' TC TD S} {F : M ⟶ N} {F' : M' ⟶ N'} {H : R ⟶ S}
    (e : BimodCatB.ProductComparison E E' F F' H) :
    BimodCatB.IsProductVia E E' F F' H e → (Hom (bimoduleProd E) (bimoduleProd E')).Object
  /-- Its components and product. -/
  faces_functorProd {C C' Q D D' Q' : TensCat k} {TC : TensCat.Product C C' Q}
    {TD : TensCat.Product D D' Q'} {M N : BimodCatB C D} {M' N' : BimodCatB C' D'}
    {R S : BimodCatB Q Q'} {E : BimodCatB.ExternalProduct M M' TC TD R}
    {E' : BimodCatB.ExternalProduct N N' TC TD S} {F : M ⟶ N} {F' : M' ⟶ N'} {H : R ⟶ S}
    (e : BimodCatB.ProductComparison E E' F F' H)
    (he : BimodCatB.IsProductVia E E' F F' H e) :
    mapCell₂ X.pairFst (cell (functorProd e he)) = cell (A.functor F) ∧
      mapCell₂ X.pairSnd (cell (functorProd e he)) = cell (A.functor F') ∧
      mapCell₂ X.pairMul (cell (functorProd e he)) = cell (A.functor H)
  /-- A product of transformations gives a morphism of pairs over the three transformations. -/
  exists_productTransformation {C C' Q D D' Q' : TensCat k} {TC : TensCat.Product C C' Q}
    {TD : TensCat.Product D D' Q'} {M N : BimodCatB C D} {M' N' : BimodCatB C' D'}
    {R S : BimodCatB Q Q'} {E : BimodCatB.ExternalProduct M M' TC TD R}
    {E' : BimodCatB.ExternalProduct N N' TC TD S} {F G : M ⟶ N} {F' G' : M' ⟶ N'}
    {H K : R ⟶ S} (e : BimodCatB.ProductComparison E E' F F' H)
    (e' : BimodCatB.ProductComparison E E' G G' K) (η : F ⟶ G) (η' : F' ⟶ G') (ζ : H ⟶ K)
    (h : BimodCatB.IsProductTransformation E E' e e' η η' ζ) :
    ∃ ω : (Hom (functorProd e h.1) (functorProd e' h.2.1)).Object,
      mapCell₃ X.pairFst (cell₃ ω) = cell₃ (A.transformation η) ∧
        mapCell₃ X.pairSnd (cell₃ ω) = cell₃ (A.transformation η') ∧
        mapCell₃ X.pairMul (cell₃ ω) = cell₃ (A.transformation ζ)

end TensCells

end BraidedDualizability.TensModel

end

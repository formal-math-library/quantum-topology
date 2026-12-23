import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.Restrictions
import Canon.BraidedDualizability.Base.Proofs.UnitProduct
import Canon.PrTensor.Presentation.Proofs.Model.TensCells

/-!
# Cells of presentable tensor categories in a diagram of categories of strings

The algebraic input of the model of `Tens`, stated in a diagram of categories of strings alone:
tensor categories, bimodule categories and bimodule functors are objects of its categories,
transformations are morphisms there fixing all ends, and composites and products are objects
over longer simplices and over two points, their faces being equalities.

* `BraidedDualizability.TensModel.productFlip`: a product with the factors exchanged;
* `BraidedDualizability.TensModel.swapPoints`: the exchange of two points;
* `BraidedDualizability.TensModel.CellData`: the input.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon BrTensModel.Universe.TensorMoritaDiagram PrTensor

section Flip

variable {k : Type u} [Field k] {C C' Q : TensCat k} (T : TensCat.Product C C' Q)

/-- The functor of a product after the exchange of the factors is monoidal through the same
comparisons. -/
@[instance_reducible]
def swapProductMonoidal :
    (CategoryTheory.Prod.swap C'.carrier C.carrier ⋙ T.functor).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso T.functor
      μIso := fun X Y ↦ Functor.Monoidal.μIso T.functor (X.2, X.1) (Y.2, Y.1)
      μIso_hom_natural_left := fun f _ ↦
        Functor.LaxMonoidal.μ_natural_left T.functor ((CategoryTheory.Prod.swap _ _).map f) _
      μIso_hom_natural_right := fun _ f ↦
        Functor.LaxMonoidal.μ_natural_right T.functor _ ((CategoryTheory.Prod.swap _ _).map f)
      associativity := fun _ _ _ ↦ Functor.LaxMonoidal.associativity T.functor _ _ _
      left_unitality := fun _ ↦ Functor.LaxMonoidal.left_unitality T.functor _
      right_unitality := fun _ ↦ Functor.LaxMonoidal.right_unitality T.functor _ }

/-- A product of tensor categories with the two factors exchanged. -/
def productFlip : TensCat.Product C' C Q where
  functor := CategoryTheory.Prod.swap C'.carrier C.carrier ⋙ T.functor
  monoidal := swapProductMonoidal T
  isDeligneKellyProduct := isDeligneKellyProduct_flip T.isDeligneKellyProduct

end Flip

/-- The exchange of two points. -/
def swapPoints : Canon.SegalGamma.mk 2 ⟶ Canon.SegalGamma.mk 2 :=
  ⟨fun i : Fin 2 ↦ some (Fin.rev i)⟩

set_option genSizeOf false in
set_option genInjectivity false in
/-- Cells of tensor categories in a diagram of categories of strings, with the properties from
which the model of `Tens` is made. -/
structure CellData (k : Type u) [Field k]
    (P : BrTensModel.Universe.TensorMoritaDiagram.{u + 1}) where
  /-- The object of a tensor category. -/
  obj : TensCat k → P.cat 1 0 0
  /-- The object of a bimodule category. -/
  bimodule {C D : TensCat k} : BimodCatB C D → P.cat 1 1 0
  bimodule_source {C D : TensCat k} (M : BimodCatB C D) :
    (P.restrA 1 (SimplexCategory.δ 1) 0).obj (bimodule M) = obj C
  bimodule_target {C D : TensCat k} (M : BimodCatB C D) :
    (P.restrA 1 (SimplexCategory.δ 0) 0).obj (bimodule M) = obj D
  /-- Bimodule functors and their transformations, functorially. -/
  functor {C D : TensCat k} (M N : BimodCatB C D) : (M ⟶ N) ⥤ P.cat 1 1 1
  functor_source {C D : TensCat k} {M N : BimodCatB C D} (F : M ⟶ N) :
    (P.restrB 1 1 (SimplexCategory.δ 1)).obj ((functor M N).obj F) = bimodule M
  functor_target {C D : TensCat k} {M N : BimodCatB C D} (F : M ⟶ N) :
    (P.restrB 1 1 (SimplexCategory.δ 0)).obj ((functor M N).obj F) = bimodule N
  functor_left {C D : TensCat k} {M N : BimodCatB C D} (F : M ⟶ N) :
    (P.restrA 1 (SimplexCategory.δ 1) 1).obj ((functor M N).obj F) =
      (P.restrB 1 0 (SimplexCategory.σ 0)).obj (obj C)
  functor_right {C D : TensCat k} {M N : BimodCatB C D} (F : M ⟶ N) :
    (P.restrA 1 (SimplexCategory.δ 0) 1).obj ((functor M N).obj F) =
      (P.restrB 1 0 (SimplexCategory.σ 0)).obj (obj D)
  functor_fixesEnds {C D : TensCat k} {M N : BimodCatB C D} {F G : M ⟶ N} (η : F ⟶ G) :
    FixesEnds ((functor M N).map η)
  /-- Up to equivalence, tensor categories are all the objects. -/
  exists_obj (x : P.cat 1 0 0) : ∃ (C : TensCat k) (f : P.cat 1 0 1),
    (P.restrB 1 0 (SimplexCategory.δ 1)).obj f = x ∧
      (P.restrB 1 0 (SimplexCategory.δ 0)).obj f = obj C
  /-- Up to equivalence, bimodule categories are all the edges between two of them. -/
  exists_bimodule {C D : TensCat k} (x : P.cat 1 1 0)
    (hx₁ : (P.restrA 1 (SimplexCategory.δ 1) 0).obj x = obj C)
    (hx₀ : (P.restrA 1 (SimplexCategory.δ 0) 0).obj x = obj D) :
    ∃ (M : BimodCatB C D) (f : P.cat 1 1 1),
      IsInvertibleString (P.column (Canon.SegalGamma.mk 1) (op ⦋1⦌)) f ∧
        (P.restrB 1 1 (SimplexCategory.δ 1)).obj f = x ∧
        (P.restrB 1 1 (SimplexCategory.δ 0)).obj f = bimodule M ∧
        (P.restrA 1 (SimplexCategory.δ 1) 1).obj f =
            (P.restrB 1 0 (SimplexCategory.σ 0)).obj (obj C) ∧
        (P.restrA 1 (SimplexCategory.δ 0) 1).obj f =
            (P.restrB 1 0 (SimplexCategory.σ 0)).obj (obj D)
  /-- A string between two bimodule categories fixing the ends is that of a functor. -/
  exists_functor {C D : TensCat k} {M N : BimodCatB C D} (x : P.cat 1 1 1)
    (h₁ : (P.restrB 1 1 (SimplexCategory.δ 1)).obj x = bimodule M)
    (h₀ : (P.restrB 1 1 (SimplexCategory.δ 0)).obj x = bimodule N)
    (hl : (P.restrA 1 (SimplexCategory.δ 1) 1).obj x =
      (P.restrB 1 0 (SimplexCategory.σ 0)).obj (obj C))
    (hr : (P.restrA 1 (SimplexCategory.δ 0) 1).obj x =
      (P.restrB 1 0 (SimplexCategory.σ 0)).obj (obj D)) :
    ∃ (F : M ⟶ N) (e : x ≅ (functor M N).obj F), FixesEnds e.hom
  /-- Transformations are the morphisms fixing the ends. -/
  map_bijective {C D : TensCat k} {M N : BimodCatB C D} (F G : M ⟶ N) :
    Function.Bijective fun η : F ⟶ G ↦
      (⟨(functor M N).map η, functor_fixesEnds η⟩ :
        { v : (functor M N).obj F ⟶ (functor M N).obj G // FixesEnds v })
  /-- The triangle of composition of two bimodule functors. -/
  comp {C D : TensCat k} {M N R : BimodCatB C D} : (M ⟶ N) → (N ⟶ R) → P.cat 1 1 2
  comp_faces {C D : TensCat k} {M N R : BimodCatB C D} (F : M ⟶ N) (G : N ⟶ R) :
    (P.restrB 1 1 (SimplexCategory.δ 2)).obj (comp F G) = (functor M N).obj F ∧
      (P.restrB 1 1 (SimplexCategory.δ 0)).obj (comp F G) = (functor N R).obj G ∧
      (P.restrB 1 1 (SimplexCategory.δ 1)).obj (comp F G) = (functor M R).obj (F ≫ G) ∧
      (P.restrA 1 (SimplexCategory.δ 1) 2).obj (comp F G) =
        (P.restrB 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj (obj C) ∧
      (P.restrA 1 (SimplexCategory.δ 0) 2).obj (comp F G) =
        (P.restrB 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj (obj D)
  /-- Transformations compose horizontally along a bimodule category. -/
  exists_whisker {C D : TensCat k} {M N R : BimodCatB C D} {F F' : M ⟶ N} {G G' : N ⟶ R}
    (η : F ⟶ F') (θ : G ⟶ G') :
    ∃ v : comp F G ⟶ comp F' G',
      HEq ((P.restrB 1 1 (SimplexCategory.δ 2)).map v) ((functor M N).map η) ∧
        HEq ((P.restrB 1 1 (SimplexCategory.δ 0)).map v) ((functor N R).map θ) ∧
        HEq ((P.restrB 1 1 (SimplexCategory.δ 1)).map v)
          ((functor M R).map (Bicategory.whiskerRight η G ≫ Bicategory.whiskerLeft F' θ))
  /-- The triangle of a composite of bimodule categories. -/
  bimoduleComp {C D E : TensCat k} {M : BimodCatB C D} {N : BimodCatB D E}
    {R : BimodCatB C E} : BimodCatB.Composite M N R → P.cat 1 2 0
  bimoduleComp_faces {C D E : TensCat k} {M : BimodCatB C D} {N : BimodCatB D E}
    {R : BimodCatB C E} (c : BimodCatB.Composite M N R) :
    (P.restrA 1 (SimplexCategory.δ 2) 0).obj (bimoduleComp c) = bimodule M ∧
      (P.restrA 1 (SimplexCategory.δ 0) 0).obj (bimoduleComp c) = bimodule N ∧
      (P.restrA 1 (SimplexCategory.δ 1) 0).obj (bimoduleComp c) = bimodule R
  /-- The square of an induced bimodule functor. -/
  horizontal {C D E : TensCat k} {M M' : BimodCatB C D} {N N' : BimodCatB D E}
    {R R' : BimodCatB C E} {c : BimodCatB.Composite M N R} {c' : BimodCatB.Composite M' N' R'}
    {F : M ⟶ M'} {G : N ⟶ N'} {H : R ⟶ R'} (e : InducedComparison c c' F G H) :
    e.IsInduced → P.cat 1 2 1
  horizontal_faces {C D E : TensCat k} {M M' : BimodCatB C D} {N N' : BimodCatB D E}
    {R R' : BimodCatB C E} {c : BimodCatB.Composite M N R} {c' : BimodCatB.Composite M' N' R'}
    {F : M ⟶ M'} {G : N ⟶ N'} {H : R ⟶ R'} (e : InducedComparison c c' F G H)
    (he : e.IsInduced) :
    (P.restrB 1 2 (SimplexCategory.δ 1)).obj (horizontal e he) = bimoduleComp c ∧
      (P.restrB 1 2 (SimplexCategory.δ 0)).obj (horizontal e he) = bimoduleComp c' ∧
      (P.restrA 1 (SimplexCategory.δ 2) 1).obj (horizontal e he) = (functor M M').obj F ∧
      (P.restrA 1 (SimplexCategory.δ 0) 1).obj (horizontal e he) = (functor N N').obj G ∧
      (P.restrA 1 (SimplexCategory.δ 1) 1).obj (horizontal e he) = (functor R R').obj H
  /-- Transformations compose along objects. -/
  exists_horizontal_hom {C D E : TensCat k} {M M' : BimodCatB C D} {N N' : BimodCatB D E}
    {R R' : BimodCatB C E} {c : BimodCatB.Composite M N R} {c' : BimodCatB.Composite M' N' R'}
    {F F₁ : M ⟶ M'} {G G₁ : N ⟶ N'} {H H₁ : R ⟶ R'} (e : InducedComparison c c' F G H)
    (he : e.IsInduced) (e₁ : InducedComparison c c' F₁ G₁ H₁) (he₁ : e₁.IsInduced)
    (η : F ⟶ F₁) (θ : G ⟶ G₁) (ζ : H ⟶ H₁) :
    e.IsInducedTransformation e₁ η θ ζ →
    ∃ v : horizontal e he ⟶ horizontal e₁ he₁,
      HEq ((P.restrA 1 (SimplexCategory.δ 2) 1).map v) ((functor M M').map η) ∧
        HEq ((P.restrA 1 (SimplexCategory.δ 0) 1).map v) ((functor N N').map θ) ∧
        HEq ((P.restrA 1 (SimplexCategory.δ 1) 1).map v) ((functor R R').map ζ) ∧
        ∀ i : Fin 2, HEq ((P.restrB 1 2 (SimplexCategory.δ i)).map v)
          (𝟙 ((P.restrB 1 2 (SimplexCategory.δ i)).obj (horizontal e he)))
  /-- The unit is vector spaces. -/
  exists_unit (x : P.cat 0 0 0) : ∃ f : P.cat 1 0 1,
    (P.restrB 1 0 (SimplexCategory.δ 1)).obj f = (P.restrGamma unitMap 0 0).obj x ∧
      (P.restrB 1 0 (SimplexCategory.δ 0)).obj f = obj (BrTensCat.vect k).toTensCat
  /-- The pair of a product of tensor categories. -/
  objProd {C C' Q : TensCat k} : TensCat.Product C C' Q → P.cat 2 0 0
  objProd_faces {C C' Q : TensCat k} (T : TensCat.Product C C' Q) :
    (P.restrGamma fstMap 0 0).obj (objProd T) = obj C ∧
      (P.restrGamma sndMap 0 0).obj (objProd T) = obj C' ∧
      (P.restrGamma mulMap 0 0).obj (objProd T) = obj Q
  /-- Exchanging the points exchanges the factors of a product. -/
  objProd_swap {C C' Q : TensCat k} (T : TensCat.Product C C' Q) :
    (P.restrGamma swapPoints 0 0).obj (objProd T) = objProd (productFlip T)
  /-- The pair of a product of bimodule categories. -/
  bimoduleProd {C C' Q D D' Q' : TensCat k} {TC : TensCat.Product C C' Q}
    {TD : TensCat.Product D D' Q'} {M : BimodCatB C D} {M' : BimodCatB C' D'}
    {R : BimodCatB Q Q'} : BimodCatB.ExternalProduct M M' TC TD R → P.cat 2 1 0
  bimoduleProd_faces {C C' Q D D' Q' : TensCat k} {TC : TensCat.Product C C' Q}
    {TD : TensCat.Product D D' Q'} {M : BimodCatB C D} {M' : BimodCatB C' D'}
    {R : BimodCatB Q Q'} (X : BimodCatB.ExternalProduct M M' TC TD R) :
    (P.restrGamma fstMap 1 0).obj (bimoduleProd X) = bimodule M ∧
      (P.restrGamma sndMap 1 0).obj (bimoduleProd X) = bimodule M' ∧
      (P.restrGamma mulMap 1 0).obj (bimoduleProd X) = bimodule R ∧
      (P.restrA 2 (SimplexCategory.δ 1) 0).obj (bimoduleProd X) = objProd TC ∧
      (P.restrA 2 (SimplexCategory.δ 0) 0).obj (bimoduleProd X) = objProd TD
  /-- The pair of a product of bimodule functors. -/
  functorProd {C C' Q D D' Q' : TensCat k} {TC : TensCat.Product C C' Q}
    {TD : TensCat.Product D D' Q'} {M N : BimodCatB C D} {M' N' : BimodCatB C' D'}
    {R S : BimodCatB Q Q'} {X : BimodCatB.ExternalProduct M M' TC TD R}
    {Y : BimodCatB.ExternalProduct N N' TC TD S} {F : M ⟶ N} {F' : M' ⟶ N'} {H : R ⟶ S}
    (e : BimodCatB.ProductComparison X Y F F' H) :
    BimodCatB.IsProductVia X Y F F' H e → P.cat 2 1 1
  functorProd_faces {C C' Q D D' Q' : TensCat k} {TC : TensCat.Product C C' Q}
    {TD : TensCat.Product D D' Q'} {M N : BimodCatB C D} {M' N' : BimodCatB C' D'}
    {R S : BimodCatB Q Q'} {X : BimodCatB.ExternalProduct M M' TC TD R}
    {Y : BimodCatB.ExternalProduct N N' TC TD S} {F : M ⟶ N} {F' : M' ⟶ N'} {H : R ⟶ S}
    (e : BimodCatB.ProductComparison X Y F F' H)
    (he : BimodCatB.IsProductVia X Y F F' H e) :
    (P.restrGamma fstMap 1 1).obj (functorProd e he) = (functor M N).obj F ∧
      (P.restrGamma sndMap 1 1).obj (functorProd e he) = (functor M' N').obj F' ∧
      (P.restrGamma mulMap 1 1).obj (functorProd e he) = (functor R S).obj H ∧
      (P.restrB 2 1 (SimplexCategory.δ 1)).obj (functorProd e he) = bimoduleProd X ∧
      (P.restrB 2 1 (SimplexCategory.δ 0)).obj (functorProd e he) = bimoduleProd Y ∧
      (P.restrA 2 (SimplexCategory.δ 1) 1).obj (functorProd e he) =
        (P.restrB 2 0 (SimplexCategory.σ 0)).obj (objProd TC) ∧
      (P.restrA 2 (SimplexCategory.δ 0) 1).obj (functorProd e he) =
        (P.restrB 2 0 (SimplexCategory.σ 0)).obj (objProd TD)
  /-- Products of transformations. -/
  exists_prod_hom {C C' Q D D' Q' : TensCat k} {TC : TensCat.Product C C' Q}
    {TD : TensCat.Product D D' Q'} {M N : BimodCatB C D} {M' N' : BimodCatB C' D'}
    {R S : BimodCatB Q Q'} {X : BimodCatB.ExternalProduct M M' TC TD R}
    {Y : BimodCatB.ExternalProduct N N' TC TD S} {F G : M ⟶ N} {F' G' : M' ⟶ N'}
    {H K : R ⟶ S} (e : BimodCatB.ProductComparison X Y F F' H)
    (e' : BimodCatB.ProductComparison X Y G G' K) (η : F ⟶ G) (η' : F' ⟶ G') (ζ : H ⟶ K)
    (h : BimodCatB.IsProductTransformation X Y e e' η η' ζ) :
    ∃ v : functorProd e h.1 ⟶ functorProd e' h.2.1,
      HEq ((P.restrGamma fstMap 1 1).map v) ((functor M N).map η) ∧
        HEq ((P.restrGamma sndMap 1 1).map v) ((functor M' N').map η') ∧
        HEq ((P.restrGamma mulMap 1 1).map v) ((functor R S).map ζ) ∧
        ∀ i : Fin 2,
          HEq ((P.restrA 2 (SimplexCategory.δ i) 1).map v)
            (𝟙 ((P.restrA 2 (SimplexCategory.δ i) 1).obj (functorProd e h.1))) ∧
          HEq ((P.restrB 2 1 (SimplexCategory.δ i)).map v)
            (𝟙 ((P.restrB 2 1 (SimplexCategory.δ i)).obj (functorProd e h.1)))

end BraidedDualizability.TensModel

end

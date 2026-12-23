import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedCells
import Canon.PrTensor.Presentation
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Diagram

/-!
# Strict cells of braided tensor categories in a diagram of 4-uple spaces

Cells of a sub-4-category as points of the strict iterated spaces of morphisms of a diagram of
4-uple simplicial spaces over finite pointed sets, with composites and products that have exactly
the prescribed faces. From these the labels of a presentation are read in a completion.

* `BraidedDualizability.BrTensModel.StrictCells4`: the cells;
* `StrictCells4.IsExhaustive`: they reach every component;
* `StrictCells4.Composites`, `StrictCells4.Products`: composites and products.
-/

universe u

noncomputable section

open CategoryTheory Limits Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace PrTensor

variable {k : Type u} [Field k]

/-- Cells of a sub-4-category of `BrTens` in a diagram of 4-uple simplicial spaces, with the ends
of each cell the cells of its source and target. -/
structure StrictCells4 (S : SubBrTens k) (X : GammaSpace.{u + 1} 4) where
  /-- The object of a braided tensor category. -/
  obj : S.Obj → (X.level 1).Object
  /-- The 1-morphism of a central algebra. -/
  one {A B : S.Obj} : S.One A B → (Hom (obj A) (obj B)).Object
  /-- The 2-morphism of a centered bimodule category. -/
  two {A B : S.Obj} {C D : S.One A B} : S.Two C D → (Hom (one C) (one D)).Object
  /-- The 3-morphism of a centered bimodule functor. -/
  three {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} :
    S.Three M N → (Hom (two M) (two N)).Object
  /-- The 4-morphism of a bimodule transformation. -/
  four {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} {F F' : S.Three M N} :
    (F.1 ⟶ F'.1) → (Hom (three F) (three F')).Object

variable {S : SubBrTens k} {X : GammaSpace.{u + 1} 4} (K : StrictCells4 S X)

/-- The cells reach every component of the spaces of objects, 1-, 2- and 3-morphisms, and
transformations correspond to the components of 4-morphisms, which are contractible. -/
structure StrictCells4.IsExhaustive : Prop where
  /-- Braided tensor categories reach every component of objects. -/
  obj_surjective : Function.Surjective fun A ↦ SSet.π₀.mk (K.obj A)
  /-- Central algebras reach every component of 1-morphisms. -/
  one_surjective (A B : S.Obj) : Function.Surjective fun C : S.One A B ↦ SSet.π₀.mk (K.one C)
  /-- Centered bimodule categories reach every component of 2-morphisms. -/
  two_surjective {A B : S.Obj} (C D : S.One A B) :
    Function.Surjective fun M : S.Two C D ↦ SSet.π₀.mk (K.two M)
  /-- Functors reach every component of 3-morphisms. -/
  three_surjective {A B : S.Obj} {C D : S.One A B} (M N : S.Two C D) :
    Function.Surjective fun F : S.Three M N ↦ SSet.π₀.mk (K.three F)
  /-- Transformations correspond to the components of 4-morphisms. -/
  four_bijective {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} (F F' : S.Three M N) :
    Function.Bijective fun η : F.1 ⟶ F'.1 ↦ SSet.π₀.mk (K.four η)
  /-- The component of the 4-morphism of a transformation is contractible. -/
  isWeakEquivalence_component {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D}
    {F F' : S.Three M N} (η : F.1 ⟶ F'.1) : Canon.IsWeakEquivalence
      (terminal.from (componentsSubcomplex _ {SSet.π₀.mk (K.four η)} : SSet))

namespace StrictCells4.Composites

/-! The laws of the structure below. -/

variable (oneComp : ∀ {A B E : S.Obj} {C : S.One A B} {D : S.One B E} {CD : S.One A E},
    CentralAlg.Composite C.1 D.1 CD.1 → (X.level 1).Simplices 2)
  (twoHComp : ∀ {A B E : S.Obj} {C₁ D₁ : S.One A B} {C₂ D₂ : S.One B E} {CC DD : S.One A E}
    {cC : CentralAlg.Composite C₁.1 C₂.1 CC.1} {cD : CentralAlg.Composite D₁.1 D₂.1 DD.1}
    {M : S.Two C₁ D₁} {N : S.Two C₂ D₂} {Q : S.Two CC DD},
    CenteredBimod.HComposite M.1 N.1 cC cD Q.1 → (Hom (oneComp cC) (oneComp cD)).Object)
  (twoComp : ∀ {A B : S.Obj} {C D E : S.One A B} {M : S.Two C D} {N : S.Two D E} {Q : S.Two C E},
    CenteredBimod.Composite M.1 N.1 Q.1 → (Hom (K.obj A) (K.obj B)).Simplices 2)
  (threeCompose : ∀ {A B : S.Obj} {C D : S.One A B} {M N Q : S.Two C D},
    S.Three M N → S.Three N Q → (Hom (K.one C) (K.one D)).Simplices 2)

/-- Every two composable transformations have a triangle exhibiting their composite. -/
def HasFourComp : Prop :=
  ∀ {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} {F F' F'' : S.Three M N}
    (η : F.1 ⟶ F'.1) (θ : F'.1 ⟶ F''.1),
    ∃ σ, IsComposite (K.four η) (K.four θ) (K.four (η ≫ θ)) σ

/-- The triangles of composites of central algebras have the algebras as faces. -/
def IsOneComp : Prop :=
  ∀ {A B E : S.Obj} {C : S.One A B} {D : S.One B E} {CD : S.One A E}
    (c : CentralAlg.Composite C.1 D.1 CD.1),
    IsComposite (K.one C) (K.one D) (K.one CD) (oneComp c)

/-- The prisms of composites along an object have the bimodule categories as faces. -/
def IsTwoHComp : Prop :=
  ∀ {A B E : S.Obj} {C₁ D₁ : S.One A B} {C₂ D₂ : S.One B E} {CC DD : S.One A E}
    {cC : CentralAlg.Composite C₁.1 C₂.1 CC.1} {cD : CentralAlg.Composite D₁.1 D₂.1 DD.1}
    {M : S.Two C₁ D₁} {N : S.Two C₂ D₂} {Q : S.Two CC DD}
    (c : CenteredBimod.HComposite M.1 N.1 cC cD Q.1),
    mapCell₁ (faceMap _ 2) (twoHComp c).1 = cell (K.two M) ∧
      mapCell₁ (faceMap _ 0) (twoHComp c).1 = cell (K.two N) ∧
      mapCell₁ (faceMap _ 1) (twoHComp c).1 = cell (K.two Q)

/-- Diagrams induced on composites along an object have prisms of 3- and 4-morphisms. -/
def HasThreeHComp : Prop :=
  ∀ {A B E : S.Obj} {C₁ D₁ : S.One A B} {C₂ D₂ : S.One B E} {CC DD : S.One A E}
    {cC : CentralAlg.Composite C₁.1 C₂.1 CC.1} {cD : CentralAlg.Composite D₁.1 D₂.1 DD.1}
    {M M' : S.Two C₁ D₁} {N N' : S.Two C₂ D₂} {Q Q' : S.Two CC DD}
    {c : CenteredBimod.HComposite M.1 N.1 cC cD Q.1}
    {c' : CenteredBimod.HComposite M'.1 N'.1 cC cD Q'.1} {J : Type (u + 1)}
    [Category.{u + 1} J] {Φ₁ : J ⥤ (M.1 ⟶ M'.1)} {Φ₂ : J ⥤ (N.1 ⟶ N'.1)}
    {Φ₃ : J ⥤ (Q.1 ⟶ Q'.1)} (h₁ : ∀ j, S.three (Φ₁.obj j)) (h₂ : ∀ j, S.three (Φ₂.obj j))
    (h₃ : ∀ j, S.three (Φ₃.obj j)), CenteredBimod.IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃ →
    ∃ x : J → (Hom (twoHComp c) (twoHComp c')).Object,
      (∀ j, mapCell₂ (faceMap _ 2) (cell (x j)) = cell₃ (K.three ⟨Φ₁.obj j, h₁ j⟩) ∧
        mapCell₂ (faceMap _ 0) (cell (x j)) = cell₃ (K.three ⟨Φ₂.obj j, h₂ j⟩) ∧
        mapCell₂ (faceMap _ 1) (cell (x j)) = cell₃ (K.three ⟨Φ₃.obj j, h₃ j⟩)) ∧
      ∀ {i j : J} (s : i ⟶ j), ∃ ω : (Hom (x i) (x j)).Object,
        mapCell₃ (faceMap _ 2) (cell₃ ω) =
            cell₄ (K.four (F := ⟨Φ₁.obj i, h₁ i⟩) (F' := ⟨Φ₁.obj j, h₁ j⟩) (Φ₁.map s)) ∧
          mapCell₃ (faceMap _ 0) (cell₃ ω) =
            cell₄ (K.four (F := ⟨Φ₂.obj i, h₂ i⟩) (F' := ⟨Φ₂.obj j, h₂ j⟩) (Φ₂.map s)) ∧
          mapCell₃ (faceMap _ 1) (cell₃ ω) =
            cell₄ (K.four (F := ⟨Φ₃.obj i, h₃ i⟩) (F' := ⟨Φ₃.obj j, h₃ j⟩) (Φ₃.map s))

/-- The triangles of composites along a 1-morphism have the bimodule categories as faces. -/
def IsTwoComp : Prop :=
  ∀ {A B : S.Obj} {C D E : S.One A B} {M : S.Two C D} {N : S.Two D E}
    {Q : S.Two C E} (c : CenteredBimod.Composite M.1 N.1 Q.1),
    IsComposite (K.two M) (K.two N) (K.two Q) (twoComp c)

/-- Diagrams induced on composites along a 1-morphism have prisms of 3- and 4-morphisms. -/
def HasThreeComp : Prop :=
  ∀ {A B : S.Obj} {C D E : S.One A B} {M M' : S.Two C D} {N N' : S.Two D E}
    {Q Q' : S.Two C E} {c : CenteredBimod.Composite M.1 N.1 Q.1}
    {c' : CenteredBimod.Composite M'.1 N'.1 Q'.1} {J : Type (u + 1)} [Category.{u + 1} J]
    {Φ₁ : J ⥤ (M.1 ⟶ M'.1)} {Φ₂ : J ⥤ (N.1 ⟶ N'.1)} {Φ₃ : J ⥤ (Q.1 ⟶ Q'.1)}
    (h₁ : ∀ j, S.three (Φ₁.obj j)) (h₂ : ∀ j, S.three (Φ₂.obj j))
    (h₃ : ∀ j, S.three (Φ₃.obj j)),
    BimodCatB.IsInducedDiagram c.toComposite c'.toComposite
      (Φ₁ ⋙ CenteredBimod.toHomFunctor M.1 M'.1) (Φ₂ ⋙ CenteredBimod.toHomFunctor N.1 N'.1)
      (Φ₃ ⋙ CenteredBimod.toHomFunctor Q.1 Q'.1) →
    ∃ x : J → (Hom (twoComp c) (twoComp c')).Object,
      (∀ j, mapCell₁ (faceMap _ 2) (x j).1 = cell (K.three ⟨Φ₁.obj j, h₁ j⟩) ∧
        mapCell₁ (faceMap _ 0) (x j).1 = cell (K.three ⟨Φ₂.obj j, h₂ j⟩) ∧
        mapCell₁ (faceMap _ 1) (x j).1 = cell (K.three ⟨Φ₃.obj j, h₃ j⟩)) ∧
      ∀ {i j : J} (s : i ⟶ j), ∃ ω : (Hom (x i) (x j)).Object,
        mapCell₂ (faceMap _ 2) (cell ω) =
            cell₃ (K.four (F := ⟨Φ₁.obj i, h₁ i⟩) (F' := ⟨Φ₁.obj j, h₁ j⟩) (Φ₁.map s)) ∧
          mapCell₂ (faceMap _ 0) (cell ω) =
            cell₃ (K.four (F := ⟨Φ₂.obj i, h₂ i⟩) (F' := ⟨Φ₂.obj j, h₂ j⟩) (Φ₂.map s)) ∧
          mapCell₂ (faceMap _ 1) (cell ω) =
            cell₃ (K.four (F := ⟨Φ₃.obj i, h₃ i⟩) (F' := ⟨Φ₃.obj j, h₃ j⟩) (Φ₃.map s))

/-- The triangles of composites of functors have the functors as faces. -/
def IsThreeCompose : Prop :=
  ∀ {A B : S.Obj} {C D : S.One A B} {M N Q : S.Two C D}
    (F : S.Three M N) (F' : S.Three N Q),
    IsComposite (K.three F) (K.three F') (K.three ⟨F.1 ≫ F'.1, S.three_comp F.2 F'.2⟩)
      (threeCompose F F')

/-- Transformations compose horizontally along a 2-morphism. -/
def HasWhisker : Prop :=
  ∀ {A B : S.Obj} {C D : S.One A B} {M N Q : S.Two C D} {F F₁ : S.Three M N}
    {F' F'₁ : S.Three N Q} (η : F.1 ⟶ F₁.1) (θ : F'.1 ⟶ F'₁.1),
    ∃ ω : (Hom (threeCompose F F') (threeCompose F₁ F'₁)).Object,
      mapCell₁ (faceMap _ 2) ω.1 = cell (K.four η) ∧
        mapCell₁ (faceMap _ 0) ω.1 = cell (K.four θ) ∧
        mapCell₁ (faceMap _ 1) ω.1 =
          cell (K.four (F := ⟨F.1 ≫ F'.1, S.three_comp F.2 F'.2⟩)
            (F' := ⟨F₁.1 ≫ F'₁.1, S.three_comp F₁.2 F'₁.2⟩)
            (Bicategory.whiskerRight η F'.1 ≫ Bicategory.whiskerLeft F₁.1 θ))

end StrictCells4.Composites

set_option genInjectivity false in
/-- Composites of cells, with exact faces. -/
structure StrictCells4.Composites where
  /-- The identity transformation is sent to the identity 4-morphism. -/
  identity_three {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} (F : S.Three M N) :
    MultiSimplicialSpace.identity (K.three F) = K.four (𝟙 F.1)
  /-- A triangle exhibits the composite of two transformations. -/
  exists_fourComp : StrictCells4.Composites.HasFourComp K
  /-- The triangle of a composite of central algebras. -/
  oneComp {A B E : S.Obj} {C : S.One A B} {D : S.One B E} {CD : S.One A E} :
    CentralAlg.Composite C.1 D.1 CD.1 → (X.level 1).Simplices 2
  /-- Its faces are the algebras. -/
  isComposite_oneComp : StrictCells4.Composites.IsOneComp K oneComp
  /-- The prism of a composite of centered bimodule categories along an object. -/
  twoHComp {A B E : S.Obj} {C₁ D₁ : S.One A B} {C₂ D₂ : S.One B E} {CC DD : S.One A E}
    {cC : CentralAlg.Composite C₁.1 C₂.1 CC.1} {cD : CentralAlg.Composite D₁.1 D₂.1 DD.1}
    {M : S.Two C₁ D₁} {N : S.Two C₂ D₂} {Q : S.Two CC DD} :
    CenteredBimod.HComposite M.1 N.1 cC cD Q.1 → (Hom (oneComp cC) (oneComp cD)).Object
  /-- Its faces are the bimodule categories. -/
  faces_twoHComp : StrictCells4.Composites.IsTwoHComp K oneComp twoHComp
  /-- Diagrams induced on composites along an object give prisms of 3- and 4-morphisms. -/
  exists_threeHComp : StrictCells4.Composites.HasThreeHComp K oneComp twoHComp
  /-- The triangle of a composite of centered bimodule categories along a 1-morphism. -/
  twoComp {A B : S.Obj} {C D E : S.One A B} {M : S.Two C D} {N : S.Two D E} {Q : S.Two C E} :
    CenteredBimod.Composite M.1 N.1 Q.1 → (Hom (K.obj A) (K.obj B)).Simplices 2
  /-- Its faces are the bimodule categories. -/
  isComposite_twoComp : StrictCells4.Composites.IsTwoComp K twoComp
  /-- Diagrams induced on composites along a 1-morphism give prisms of 3- and 4-morphisms. -/
  exists_threeComp : StrictCells4.Composites.HasThreeComp K twoComp
  /-- The triangle of the composite of two functors. -/
  threeCompose {A B : S.Obj} {C D : S.One A B} {M N Q : S.Two C D} :
    S.Three M N → S.Three N Q → (Hom (K.one C) (K.one D)).Simplices 2
  /-- Its faces are the functors. -/
  isComposite_threeCompose : StrictCells4.Composites.IsThreeCompose K threeCompose
  /-- Transformations compose horizontally along a 2-morphism. -/
  exists_whisker : StrictCells4.Composites.HasWhisker K threeCompose

namespace StrictCells4.Products

/-! The laws of the structure below. -/

variable (objProd : ∀ {A A' AA : S.Obj}, BrTensCat.Product A.1 A'.1 AA.1 → (X.level 2).Object)
  (oneProd : ∀ {A B A' B' AA BB : S.Obj} {C : S.One A B} {C' : S.One A' B'} {CC : S.One AA BB}
    {PA : BrTensCat.Product A.1 A'.1 AA.1} {PB : BrTensCat.Product B.1 B'.1 BB.1},
    CentralAlg.Product C.1 C'.1 PA PB CC.1 → (Hom (objProd PA) (objProd PB)).Object)
  (twoProd : ∀ {A B A' B' AA BB : S.Obj} {C D : S.One A B} {C' D' : S.One A' B'}
    {CC DD : S.One AA BB} {PA : BrTensCat.Product A.1 A'.1 AA.1}
    {PB : BrTensCat.Product B.1 B'.1 BB.1} {PC : CentralAlg.Product C.1 C'.1 PA PB CC.1}
    {PD : CentralAlg.Product D.1 D'.1 PA PB DD.1} {M : S.Two C D} {M' : S.Two C' D'}
    {Q : S.Two CC DD},
    CenteredBimod.Product M.1 M'.1 PC PD Q.1 → (Hom (oneProd PC) (oneProd PD)).Object)
  (threeProd : ∀ {A B A' B' AA BB : S.Obj} {C D : S.One A B} {C' D' : S.One A' B'}
    {CC DD : S.One AA BB} {PA : BrTensCat.Product A.1 A'.1 AA.1}
    {PB : BrTensCat.Product B.1 B'.1 BB.1} {PC : CentralAlg.Product C.1 C'.1 PA PB CC.1}
    {PD : CentralAlg.Product D.1 D'.1 PA PB DD.1} {M N : S.Two C D} {M' N' : S.Two C' D'}
    {Q R : S.Two CC DD} {E : CenteredBimod.Product M.1 M'.1 PC PD Q.1}
    {E' : CenteredBimod.Product N.1 N'.1 PC PD R.1} {F : S.Three M N} {F' : S.Three M' N'}
    {H : S.Three Q R}
    (e : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct F.1.toHom
      F'.1.toHom H.1.toHom),
    BimodCatB.IsProductVia E.toExternalProduct E'.toExternalProduct F.1.toHom F'.1.toHom
      H.1.toHom e → (Hom (twoProd E) (twoProd E')).Object)

/-- The pairs of products of categories have the two factors and the product as components. -/
def IsObjProd : Prop :=
  ∀ {A A' AA : S.Obj} (T : BrTensCat.Product A.1 A'.1 AA.1),
    Object.map X.pairFst (objProd T) = K.obj A ∧ Object.map X.pairSnd (objProd T) = K.obj A' ∧
      Object.map X.pairMul (objProd T) = K.obj AA

/-- The pairs of products of central algebras have the two factors and the product as
components. -/
def IsOneProd : Prop :=
  ∀ {A B A' B' AA BB : S.Obj} {C : S.One A B} {C' : S.One A' B'} {CC : S.One AA BB}
    {PA : BrTensCat.Product A.1 A'.1 AA.1} {PB : BrTensCat.Product B.1 B'.1 BB.1}
    (PC : CentralAlg.Product C.1 C'.1 PA PB CC.1),
    mapCell₁ X.pairFst (oneProd PC).1 = (K.one C).1 ∧
      mapCell₁ X.pairSnd (oneProd PC).1 = (K.one C').1 ∧
      mapCell₁ X.pairMul (oneProd PC).1 = (K.one CC).1

/-- A product and the exchange of a second one that differ by the exchange of the factors are
joined by an edge of regular algebras. -/
def HasFlip : Prop :=
  ∀ {A B AB : S.Obj} {P : BrTensCat.Product A.1 B.1 AB.1}
    {P' : BrTensCat.Product B.1 A.1 AB.1},
    BrTensPresentation.IsFlip P.functor P'.functor →
    ∃ v : (Hom (Object.map (X.levelMap GridDiagram.swapMap) (objProd P)) (objProd P')).Object,
      mapCell₁ X.pairFst v.1 = (K.one ⟨CentralAlg.regular B.1, S.one_regular B.2⟩).1 ∧
        mapCell₁ X.pairSnd v.1 = (K.one ⟨CentralAlg.regular A.1, S.one_regular A.2⟩).1 ∧
        mapCell₁ X.pairMul v.1 = (K.one ⟨CentralAlg.regular AB.1, S.one_regular AB.2⟩).1

/-- The pairs of products of bimodule categories have the two factors and the product as
components. -/
def IsTwoProd : Prop :=
  ∀ {A B A' B' AA BB : S.Obj} {C D : S.One A B} {C' D' : S.One A' B'}
    {CC DD : S.One AA BB} {PA : BrTensCat.Product A.1 A'.1 AA.1}
    {PB : BrTensCat.Product B.1 B'.1 BB.1} {PC : CentralAlg.Product C.1 C'.1 PA PB CC.1}
    {PD : CentralAlg.Product D.1 D'.1 PA PB DD.1} {M : S.Two C D} {M' : S.Two C' D'}
    {Q : S.Two CC DD} (E : CenteredBimod.Product M.1 M'.1 PC PD Q.1),
    mapCell₂ X.pairFst (cell (twoProd E)) = cell (K.two M) ∧
      mapCell₂ X.pairSnd (cell (twoProd E)) = cell (K.two M') ∧
      mapCell₂ X.pairMul (cell (twoProd E)) = cell (K.two Q)

/-- The pairs of products of functors have the two factors and the product as components. -/
def IsThreeProd : Prop :=
  ∀ {A B A' B' AA BB : S.Obj} {C D : S.One A B} {C' D' : S.One A' B'}
    {CC DD : S.One AA BB} {PA : BrTensCat.Product A.1 A'.1 AA.1}
    {PB : BrTensCat.Product B.1 B'.1 BB.1} {PC : CentralAlg.Product C.1 C'.1 PA PB CC.1}
    {PD : CentralAlg.Product D.1 D'.1 PA PB DD.1} {M N : S.Two C D} {M' N' : S.Two C' D'}
    {Q R : S.Two CC DD} {E : CenteredBimod.Product M.1 M'.1 PC PD Q.1}
    {E' : CenteredBimod.Product N.1 N'.1 PC PD R.1} {F : S.Three M N} {F' : S.Three M' N'}
    {H : S.Three Q R}
    (e : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct F.1.toHom
      F'.1.toHom H.1.toHom)
    (he : BimodCatB.IsProductVia E.toExternalProduct E'.toExternalProduct F.1.toHom F'.1.toHom
      H.1.toHom e),
    mapCell₃ X.pairFst (cell₃ (threeProd e he)) = cell₃ (K.three F) ∧
      mapCell₃ X.pairSnd (cell₃ (threeProd e he)) = cell₃ (K.three F') ∧
      mapCell₃ X.pairMul (cell₃ (threeProd e he)) = cell₃ (K.three H)

/-- A product of transformations gives a morphism of pairs over the three transformations. -/
def HasFourProd : Prop :=
  ∀ {A B A' B' AA BB : S.Obj} {C D : S.One A B} {C' D' : S.One A' B'}
    {CC DD : S.One AA BB} {PA : BrTensCat.Product A.1 A'.1 AA.1}
    {PB : BrTensCat.Product B.1 B'.1 BB.1} {PC : CentralAlg.Product C.1 C'.1 PA PB CC.1}
    {PD : CentralAlg.Product D.1 D'.1 PA PB DD.1} {M N : S.Two C D} {M' N' : S.Two C' D'}
    {Q R : S.Two CC DD} {E : CenteredBimod.Product M.1 M'.1 PC PD Q.1}
    {E' : CenteredBimod.Product N.1 N'.1 PC PD R.1} {F F₁ : S.Three M N}
    {F' F'₁ : S.Three M' N'} {H H₁ : S.Three Q R}
    (e : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct F.1.toHom
      F'.1.toHom H.1.toHom)
    (e₁ : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct F₁.1.toHom
      F'₁.1.toHom H₁.1.toHom)
    (η : F.1 ⟶ F₁.1) (η' : F'.1 ⟶ F'₁.1) (ζ : H.1 ⟶ H₁.1)
    (hζ : BimodCatB.IsProductTransformation E.toExternalProduct E'.toExternalProduct
      (F := F.1.toHom) (F' := F₁.1.toHom) (G := F'.1.toHom) (G' := F'₁.1.toHom)
      (H := H.1.toHom) (H' := H₁.1.toHom) e e₁ η η' ζ),
    ∃ ω : (Hom (threeProd e hζ.1) (threeProd e₁ hζ.2.1)).Object,
      mapCell₄ X.pairFst (cell₄ ω) = cell₄ (K.four η) ∧
        mapCell₄ X.pairSnd (cell₄ ω) = cell₄ (K.four η') ∧
        mapCell₄ X.pairMul (cell₄ ω) = cell₄ (K.four ζ)

end StrictCells4.Products

set_option genInjectivity false in
/-- Products of cells over two points, with exact faces. -/
structure StrictCells4.Products where
  /-- The pair of a product of braided tensor categories. -/
  objProd {A A' AA : S.Obj} : BrTensCat.Product A.1 A'.1 AA.1 → (X.level 2).Object
  /-- Its components and product. -/
  faces_objProd : StrictCells4.Products.IsObjProd K objProd
  /-- The pair of a product of central algebras. -/
  oneProd {A B A' B' AA BB : S.Obj} {C : S.One A B} {C' : S.One A' B'} {CC : S.One AA BB}
    {PA : BrTensCat.Product A.1 A'.1 AA.1} {PB : BrTensCat.Product B.1 B'.1 BB.1} :
    CentralAlg.Product C.1 C'.1 PA PB CC.1 → (Hom (objProd PA) (objProd PB)).Object
  /-- Its components and product. -/
  faces_oneProd : StrictCells4.Products.IsOneProd K objProd oneProd
  /-- A product and the exchange of a second one that differ by the exchange of the factors are
  joined by an edge of regular algebras. -/
  exists_flip : StrictCells4.Products.HasFlip K objProd
  /-- The pair of a product of centered bimodule categories. -/
  twoProd {A B A' B' AA BB : S.Obj} {C D : S.One A B} {C' D' : S.One A' B'}
    {CC DD : S.One AA BB} {PA : BrTensCat.Product A.1 A'.1 AA.1}
    {PB : BrTensCat.Product B.1 B'.1 BB.1} {PC : CentralAlg.Product C.1 C'.1 PA PB CC.1}
    {PD : CentralAlg.Product D.1 D'.1 PA PB DD.1} {M : S.Two C D} {M' : S.Two C' D'}
    {Q : S.Two CC DD} :
    CenteredBimod.Product M.1 M'.1 PC PD Q.1 → (Hom (oneProd PC) (oneProd PD)).Object
  /-- Its components and product. -/
  faces_twoProd : StrictCells4.Products.IsTwoProd K objProd oneProd twoProd
  /-- The pair of a product of functors. -/
  threeProd {A B A' B' AA BB : S.Obj} {C D : S.One A B} {C' D' : S.One A' B'}
    {CC DD : S.One AA BB} {PA : BrTensCat.Product A.1 A'.1 AA.1}
    {PB : BrTensCat.Product B.1 B'.1 BB.1} {PC : CentralAlg.Product C.1 C'.1 PA PB CC.1}
    {PD : CentralAlg.Product D.1 D'.1 PA PB DD.1} {M N : S.Two C D} {M' N' : S.Two C' D'}
    {Q R : S.Two CC DD} {E : CenteredBimod.Product M.1 M'.1 PC PD Q.1}
    {E' : CenteredBimod.Product N.1 N'.1 PC PD R.1} {F : S.Three M N} {F' : S.Three M' N'}
    {H : S.Three Q R}
    (e : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct F.1.toHom
      F'.1.toHom H.1.toHom) :
    BimodCatB.IsProductVia E.toExternalProduct E'.toExternalProduct F.1.toHom F'.1.toHom
      H.1.toHom e → (Hom (twoProd E) (twoProd E')).Object
  /-- Its components and product. -/
  faces_threeProd : StrictCells4.Products.IsThreeProd K objProd oneProd twoProd threeProd
  /-- A product of transformations gives a morphism of pairs over the three transformations. -/
  exists_fourProd : StrictCells4.Products.HasFourProd K objProd oneProd twoProd threeProd

end BraidedDualizability.BrTensModel

end

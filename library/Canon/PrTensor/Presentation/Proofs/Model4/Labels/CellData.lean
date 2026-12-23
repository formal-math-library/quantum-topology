import Canon.PrTensor.Presentation
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Diagram

/-!
# Cells of braided tensor categories in a diagram of categories of strings

The interface between the algebra of the model of `BrTens` and its homotopical part, stated in a
diagram of categories of strings alone. The cells of a sub-4-category are objects and, in the top
dimension, morphisms of its categories; composites and products are objects over longer simplices
and over two points. All faces are equalities.

* `BraidedDualizability.BrTensModel.CellLabels4`: the cells;
* `CellLabels4.IsExhaustive`: they reach all cells, up to equivalence;
* `CellLabels4.Composites`, `CellLabels4.Products`: composites, products and unit;
* `BraidedDualizability.BrTensModel.CellData4`: the input of labels.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open PrTensor GridDiagram

variable {k : Type u} [Field k]

/-- Cells of a sub-4-category of `BrTens` in a diagram of categories of strings. An
`X`-`Y`-algebra lies on the edge from `X` to `Y` of the first direction, a bimodule category
between two algebras on the square between them in the second, a functor on a string of length
one and a transformation is a morphism of such strings. -/
structure CellLabels4 (S : SubBrTens k) (G : GridDiagram.{u + 1}) where
  /-- The grid on a point of a braided tensor category. -/
  obj : S.Obj → G.cat 1 0 0 0
  /-- The grid on an edge of a central algebra. -/
  one {X Y : S.Obj} : S.One X Y → G.cat 1 1 0 0
  one_faces {X Y : S.Obj} (C : S.One X Y) :
    (G.restrP 1 (SimplexCategory.δ 1) 0 0).obj (one C) = obj X ∧
      (G.restrP 1 (SimplexCategory.δ 0) 0 0).obj (one C) = obj Y
  /-- The grid on a square of a centered bimodule category. -/
  two {X Y : S.Obj} {C D : S.One X Y} : S.Two C D → G.cat 1 1 1 0
  two_faces {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D) :
    (G.restrQ 1 1 (SimplexCategory.δ 1) 0).obj (two M) = one C ∧
      (G.restrQ 1 1 (SimplexCategory.δ 0) 0).obj (two M) = one D ∧
      (G.restrP 1 (SimplexCategory.δ 1) 1 0).obj (two M) =
        (G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (obj X) ∧
      (G.restrP 1 (SimplexCategory.δ 0) 1 0).obj (two M) =
        (G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (obj Y)
  /-- The string of length one of a centered bimodule functor. -/
  three {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} : S.Three M N → G.cat 1 1 1 1
  three_faces {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (F : S.Three M N) :
    (G.restrS 1 1 1 (SimplexCategory.δ 1)).obj (three F) = two M ∧
      (G.restrS 1 1 1 (SimplexCategory.δ 0)).obj (three F) = two N ∧
      (G.restrQ 1 1 (SimplexCategory.δ 1) 1).obj (three F) =
        (G.restrS 1 1 0 (SimplexCategory.σ 0)).obj (one C) ∧
      (G.restrQ 1 1 (SimplexCategory.δ 0) 1).obj (three F) =
        (G.restrS 1 1 0 (SimplexCategory.σ 0)).obj (one D) ∧
      (G.restrP 1 (SimplexCategory.δ 1) 1 1).obj (three F) =
        (G.restrS 1 0 1 (SimplexCategory.σ 0)).obj
          ((G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (obj X)) ∧
      (G.restrP 1 (SimplexCategory.δ 0) 1 1).obj (three F) =
        (G.restrS 1 0 1 (SimplexCategory.σ 0)).obj
          ((G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (obj Y))
  /-- The morphism of strings of a bimodule transformation. -/
  four {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {F F' : S.Three M N} :
    (F.1 ⟶ F'.1) → (three F ⟶ three F')
  four_id {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (F : S.Three M N) :
    four (𝟙 F.1) = 𝟙 (three F)
  four_comp {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {F F' F'' : S.Three M N}
    (η : F.1 ⟶ F'.1) (θ : F'.1 ⟶ F''.1) : four (η ≫ θ) = four η ≫ four θ
  four_fixesEnds {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {F F' : S.Three M N}
    (η : F.1 ⟶ F'.1) : FixesEnds (four η)

variable {S : SubBrTens k} {G : GridDiagram.{u + 1}} (L : CellLabels4 S G)

/-- The cells reach all cells with degenerate sides, up to equivalence, and are faithful on
transformations. -/
structure CellLabels4.IsExhaustive : Prop where
  /-- Up to equivalence, braided tensor categories are all the objects. -/
  exists_obj (x : G.cat 1 0 0 0) : ∃ (X : S.Obj) (f : G.cat 1 0 0 1),
    Universe.IsInvertibleString (G.column (Canon.SegalGamma.mk 1) (op ⦋0⦌) (op ⦋0⦌)) f ∧
      (G.restrS 1 0 0 (SimplexCategory.δ 1)).obj f = x ∧
      (G.restrS 1 0 0 (SimplexCategory.δ 0)).obj f = L.obj X
  /-- Up to equivalence, central algebras are all the edges between two objects. -/
  exists_one {X Y : S.Obj} (x : G.cat 1 1 0 0)
    (hl : (G.restrP 1 (SimplexCategory.δ 1) 0 0).obj x = L.obj X)
    (hr : (G.restrP 1 (SimplexCategory.δ 0) 0 0).obj x = L.obj Y) :
    ∃ (C : S.One X Y) (f : G.cat 1 1 0 1),
      Universe.IsInvertibleString (G.column (Canon.SegalGamma.mk 1) (op ⦋1⦌) (op ⦋0⦌)) f ∧
        (G.restrS 1 1 0 (SimplexCategory.δ 1)).obj f = x ∧
        (G.restrS 1 1 0 (SimplexCategory.δ 0)).obj f = L.one C ∧
        (G.restrP 1 (SimplexCategory.δ 1) 0 1).obj f =
          (G.restrS 1 0 0 (SimplexCategory.σ 0)).obj (L.obj X) ∧
        (G.restrP 1 (SimplexCategory.δ 0) 0 1).obj f =
          (G.restrS 1 0 0 (SimplexCategory.σ 0)).obj (L.obj Y)
  /-- Up to equivalence, centered bimodule categories are all the squares between two edges
  whose other two sides are degenerate. -/
  exists_two {X Y : S.Obj} {C D : S.One X Y} (x : G.cat 1 1 1 0)
    (hs : (G.restrQ 1 1 (SimplexCategory.δ 1) 0).obj x = L.one C)
    (ht : (G.restrQ 1 1 (SimplexCategory.δ 0) 0).obj x = L.one D)
    (hl : (G.restrP 1 (SimplexCategory.δ 1) 1 0).obj x =
      (G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (L.obj X))
    (hr : (G.restrP 1 (SimplexCategory.δ 0) 1 0).obj x =
      (G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (L.obj Y)) :
    ∃ (M : S.Two C D) (f : G.cat 1 1 1 1),
      Universe.IsInvertibleString (G.column (Canon.SegalGamma.mk 1) (op ⦋1⦌) (op ⦋1⦌)) f ∧
        (G.restrS 1 1 1 (SimplexCategory.δ 1)).obj f = x ∧
        (G.restrS 1 1 1 (SimplexCategory.δ 0)).obj f = L.two M ∧
        (G.restrQ 1 1 (SimplexCategory.δ 1) 1).obj f =
          (G.restrS 1 1 0 (SimplexCategory.σ 0)).obj (L.one C) ∧
        (G.restrQ 1 1 (SimplexCategory.δ 0) 1).obj f =
          (G.restrS 1 1 0 (SimplexCategory.σ 0)).obj (L.one D) ∧
        (G.restrP 1 (SimplexCategory.δ 1) 1 1).obj f =
          (G.restrS 1 0 1 (SimplexCategory.σ 0)).obj
            ((G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (L.obj X)) ∧
        (G.restrP 1 (SimplexCategory.δ 0) 1 1).obj f =
          (G.restrS 1 0 1 (SimplexCategory.σ 0)).obj
            ((G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (L.obj Y))
  /-- A string between two bimodule categories with degenerate sides is that of a functor. -/
  exists_three {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (x : G.cat 1 1 1 1)
    (h₁ : (G.restrS 1 1 1 (SimplexCategory.δ 1)).obj x = L.two M)
    (h₀ : (G.restrS 1 1 1 (SimplexCategory.δ 0)).obj x = L.two N)
    (hs : (G.restrQ 1 1 (SimplexCategory.δ 1) 1).obj x =
      (G.restrS 1 1 0 (SimplexCategory.σ 0)).obj (L.one C))
    (ht : (G.restrQ 1 1 (SimplexCategory.δ 0) 1).obj x =
      (G.restrS 1 1 0 (SimplexCategory.σ 0)).obj (L.one D))
    (hl : (G.restrP 1 (SimplexCategory.δ 1) 1 1).obj x =
      (G.restrS 1 0 1 (SimplexCategory.σ 0)).obj
        ((G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (L.obj X)))
    (hr : (G.restrP 1 (SimplexCategory.δ 0) 1 1).obj x =
      (G.restrS 1 0 1 (SimplexCategory.σ 0)).obj
        ((G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (L.obj Y))) :
    ∃ (F : S.Three M N) (e : x ≅ L.three F), FixesEnds e.hom
  /-- Transformations are the morphisms fixing the ends. -/
  four_bijective {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (F F' : S.Three M N) :
    Function.Bijective fun η : F.1 ⟶ F'.1 ↦
      (⟨L.four η, L.four_fixesEnds η⟩ : { v : L.three F ⟶ L.three F' // FixesEnds v })

set_option genInjectivity false in
/-- Composites of cells, with exact faces. -/
structure CellLabels4.Composites where
  /-- The triangle along an object of a composite of central algebras. -/
  oneComp {X Y Z : S.Obj} {C : S.One X Y} {D : S.One Y Z} {E : S.One X Z} :
    CentralAlg.Composite C.1 D.1 E.1 → G.cat 1 2 0 0
  oneComp_faces {X Y Z : S.Obj} {C : S.One X Y} {D : S.One Y Z} {E : S.One X Z}
    (c : CentralAlg.Composite C.1 D.1 E.1) :
    (G.restrP 1 (SimplexCategory.δ 2) 0 0).obj (oneComp c) = L.one C ∧
      (G.restrP 1 (SimplexCategory.δ 0) 0 0).obj (oneComp c) = L.one D ∧
      (G.restrP 1 (SimplexCategory.δ 1) 0 0).obj (oneComp c) = L.one E
  /-- The prism of a composite of centered bimodule categories along an object. -/
  twoHComp {X Y Z : S.Obj} {C₁ D₁ : S.One X Y} {C₂ D₂ : S.One Y Z} {CC DD : S.One X Z}
    {cC : CentralAlg.Composite C₁.1 C₂.1 CC.1} {cD : CentralAlg.Composite D₁.1 D₂.1 DD.1}
    {M : S.Two C₁ D₁} {N : S.Two C₂ D₂} {Q : S.Two CC DD} :
    CenteredBimod.HComposite M.1 N.1 cC cD Q.1 → G.cat 1 2 1 0
  twoHComp_faces {X Y Z : S.Obj} {C₁ D₁ : S.One X Y} {C₂ D₂ : S.One Y Z} {CC DD : S.One X Z}
    {cC : CentralAlg.Composite C₁.1 C₂.1 CC.1} {cD : CentralAlg.Composite D₁.1 D₂.1 DD.1}
    {M : S.Two C₁ D₁} {N : S.Two C₂ D₂} {Q : S.Two CC DD}
    (c : CenteredBimod.HComposite M.1 N.1 cC cD Q.1) :
    (G.restrP 1 (SimplexCategory.δ 2) 1 0).obj (twoHComp c) = L.two M ∧
      (G.restrP 1 (SimplexCategory.δ 0) 1 0).obj (twoHComp c) = L.two N ∧
      (G.restrP 1 (SimplexCategory.δ 1) 1 0).obj (twoHComp c) = L.two Q ∧
      (G.restrQ 1 2 (SimplexCategory.δ 1) 0).obj (twoHComp c) = oneComp cC ∧
      (G.restrQ 1 2 (SimplexCategory.δ 0) 0).obj (twoHComp c) = oneComp cD
  /-- Diagrams induced on composites along an object: one string for each index, one morphism
  fixing the other ends for each arrow. -/
  exists_threeHComp {X Y Z : S.Obj} {C₁ D₁ : S.One X Y} {C₂ D₂ : S.One Y Z} {CC DD : S.One X Z}
    {cC : CentralAlg.Composite C₁.1 C₂.1 CC.1} {cD : CentralAlg.Composite D₁.1 D₂.1 DD.1}
    {M M' : S.Two C₁ D₁} {N N' : S.Two C₂ D₂} {Q Q' : S.Two CC DD}
    {c : CenteredBimod.HComposite M.1 N.1 cC cD Q.1}
    {c' : CenteredBimod.HComposite M'.1 N'.1 cC cD Q'.1} {J : Type (u + 1)}
    [Category.{u + 1} J] {Φ₁ : J ⥤ (M.1 ⟶ M'.1)} {Φ₂ : J ⥤ (N.1 ⟶ N'.1)}
    {Φ₃ : J ⥤ (Q.1 ⟶ Q'.1)} (h₁ : ∀ j, S.three (Φ₁.obj j)) (h₂ : ∀ j, S.three (Φ₂.obj j))
    (h₃ : ∀ j, S.three (Φ₃.obj j)) (h : CenteredBimod.IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃) :
    ∃ x : J → G.cat 1 2 1 1,
      (∀ j, (G.restrP 1 (SimplexCategory.δ 2) 1 1).obj (x j) = L.three ⟨Φ₁.obj j, h₁ j⟩ ∧
        (G.restrP 1 (SimplexCategory.δ 0) 1 1).obj (x j) = L.three ⟨Φ₂.obj j, h₂ j⟩ ∧
        (G.restrP 1 (SimplexCategory.δ 1) 1 1).obj (x j) = L.three ⟨Φ₃.obj j, h₃ j⟩ ∧
        (G.restrS 1 2 1 (SimplexCategory.δ 1)).obj (x j) = twoHComp c ∧
        (G.restrS 1 2 1 (SimplexCategory.δ 0)).obj (x j) = twoHComp c' ∧
        (G.restrQ 1 2 (SimplexCategory.δ 1) 1).obj (x j) =
          (G.restrS 1 2 0 (SimplexCategory.σ 0)).obj (oneComp cC) ∧
        (G.restrQ 1 2 (SimplexCategory.δ 0) 1).obj (x j) =
          (G.restrS 1 2 0 (SimplexCategory.σ 0)).obj (oneComp cD)) ∧
      ∀ {i j : J} (s : i ⟶ j), ∃ v : x i ⟶ x j, FixesQ v ∧ FixesS v ∧
        HEq ((G.restrP 1 (SimplexCategory.δ 2) 1 1).map v)
          (L.four (F := ⟨Φ₁.obj i, h₁ i⟩) (F' := ⟨Φ₁.obj j, h₁ j⟩) (Φ₁.map s)) ∧
        HEq ((G.restrP 1 (SimplexCategory.δ 0) 1 1).map v)
          (L.four (F := ⟨Φ₂.obj i, h₂ i⟩) (F' := ⟨Φ₂.obj j, h₂ j⟩) (Φ₂.map s)) ∧
        HEq ((G.restrP 1 (SimplexCategory.δ 1) 1 1).map v)
          (L.four (F := ⟨Φ₃.obj i, h₃ i⟩) (F' := ⟨Φ₃.obj j, h₃ j⟩) (Φ₃.map s))
  /-- The triangle along a 1-morphism of a composite of centered bimodule categories. -/
  twoComp {X Y : S.Obj} {C D E : S.One X Y} {M : S.Two C D} {N : S.Two D E} {Q : S.Two C E} :
    CenteredBimod.Composite M.1 N.1 Q.1 → G.cat 1 1 2 0
  twoComp_faces {X Y : S.Obj} {C D E : S.One X Y} {M : S.Two C D} {N : S.Two D E}
    {Q : S.Two C E} (c : CenteredBimod.Composite M.1 N.1 Q.1) :
    (G.restrQ 1 1 (SimplexCategory.δ 2) 0).obj (twoComp c) = L.two M ∧
      (G.restrQ 1 1 (SimplexCategory.δ 0) 0).obj (twoComp c) = L.two N ∧
      (G.restrQ 1 1 (SimplexCategory.δ 1) 0).obj (twoComp c) = L.two Q ∧
      (G.restrP 1 (SimplexCategory.δ 1) 2 0).obj (twoComp c) =
        (G.restrQ 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) 0).obj (L.obj X) ∧
      (G.restrP 1 (SimplexCategory.δ 0) 2 0).obj (twoComp c) =
        (G.restrQ 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) 0).obj (L.obj Y)
  /-- Diagrams induced on composites along a 1-morphism. -/
  exists_threeComp {X Y : S.Obj} {C D E : S.One X Y} {M M' : S.Two C D} {N N' : S.Two D E}
    {Q Q' : S.Two C E} {c : CenteredBimod.Composite M.1 N.1 Q.1}
    {c' : CenteredBimod.Composite M'.1 N'.1 Q'.1} {J : Type (u + 1)} [Category.{u + 1} J]
    {Φ₁ : J ⥤ (M.1 ⟶ M'.1)} {Φ₂ : J ⥤ (N.1 ⟶ N'.1)} {Φ₃ : J ⥤ (Q.1 ⟶ Q'.1)}
    (h₁ : ∀ j, S.three (Φ₁.obj j)) (h₂ : ∀ j, S.three (Φ₂.obj j))
    (h₃ : ∀ j, S.three (Φ₃.obj j))
    (h : BimodCatB.IsInducedDiagram c.toComposite c'.toComposite
      (Φ₁ ⋙ CenteredBimod.toHomFunctor M.1 M'.1) (Φ₂ ⋙ CenteredBimod.toHomFunctor N.1 N'.1)
      (Φ₃ ⋙ CenteredBimod.toHomFunctor Q.1 Q'.1)) :
    ∃ x : J → G.cat 1 1 2 1,
      (∀ j, (G.restrQ 1 1 (SimplexCategory.δ 2) 1).obj (x j) = L.three ⟨Φ₁.obj j, h₁ j⟩ ∧
        (G.restrQ 1 1 (SimplexCategory.δ 0) 1).obj (x j) = L.three ⟨Φ₂.obj j, h₂ j⟩ ∧
        (G.restrQ 1 1 (SimplexCategory.δ 1) 1).obj (x j) = L.three ⟨Φ₃.obj j, h₃ j⟩ ∧
        (G.restrS 1 1 2 (SimplexCategory.δ 1)).obj (x j) = twoComp c ∧
        (G.restrS 1 1 2 (SimplexCategory.δ 0)).obj (x j) = twoComp c' ∧
        (G.restrP 1 (SimplexCategory.δ 1) 2 1).obj (x j) =
          (G.restrS 1 0 2 (SimplexCategory.σ 0)).obj
            ((G.restrQ 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) 0).obj (L.obj X)) ∧
        (G.restrP 1 (SimplexCategory.δ 0) 2 1).obj (x j) =
          (G.restrS 1 0 2 (SimplexCategory.σ 0)).obj
            ((G.restrQ 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) 0).obj (L.obj Y))) ∧
      ∀ {i j : J} (s : i ⟶ j), ∃ v : x i ⟶ x j, FixesP v ∧ FixesS v ∧
        HEq ((G.restrQ 1 1 (SimplexCategory.δ 2) 1).map v)
          (L.four (F := ⟨Φ₁.obj i, h₁ i⟩) (F' := ⟨Φ₁.obj j, h₁ j⟩) (Φ₁.map s)) ∧
        HEq ((G.restrQ 1 1 (SimplexCategory.δ 0) 1).map v)
          (L.four (F := ⟨Φ₂.obj i, h₂ i⟩) (F' := ⟨Φ₂.obj j, h₂ j⟩) (Φ₂.map s)) ∧
        HEq ((G.restrQ 1 1 (SimplexCategory.δ 1) 1).map v)
          (L.four (F := ⟨Φ₃.obj i, h₃ i⟩) (F' := ⟨Φ₃.obj j, h₃ j⟩) (Φ₃.map s))
  /-- The triangle along a 2-morphism of the composite of two functors. -/
  threeCompose {X Y : S.Obj} {C D : S.One X Y} {M N Q : S.Two C D} :
    S.Three M N → S.Three N Q → G.cat 1 1 1 2
  threeCompose_faces {X Y : S.Obj} {C D : S.One X Y} {M N Q : S.Two C D} (F : S.Three M N)
    (F' : S.Three N Q) :
    (G.restrS 1 1 1 (SimplexCategory.δ 2)).obj (threeCompose F F') = L.three F ∧
      (G.restrS 1 1 1 (SimplexCategory.δ 0)).obj (threeCompose F F') = L.three F' ∧
      (G.restrS 1 1 1 (SimplexCategory.δ 1)).obj (threeCompose F F') =
        L.three ⟨F.1 ≫ F'.1, S.three_comp F.2 F'.2⟩ ∧
      (G.restrQ 1 1 (SimplexCategory.δ 1) 2).obj (threeCompose F F') =
        (G.restrS 1 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj (L.one C) ∧
      (G.restrQ 1 1 (SimplexCategory.δ 0) 2).obj (threeCompose F F') =
        (G.restrS 1 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj (L.one D) ∧
      (G.restrP 1 (SimplexCategory.δ 1) 1 2).obj (threeCompose F F') =
        (G.restrS 1 0 1 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj
          ((G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (L.obj X)) ∧
      (G.restrP 1 (SimplexCategory.δ 0) 1 2).obj (threeCompose F F') =
        (G.restrS 1 0 1 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj
          ((G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (L.obj Y))
  /-- Transformations compose horizontally along a 2-morphism. -/
  exists_whisker {X Y : S.Obj} {C D : S.One X Y} {M N Q : S.Two C D} {F F₁ : S.Three M N}
    {F' F'₁ : S.Three N Q} (η : F.1 ⟶ F₁.1) (θ : F'.1 ⟶ F'₁.1) :
    ∃ v : threeCompose F F' ⟶ threeCompose F₁ F'₁, FixesP v ∧ FixesQ v ∧
      HEq ((G.restrS 1 1 1 (SimplexCategory.δ 2)).map v) (L.four η) ∧
      HEq ((G.restrS 1 1 1 (SimplexCategory.δ 0)).map v) (L.four θ) ∧
      HEq ((G.restrS 1 1 1 (SimplexCategory.δ 1)).map v)
        (L.four (F := ⟨F.1 ≫ F'.1, S.three_comp F.2 F'.2⟩)
          (F' := ⟨F₁.1 ≫ F'₁.1, S.three_comp F₁.2 F'₁.2⟩)
          (Bicategory.whiskerRight η F'.1 ≫ Bicategory.whiskerLeft F₁.1 θ))

-- The fields quote long dependent types of the presentation.
set_option maxHeartbeats 2000000 in
set_option genInjectivity false in
/-- Products of cells and the unit, with exact faces. -/
structure CellLabels4.Products where
  /-- The unit is the category of vector spaces. -/
  exists_unit (x : G.cat 0 0 0 0) : ∃ f : G.cat 1 0 0 1,
    Universe.IsInvertibleString (G.column (Canon.SegalGamma.mk 1) (op ⦋0⦌) (op ⦋0⦌)) f ∧
      (G.restrS 1 0 0 (SimplexCategory.δ 1)).obj f = (G.restrG unitMap 0 0 0).obj x ∧
      (G.restrS 1 0 0 (SimplexCategory.δ 0)).obj f = L.obj ⟨BrTensCat.vect k, S.obj_vect⟩
  /-- The pair of a product of braided tensor categories. -/
  objProd {X X' XX : S.Obj} : BrTensCat.Product X.1 X'.1 XX.1 → G.cat 2 0 0 0
  objProd_faces {X X' XX : S.Obj} (T : BrTensCat.Product X.1 X'.1 XX.1) :
    (G.restrG fstMap 0 0 0).obj (objProd T) = L.obj X ∧
      (G.restrG sndMap 0 0 0).obj (objProd T) = L.obj X' ∧
      (G.restrG mulMap 0 0 0).obj (objProd T) = L.obj XX
  /-- The pair of a product of central algebras. -/
  oneProd {X Y X' Y' XX YY : S.Obj} {C : S.One X Y} {C' : S.One X' Y'} {CC : S.One XX YY}
    {PX : BrTensCat.Product X.1 X'.1 XX.1} {PY : BrTensCat.Product Y.1 Y'.1 YY.1} :
    CentralAlg.Product C.1 C'.1 PX PY CC.1 → G.cat 2 1 0 0
  oneProd_faces {X Y X' Y' XX YY : S.Obj} {C : S.One X Y} {C' : S.One X' Y'} {CC : S.One XX YY}
    {PX : BrTensCat.Product X.1 X'.1 XX.1} {PY : BrTensCat.Product Y.1 Y'.1 YY.1}
    (PC : CentralAlg.Product C.1 C'.1 PX PY CC.1) :
    (G.restrG fstMap 1 0 0).obj (oneProd PC) = L.one C ∧
      (G.restrG sndMap 1 0 0).obj (oneProd PC) = L.one C' ∧
      (G.restrG mulMap 1 0 0).obj (oneProd PC) = L.one CC ∧
      (G.restrP 2 (SimplexCategory.δ 1) 0 0).obj (oneProd PC) = objProd PX ∧
      (G.restrP 2 (SimplexCategory.δ 0) 0 0).obj (oneProd PC) = objProd PY
  /-- A product and the exchange of a second one that differ by the exchange of the factors are
  joined by an edge of regular algebras. -/
  exists_flip {X Y XX : S.Obj} {P : BrTensCat.Product X.1 Y.1 XX.1}
    {P' : BrTensCat.Product Y.1 X.1 XX.1}
    (h : BrTensPresentation.IsFlip P.functor P'.functor) :
    ∃ x : G.cat 2 1 0 0,
      (G.restrG fstMap 1 0 0).obj x = L.one ⟨CentralAlg.regular Y.1, S.one_regular Y.2⟩ ∧
        (G.restrG sndMap 1 0 0).obj x = L.one ⟨CentralAlg.regular X.1, S.one_regular X.2⟩ ∧
        (G.restrG mulMap 1 0 0).obj x = L.one ⟨CentralAlg.regular XX.1, S.one_regular XX.2⟩ ∧
        (G.restrP 2 (SimplexCategory.δ 1) 0 0).obj x =
          (G.restrG swapMap 0 0 0).obj (objProd P) ∧
        (G.restrP 2 (SimplexCategory.δ 0) 0 0).obj x = objProd P'
  /-- The pair of a product of centered bimodule categories. -/
  twoProd {X Y X' Y' XX YY : S.Obj} {C D : S.One X Y} {C' D' : S.One X' Y'}
    {CC DD : S.One XX YY} {PX : BrTensCat.Product X.1 X'.1 XX.1}
    {PY : BrTensCat.Product Y.1 Y'.1 YY.1} {PC : CentralAlg.Product C.1 C'.1 PX PY CC.1}
    {PD : CentralAlg.Product D.1 D'.1 PX PY DD.1} {M : S.Two C D} {M' : S.Two C' D'}
    {Q : S.Two CC DD} : CenteredBimod.Product M.1 M'.1 PC PD Q.1 → G.cat 2 1 1 0
  twoProd_faces {X Y X' Y' XX YY : S.Obj} {C D : S.One X Y} {C' D' : S.One X' Y'}
    {CC DD : S.One XX YY} {PX : BrTensCat.Product X.1 X'.1 XX.1}
    {PY : BrTensCat.Product Y.1 Y'.1 YY.1} {PC : CentralAlg.Product C.1 C'.1 PX PY CC.1}
    {PD : CentralAlg.Product D.1 D'.1 PX PY DD.1} {M : S.Two C D} {M' : S.Two C' D'}
    {Q : S.Two CC DD} (E : CenteredBimod.Product M.1 M'.1 PC PD Q.1) :
    (G.restrG fstMap 1 1 0).obj (twoProd E) = L.two M ∧
      (G.restrG sndMap 1 1 0).obj (twoProd E) = L.two M' ∧
      (G.restrG mulMap 1 1 0).obj (twoProd E) = L.two Q ∧
      (G.restrQ 2 1 (SimplexCategory.δ 1) 0).obj (twoProd E) = oneProd PC ∧
      (G.restrQ 2 1 (SimplexCategory.δ 0) 0).obj (twoProd E) = oneProd PD ∧
      (G.restrP 2 (SimplexCategory.δ 1) 1 0).obj (twoProd E) =
        (G.restrQ 2 0 (SimplexCategory.σ 0) 0).obj (objProd PX) ∧
      (G.restrP 2 (SimplexCategory.δ 0) 1 0).obj (twoProd E) =
        (G.restrQ 2 0 (SimplexCategory.σ 0) 0).obj (objProd PY)
  /-- The pair of a product of functors, with the comparison that exhibits it. -/
  threeProd {X Y X' Y' XX YY : S.Obj} {C D : S.One X Y} {C' D' : S.One X' Y'}
    {CC DD : S.One XX YY} {PX : BrTensCat.Product X.1 X'.1 XX.1}
    {PY : BrTensCat.Product Y.1 Y'.1 YY.1} {PC : CentralAlg.Product C.1 C'.1 PX PY CC.1}
    {PD : CentralAlg.Product D.1 D'.1 PX PY DD.1} {M N : S.Two C D} {M' N' : S.Two C' D'}
    {Q R : S.Two CC DD} {E : CenteredBimod.Product M.1 M'.1 PC PD Q.1}
    {E' : CenteredBimod.Product N.1 N'.1 PC PD R.1} {F : S.Three M N} {F' : S.Three M' N'}
    {H : S.Three Q R}
    (e : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct F.1.toHom
      F'.1.toHom H.1.toHom) :
    BimodCatB.IsProductVia E.toExternalProduct E'.toExternalProduct F.1.toHom F'.1.toHom
      H.1.toHom e → G.cat 2 1 1 1
  threeProd_faces {X Y X' Y' XX YY : S.Obj} {C D : S.One X Y} {C' D' : S.One X' Y'}
    {CC DD : S.One XX YY} {PX : BrTensCat.Product X.1 X'.1 XX.1}
    {PY : BrTensCat.Product Y.1 Y'.1 YY.1} {PC : CentralAlg.Product C.1 C'.1 PX PY CC.1}
    {PD : CentralAlg.Product D.1 D'.1 PX PY DD.1} {M N : S.Two C D} {M' N' : S.Two C' D'}
    {Q R : S.Two CC DD} {E : CenteredBimod.Product M.1 M'.1 PC PD Q.1}
    {E' : CenteredBimod.Product N.1 N'.1 PC PD R.1} {F : S.Three M N} {F' : S.Three M' N'}
    {H : S.Three Q R}
    (e : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct F.1.toHom
      F'.1.toHom H.1.toHom)
    (he : BimodCatB.IsProductVia E.toExternalProduct E'.toExternalProduct F.1.toHom F'.1.toHom
      H.1.toHom e) :
    (G.restrG fstMap 1 1 1).obj (threeProd e he) = L.three F ∧
      (G.restrG sndMap 1 1 1).obj (threeProd e he) = L.three F' ∧
      (G.restrG mulMap 1 1 1).obj (threeProd e he) = L.three H ∧
      (G.restrS 2 1 1 (SimplexCategory.δ 1)).obj (threeProd e he) = twoProd E ∧
      (G.restrS 2 1 1 (SimplexCategory.δ 0)).obj (threeProd e he) = twoProd E' ∧
      (G.restrQ 2 1 (SimplexCategory.δ 1) 1).obj (threeProd e he) =
        (G.restrS 2 1 0 (SimplexCategory.σ 0)).obj (oneProd PC) ∧
      (G.restrQ 2 1 (SimplexCategory.δ 0) 1).obj (threeProd e he) =
        (G.restrS 2 1 0 (SimplexCategory.σ 0)).obj (oneProd PD) ∧
      (G.restrP 2 (SimplexCategory.δ 1) 1 1).obj (threeProd e he) =
        (G.restrS 2 0 1 (SimplexCategory.σ 0)).obj
          ((G.restrQ 2 0 (SimplexCategory.σ 0) 0).obj (objProd PX)) ∧
      (G.restrP 2 (SimplexCategory.δ 0) 1 1).obj (threeProd e he) =
        (G.restrS 2 0 1 (SimplexCategory.σ 0)).obj
          ((G.restrQ 2 0 (SimplexCategory.σ 0) 0).obj (objProd PY))
  /-- Products of transformations. -/
  exists_fourProd {X Y X' Y' XX YY : S.Obj} {C D : S.One X Y} {C' D' : S.One X' Y'}
    {CC DD : S.One XX YY} {PX : BrTensCat.Product X.1 X'.1 XX.1}
    {PY : BrTensCat.Product Y.1 Y'.1 YY.1} {PC : CentralAlg.Product C.1 C'.1 PX PY CC.1}
    {PD : CentralAlg.Product D.1 D'.1 PX PY DD.1} {M N : S.Two C D} {M' N' : S.Two C' D'}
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
      (H := H.1.toHom) (H' := H₁.1.toHom) e e₁ η η' ζ) :
    ∃ v : threeProd e hζ.1 ⟶ threeProd e₁ hζ.2.1, FixesEnds v ∧
      HEq ((G.restrG fstMap 1 1 1).map v) (L.four η) ∧
      HEq ((G.restrG sndMap 1 1 1).map v) (L.four η') ∧
      HEq ((G.restrG mulMap 1 1 1).map v) (L.four ζ)

/-- Cells of a sub-4-category of `BrTens` in a diagram of categories of strings, with the
properties from which the labels of a presentation are made. -/
structure CellData4 (S : SubBrTens k) (G : GridDiagram.{u + 1}) where
  /-- The cells. -/
  labels : CellLabels4 S G
  /-- They reach all cells. -/
  exhaustive : labels.IsExhaustive
  /-- Their composites. -/
  composites : labels.Composites
  /-- Their products and the unit. -/
  products : labels.Products

end BraidedDualizability.BrTensModel

end

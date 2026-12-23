/-
Presentations of a symmetric monoidal 4-fold Segal space as the Morita 4-category of braided
tensor categories, or as a symmetric monoidal sub-4-category of it.
-/
import Canon.PrTensor.HInducedDiagram
import Canon.PrTensor.Presentation.MoritaPr
import Canon.PrTensor.Presentation.Tens

/-!
# Presentations of the Morita 4-category of braided tensor categories

The symmetric monoidal Morita 4-category `BrTens` of Brochier, Jordan and Snyder is described
by its cells and by operations on them: braided tensor categories, central algebras, centered
bimodule categories, centered bimodule functors and bimodule transformations. This file says
when a functor `A` from Segal's category `Γ` to 4-uple simplicial spaces, the model of a
symmetric monoidal 4-category used in `Canon.HigherCat`, is that 4-category with these cells, or
its restriction to a sub-4-category (`PrTensor.SubBrTens`).

* `PrTensor.BrTensPresentation.MatchesComposition`: labelled cells compose as in `BrTens`,
  identities being labelled by identities.
* `PrTensor.BrTensPresentation.MatchesProduct`: the monoidal product of labelled cells is their
  Deligne–Kelly product.
* `PrTensor.BrTensPresentation.IsLabelling`: `A` is a symmetric monoidal 4-category with complete
  values whose cells are labelled by those of the sub-4-category `S`, composed as in `BrTens` by
  relative Deligne–Kelly products and composition of functors and of transformations, and whose
  symmetric monoidal product is the Deligne–Kelly product in each dimension, naturally, with the
  exchange of factors as symmetry, read with `TensorCat.IsSymmetricTensorFamily`.
* `PrTensor.IsPartOfBrTens S A`: `A` is equivalent to the part with the cells of `S` of the Morita
  4-category of algebras in the 2-category of locally presentable linear categories.
* `PrTensor.BrTensPresentation S A`: both.
* `PrTensor.BrTensPresentation (⊤ : SubBrTens k) A`: the case `S = ⊤`, in which every braided
  tensor category, central algebra, centered bimodule category and centered bimodule functor is
  a cell.

The same for the Morita 3-category `Tens` of tensor categories, bimodule categories, bimodule
functors and bimodule transformations is `PrTensor.TensPresentation`, of
`Canon.PrTensor.Presentation.Tens`.

Compositions along a cell two or three dimensions lower are matched naturally, in the sense
of `PrTensor.BrTensPresentation.IsNaturalSpan`; the plain composition laws of 1-, 2- and
3-morphisms are cases of the natural ones. Compositions along a cell four dimensions lower,
and of the 4-morphisms of `BrTens` along a 1-morphism, are those of the transformations
induced on relative Deligne–Kelly tensor products; as induced functors are determined up to
isomorphism only, they are matched for diagrams of functors and transformations
(`PrTensor.BimodCatB.IsInducedDiagram`, `PrTensor.CenteredBimod.IsHInducedDiagram`). The
associativity, unit and interchange constraints of a presented space are those of the Morita
4-category. The monoidal product of morphisms is read in the spaces of all morphisms of a given
dimension: `TensorCat.TCPresentation.arrowsFunctor` passes from a multisimplicial space to its space
of arrows, and
`PrTensor.BrTensPresentation.arrowsOver` forgets the source and the target of an arrow
between arrows.
-/

namespace PrTensor

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  TensorCat

open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

open TensorCat.TCPresentation (IsInvertibleArrow IsCommutingSquare)

universe v u

variable {k : Type u} [Field k]

open BrTensPresentation (arrowsOver IsNaturalSpan IsFlip)

/-- The bimodule functors underlying the centered bimodule functors from `M` to `M'`: the
functor from the category of centered bimodule functors and bimodule transformations to the
category of bimodule functors between the underlying bimodule categories. It forgets that a
functor commutes with the centered structures, and is the identity on transformations. -/
def CenteredBimod.toHomFunctor {A B : BrTensCat k} {C D : CentralAlg A B}
    (M M' : CenteredBimod C D) : (M ⟶ M') ⥤ (M.toBimodCatB ⟶ M'.toBimodCatB) where
  obj F := F.toHom
  map η := η

section MatchesComposition

variable (S : SubBrTens k) (W : NUpleSimplicialSpace.{v} 4) (obj : S.Obj → W.Obj)
  (one : ∀ {X Y : S.Obj}, S.One X Y → (W.homSpace (obj X) (obj Y)).Obj)
  (two : ∀ {X Y : S.Obj} {C D : S.One X Y},
    S.Two C D → ((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).Obj)
  (three : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D},
    S.Three M N →
      (((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace (two M) (two N)).Obj)
  (four : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
    (f.1 ⟶ g.1) →
      ((((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).homSpace (three f) (three g)).Obj)

/-- The labels match the cells of `W`: every object and every 1-, 2-, 3- and 4-morphism is
equivalent to a labelled one, the spaces of 4-morphisms are homotopy discrete, and distinct bimodule
transformations label 4-morphisms in distinct path components. -/
def BrTensPresentation.MatchesCells : Prop :=
  (∀ x : W.Obj, ∃ X, IsEquivalentObj W (obj X) x) ∧
  (∀ {X Y : S.Obj} (x : (W.homSpace (obj X) (obj Y)).Obj),
    ∃ C : S.One X Y, IsEquivalentObj _ (one C) x) ∧
  (∀ {X Y : S.Obj} {C D : S.One X Y}
    (x : ((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).Obj),
    ∃ M : S.Two C D, IsEquivalentObj _ (two M) x) ∧
  (∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    (x : (((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace (two M) (two N)).Obj),
    ∃ f : S.Three M N, IsEquivalentObj _ (three f) x) ∧
  (∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N}
    (x : ((((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
      (two M) (two N)).homSpace (three f) (three g)).Obj),
    ∃ η : f.1 ⟶ g.1, IsEquivalentObj _ (four η) x) ∧
  (∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N}
    (η θ : f.1 ⟶ g.1), IsEquivalentObj _ (four η) (four θ) → η = θ) ∧
  ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f g : S.Three M N),
    IsHomotopyDiscrete ((((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
      (two M) (two N)).homSpace (three f) (three g)).core

/-- The cells `obj`, `one`, `two`, `three` and `four` that label a 4-uple simplicial space `W` by
the cells of a sub-4-category `S` of `BrTens` compose as in `BrTens`, and identities are labelled by
identities. The labels of the Morita 4-category `BrTens` of the source, of algebras in the
2-category of locally presentable categories, satisfy it (`PrTensor.exists_brTensPresentation`).

Convention: composites are matched up to invertible cells, naturally, at every presentation of a relative product; an `X`-`Y`-central algebra goes from `X` to `Y` (pp. 31, 34; the paragraph on composition differs); meant for a complete 4-fold Segal space `W`, whose composites and coherence cells are its own.

The first six clauses are statements of `PrTensor.BrTensPresentation.IsNaturalSpan` for the three
maps from a space of composition witnesses of `W` to its two factors and to its composite, or for
the maps that these induce on spaces of arrows:
1. along an object, `one E` is a composite of `one C` and `one D` whenever `E` is presented
   as the composite of `C` and `D`, and with it `two` of a composite of centered bimodule
   categories along the object is the composite of their arrows;
2. with the composites of centered bimodule categories along an object, `three` of the
   functor that two centered bimodule functors induce on them
   (`PrTensor.CenteredBimod.IsHInducedFunctor`) is the composite of their arrows along the
   object, in the spaces of all 2-morphisms between two objects;
3. with these, for every diagram of centered bimodule functors and bimodule
   transformations that is induced on composites along an object
   (`PrTensor.CenteredBimod.IsHInducedDiagram`), `three` of its functors and `four` of its
   transformations are the composites along the object of those of the two diagrams that
   induce it, in the spaces of all 3-morphisms between two objects;
4. along a 1-morphism, `two Q` is a composite of `two M` and `two N` whenever `Q` is
   presented as the composite of `M` and `N`, and with it `three` of the functor that two
   functors induce on composites is the composite of their arrows;
5. with these, for every diagram of centered bimodule functors and bimodule
   transformations whose underlying diagram of bimodule functors is induced on composites
   along a 1-morphism (`PrTensor.BimodCatB.IsInducedDiagram`), `three` of its functors and
   `four` of its transformations are the composites along the 1-morphism of those of the
   two diagrams that induce it, in the spaces of all 3-morphisms between two 1-morphisms;
6. along a 2-morphism, `three` carries composites of functors to composites of arrows, and
   with it `four` carries horizontal composites of transformations to composites of
   arrows;
7. along a 3-morphism, `four` carries composites of transformations to composites of
   arrows;
8. the regular central algebra of an object, the identity centered bimodule category of a
   central algebra, the identity functor and the identity transformation are labelled by
   identity arrows, up to equivalence.

In clauses 3 and 5 the functors of the diagrams are 3-morphisms of `S`. The relation speaks
of any labels in any 4-uple simplicial space; `PrTensor.BrTensPresentation` adds that they
exhaust the cells faithfully and that the space is that of the Morita 4-category.

See more: brochier-jordan-snyder-dualizability p.37
See more: brochier-jordan-snyder-dualizability p.5
See more: brochier-jordan-snyder-dualizability p.38 -/
def BrTensPresentation.MatchesComposition : Prop :=
  (∀ (X Y Z : S.Obj),
    IsNaturalSpan (W.compFirst (obj X) (obj Y) (obj Z)) (W.compSecond (obj X) (obj Y) (obj Z))
      (W.compComposite (obj X) (obj Y) (obj Z))
      (T := Σ p : S.One X Y × S.One Y Z × S.One X Z,
        CentralAlg.Composite p.1.1 p.2.1.1 p.2.2.1)
      (S := fun τ τ' => Σ s : S.Two τ.1.1 τ'.1.1 × S.Two τ.1.2.1 τ'.1.2.1 ×
        S.Two τ.1.2.2 τ'.1.2.2, CenteredBimod.HComposite s.1.1 s.2.1.1 τ.2 τ'.2 s.2.2.1)
      (fun τ => (one τ.1.1, one τ.1.2.1, one τ.1.2.2))
      (fun s => (two s.1.1, two s.1.2.1, two s.1.2.2))) ∧
  (∀ {X Y Z : S.Obj} {C₁ D₁ : S.One X Y} {C₂ D₂ : S.One Y Z}
    {CC DD : S.One X Z} (cC : CentralAlg.Composite C₁.1 C₂.1 CC.1)
    (cD : CentralAlg.Composite D₁.1 D₂.1 DD.1),
    IsNaturalSpan ((curryMap (W.compFirst (obj X) (obj Y) (obj Z))).app (op ⦋1⦌))
      ((curryMap (W.compSecond (obj X) (obj Y) (obj Z))).app (op ⦋1⦌))
      ((curryMap (W.compComposite (obj X) (obj Y) (obj Z))).app (op ⦋1⦌))
      (T := Σ p : S.Two C₁ D₁ × S.Two C₂ D₂ × S.Two CC DD,
        CenteredBimod.HComposite p.1.1 p.2.1.1 cC cD p.2.2.1)
      (S := fun τ τ' => {s : S.Three τ.1.1 τ'.1.1 × S.Three τ.1.2.1 τ'.1.2.1 ×
        S.Three τ.1.2.2 τ'.1.2.2 //
          CenteredBimod.IsHInducedFunctor τ.2 τ'.2 s.1.1 s.2.1.1 s.2.2.1})
      (fun τ => (objMap (homSpaceArrow _ (one C₁) (one D₁)) (two τ.1.1),
        objMap (homSpaceArrow _ (one C₂) (one D₂)) (two τ.1.2.1),
        objMap (homSpaceArrow _ (one CC) (one DD)) (two τ.1.2.2)))
      (fun s =>
        (objMap (homSpaceMap (homSpaceArrow _ (one C₁) (one D₁)) _ _) (three s.1.1),
          objMap (homSpaceMap (homSpaceArrow _ (one C₂) (one D₂)) _ _) (three s.1.2.1),
          objMap (homSpaceMap (homSpaceArrow _ (one CC) (one DD)) _ _) (three s.1.2.2)))) ∧
  (∀ {X Y Z : S.Obj} {C₁ D₁ : S.One X Y} {C₂ D₂ : S.One Y Z} {CC DD : S.One X Z}
    {cC : CentralAlg.Composite C₁.1 C₂.1 CC.1} {cD : CentralAlg.Composite D₁.1 D₂.1 DD.1}
    {M M' : S.Two C₁ D₁} {N N' : S.Two C₂ D₂} {Q Q' : S.Two CC DD}
    {c : CenteredBimod.HComposite M.1 N.1 cC cD Q.1}
    {c' : CenteredBimod.HComposite M'.1 N'.1 cC cD Q'.1} {J : Type (u + 1)}
    [Category.{u + 1} J] {Φ₁ : J ⥤ (M.1 ⟶ M'.1)} {Φ₂ : J ⥤ (N.1 ⟶ N'.1)}
    {Φ₃ : J ⥤ (Q.1 ⟶ Q'.1)} (h₁ : ∀ j, S.three (Φ₁.obj j)) (h₂ : ∀ j, S.three (Φ₂.obj j))
    (h₃ : ∀ j, S.three (Φ₃.obj j)),
    CenteredBimod.IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃ →
      IsNaturalSpan
        ((curryMap ((curryMap (W.compFirst (obj X) (obj Y) (obj Z))).app (op ⦋1⦌))).app
          (op ⦋1⦌))
        ((curryMap ((curryMap (W.compSecond (obj X) (obj Y) (obj Z))).app (op ⦋1⦌))).app
          (op ⦋1⦌))
        ((curryMap ((curryMap (W.compComposite (obj X) (obj Y) (obj Z))).app (op ⦋1⦌))).app
          (op ⦋1⦌))
        (T := J) (S := fun i j => i ⟶ j)
        (fun j =>
          (objMap (arrowsOver (homSpaceArrow _ (one C₁) (one D₁)) (two M) (two M'))
              (three ⟨Φ₁.obj j, h₁ j⟩),
            objMap (arrowsOver (homSpaceArrow _ (one C₂) (one D₂)) (two N) (two N'))
              (three ⟨Φ₂.obj j, h₂ j⟩),
            objMap (arrowsOver (homSpaceArrow _ (one CC) (one DD)) (two Q) (two Q'))
              (three ⟨Φ₃.obj j, h₃ j⟩)))
        (fun s =>
          (objMap (homSpaceMap (arrowsOver (homSpaceArrow _ (one C₁) (one D₁)) (two M)
              (two M')) _ _)
              (four (Φ₁.map s)),
            objMap (homSpaceMap (arrowsOver (homSpaceArrow _ (one C₂) (one D₂)) (two N)
              (two N')) _ _)
              (four (Φ₂.map s)),
            objMap (homSpaceMap (arrowsOver (homSpaceArrow _ (one CC) (one DD)) (two Q)
              (two Q')) _ _)
              (four (Φ₃.map s))))) ∧
  (∀ {X Y : S.Obj} (C D E : S.One X Y),
    IsNaturalSpan ((W.homSpace (obj X) (obj Y)).compFirst (one C) (one D) (one E))
      ((W.homSpace (obj X) (obj Y)).compSecond (one C) (one D) (one E))
      ((W.homSpace (obj X) (obj Y)).compComposite (one C) (one D) (one E))
      (T := Σ p : S.Two C D × S.Two D E × S.Two C E,
        CenteredBimod.Composite p.1.1 p.2.1.1 p.2.2.1)
      (S := fun τ τ' => {s : S.Three τ.1.1 τ'.1.1 × S.Three τ.1.2.1 τ'.1.2.1 ×
        S.Three τ.1.2.2 τ'.1.2.2 //
          BimodCatB.IsInducedFunctor τ.2.toComposite τ'.2.toComposite s.1.1.toHom
            s.2.1.1.toHom s.2.2.1.toHom})
      (fun τ => (two τ.1.1, two τ.1.2.1, two τ.1.2.2))
      (fun s => (three s.1.1, three s.1.2.1, three s.1.2.2))) ∧
  (∀ {X Y : S.Obj} {C D E : S.One X Y} {M M' : S.Two C D} {N N' : S.Two D E}
    {Q Q' : S.Two C E} {c : CenteredBimod.Composite M.1 N.1 Q.1}
    {c' : CenteredBimod.Composite M'.1 N'.1 Q'.1} {J : Type (u + 1)} [Category.{u + 1} J]
    {Φ₁ : J ⥤ (M.1 ⟶ M'.1)} {Φ₂ : J ⥤ (N.1 ⟶ N'.1)} {Φ₃ : J ⥤ (Q.1 ⟶ Q'.1)}
    (h₁ : ∀ j, S.three (Φ₁.obj j)) (h₂ : ∀ j, S.three (Φ₂.obj j))
    (h₃ : ∀ j, S.three (Φ₃.obj j)),
    BimodCatB.IsInducedDiagram c.toComposite c'.toComposite
        (Φ₁ ⋙ CenteredBimod.toHomFunctor M.1 M'.1) (Φ₂ ⋙ CenteredBimod.toHomFunctor N.1 N'.1)
        (Φ₃ ⋙ CenteredBimod.toHomFunctor Q.1 Q'.1) →
      IsNaturalSpan
        ((curryMap ((W.homSpace (obj X) (obj Y)).compFirst (one C) (one D) (one E))).app
          (op ⦋1⦌))
        ((curryMap ((W.homSpace (obj X) (obj Y)).compSecond (one C) (one D) (one E))).app
          (op ⦋1⦌))
        ((curryMap ((W.homSpace (obj X) (obj Y)).compComposite (one C) (one D) (one E))).app
          (op ⦋1⦌))
        (T := J) (S := fun i j => i ⟶ j)
        (fun j => (objMap (homSpaceArrow _ (two M) (two M')) (three ⟨Φ₁.obj j, h₁ j⟩),
          objMap (homSpaceArrow _ (two N) (two N')) (three ⟨Φ₂.obj j, h₂ j⟩),
          objMap (homSpaceArrow _ (two Q) (two Q')) (three ⟨Φ₃.obj j, h₃ j⟩)))
        (fun s =>
          (objMap (homSpaceMap (homSpaceArrow _ (two M) (two M')) _ _)
              (four (Φ₁.map s)),
            objMap (homSpaceMap (homSpaceArrow _ (two N) (two N')) _ _)
              (four (Φ₂.map s)),
            objMap (homSpaceMap (homSpaceArrow _ (two Q) (two Q')) _ _)
              (four (Φ₃.map s))))) ∧
  (∀ {X Y : S.Obj} {C D : S.One X Y} (M N Q : S.Two C D),
    IsNaturalSpan
      (((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).compFirst (two M) (two N)
        (two Q))
      (((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).compSecond (two M) (two N)
        (two Q))
      (((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).compComposite (two M) (two N)
        (two Q))
      (T := S.Three M N × S.Three N Q) (S := fun p q => (p.1.1 ⟶ q.1.1) × (p.2.1 ⟶ q.2.1))
      (fun p => (three p.1, three p.2, three ⟨p.1.1 ≫ p.2.1, S.three_comp p.1.2 p.2.2⟩))
      (fun {p q} s => (four s.1, four s.2, four ((s.1 ▷ p.2.1) ≫ (q.1.1 ◁ s.2))))) ∧
  (∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g h : S.Three M N}
    (η : f.1 ⟶ g.1) (θ : g.1 ⟶ h.1), IsCompositeArrow _ (four η) (four θ) (four (η ≫ θ))) ∧
  (∀ X : S.Obj,
    IsEquivalentObj _ (one ⟨CentralAlg.regular X.1, S.one_regular X.2⟩) (W.idHom (obj X))) ∧
  (∀ {X Y : S.Obj} (C : S.One X Y),
    IsEquivalentObj _ (two ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩)
      ((W.homSpace (obj X) (obj Y)).idHom (one C))) ∧
  (∀ {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D),
    IsEquivalentObj _ (three ⟨𝟙 M.1, S.three_id M.2⟩)
      (((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).idHom (two M))) ∧
  ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N),
    IsEquivalentObj _ (four (𝟙 f.1))
      ((((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).idHom (three f))

end MatchesComposition


section MatchesProduct

variable (S : SubBrTens k) (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4)
  (obj : S.Obj → (A.obj (1 : ℕ)).Obj)
  (one : ∀ {X Y : S.Obj}, S.One X Y → ((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).Obj)
  (two : ∀ {X Y : S.Obj} {C D : S.One X Y},
    S.Two C D → (((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).Obj)
  (three : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D},
    S.Three M N → ((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
      (two M) (two N)).Obj)
  (four : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
    (f.1 ⟶ g.1) → (((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
      (two M) (two N)).homSpace (three f) (three g)).Obj)

/-- The symmetric monoidal product that `A` gives to labelled cells is that of `BrTens`, the
Deligne–Kelly product:
1. one family of identifications makes products of objects those of braided tensor categories and
   products of 1-morphisms those of central algebras, with the exchange of the two factors as
   symmetry;
2. in the spaces of all 1-morphisms, one family makes products of 2-morphisms those of centered
   bimodule categories;
3. in the spaces of all 2-morphisms, one family makes products of 3-morphisms those of bimodule
   functors;
4. in the spaces of all 3-morphisms, one family makes products of 4-morphisms those of bimodule
   transformations.

The relation speaks of any labels for the cells of any functor `A`. In a presentation
(`PrTensor.BrTensPresentation`) the functor `A` is moreover the Morita 4-category of algebras in
`Pr`, or a part of it, so that its coherence is inherited from `Pr`. So, if `A⟨1⟩` is complete, an
object or a morphism of dimension at most 3 is a monoidal product of two labelled ones if and only
if it is equivalent to the one labelled by their Deligne–Kelly product:
`PrTensor.BrTensPresentation.MatchesProduct.isTensorObj_iff`.

Convention: the predicate of the sentences on the monoidal product alone, on labels for cells; unit, cells and compositions are other clauses of `BrTensPresentation`. Products up to invertible cells, naturally, at every presentation of a Deligne–Kelly product; the symmetry exchanges the factors.

See more: brochier-jordan-snyder-dualizability p.43
See more: brochier-jordan-snyder-dualizability p.44
See more: brochier-jordan-snyder-dualizability p.5 -/
def BrTensPresentation.MatchesProduct : Prop :=
  (IsSymmetricTensorFamily A
    (T := Σ p : S.Obj × S.Obj × S.Obj, BrTensCat.Product p.1.1 p.2.1.1 p.2.2.1)
    (S := fun τ τ' => Σ s : S.One τ.1.1 τ'.1.1 × S.One τ.1.2.1 τ'.1.2.1 ×
      S.One τ.1.2.2 τ'.1.2.2, CentralAlg.Product s.1.1 s.2.1.1 τ.2 τ'.2 s.2.2.1)
    (B := Σ (p : S.Obj × S.Obj × S.Obj) (P : BrTensCat.Product p.1.1 p.2.1.1 p.2.2.1)
      (P' : BrTensCat.Product p.2.1.1 p.1.1 p.2.2.1), PLift (IsFlip P.functor P'.functor))
    (fun β => ⟨β.1, β.2.1⟩) (fun β => ⟨(β.1.2.1, β.1.1, β.1.2.2), β.2.2.1⟩)
    (fun τ => obj τ.1.1) (fun τ => obj τ.1.2.1) (fun τ => obj τ.1.2.2)
    (fun s => one s.1.1) (fun s => one s.1.2.1) (fun s => one s.1.2.2)
    (fun β => (A.obj (1 : ℕ)).idHom (obj β.1.2.1)) (fun β => (A.obj (1 : ℕ)).idHom (obj β.1.1))
    (fun β => (A.obj (1 : ℕ)).idHom (obj β.1.2.2))) ∧
  (∀ {X Y X' Y' XX YY : S.Obj} (PX : BrTensCat.Product X.1 X'.1 XX.1)
    (PY : BrTensCat.Product Y.1 Y'.1 YY.1),
    IsSymmetricTensorFamily (A ⋙ arrowsFunctor 3)
      (T := Σ p : S.One X Y × S.One X' Y' × S.One XX YY,
        CentralAlg.Product p.1.1 p.2.1.1 PX PY p.2.2.1)
      (S := fun τ τ' => Σ s : S.Two τ.1.1 τ'.1.1 × S.Two τ.1.2.1 τ'.1.2.1 ×
        S.Two τ.1.2.2 τ'.1.2.2, CenteredBimod.Product s.1.1 s.2.1.1 τ.2 τ'.2 s.2.2.1)
      (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun τ => objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (one τ.1.1))
      (fun τ => objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (one τ.1.2.1))
      (fun τ => objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (one τ.1.2.2))
      (fun s => objMap (homSpaceMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (two s.1.1))
      (fun s => objMap (homSpaceMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (two s.1.2.1))
      (fun s => objMap (homSpaceMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (two s.1.2.2))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim)) ∧
  (∀ {X Y X' Y' XX YY : S.Obj} {C D : S.One X Y} {C' D' : S.One X' Y'}
    {PX : BrTensCat.Product X.1 X'.1 XX.1} {PY : BrTensCat.Product Y.1 Y'.1 YY.1}
    {CC DD : S.One XX YY} (PC : CentralAlg.Product C.1 C'.1 PX PY CC.1)
    (PD : CentralAlg.Product D.1 D'.1 PX PY DD.1),
    IsSymmetricTensorFamily (A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2)
      (T := Σ p : S.Two C D × S.Two C' D' × S.Two CC DD,
        CenteredBimod.Product p.1.1 p.2.1.1 PC PD p.2.2.1)
      (S := fun τ τ' => {s : S.Three τ.1.1 τ'.1.1 × S.Three τ.1.2.1 τ'.1.2.1 ×
        S.Three τ.1.2.2 τ'.1.2.2 //
          BimodCatB.IsProductFunctor τ.2.toExternalProduct τ'.2.toExternalProduct s.1.1.toHom
            s.2.1.1.toHom s.2.2.1.toHom})
      (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun τ => objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (two τ.1.1))
      (fun τ => objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (two τ.1.2.1))
      (fun τ => objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (two τ.1.2.2))
      (fun s => objMap (homSpaceMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (three s.1.1))
      (fun s => objMap (homSpaceMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (three s.1.2.1))
      (fun s => objMap (homSpaceMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (three s.1.2.2))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim)) ∧
  (∀ {X Y X' Y' XX YY : S.Obj} {C D : S.One X Y} {C' D' : S.One X' Y'}
    {PX : BrTensCat.Product X.1 X'.1 XX.1} {PY : BrTensCat.Product Y.1 Y'.1 YY.1}
    {CC DD : S.One XX YY} {PC : CentralAlg.Product C.1 C'.1 PX PY CC.1}
    {PD : CentralAlg.Product D.1 D'.1 PX PY DD.1} {M N : S.Two C D} {M' N' : S.Two C' D'}
    {Q R : S.Two CC DD} (E : CenteredBimod.Product M.1 M'.1 PC PD Q.1)
    (E' : CenteredBimod.Product N.1 N'.1 PC PD R.1),
    IsSymmetricTensorFamily (A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
      (T := Σ p : S.Three M N × S.Three M' N' × S.Three Q R,
        {e : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct p.1.1.toHom
            p.2.1.1.toHom p.2.2.1.toHom //
          BimodCatB.IsProductVia E.toExternalProduct E'.toExternalProduct p.1.1.toHom
            p.2.1.1.toHom p.2.2.1.toHom e})
      (S := fun τ τ' => {s : (τ.1.1.1 ⟶ τ'.1.1.1) × (τ.1.2.1.1 ⟶ τ'.1.2.1.1) ×
        (τ.1.2.2.1 ⟶ τ'.1.2.2.1) //
          BimodCatB.IsProductTransformation E.toExternalProduct E'.toExternalProduct
            (F := τ.1.1.1.toHom) (F' := τ'.1.1.1.toHom) (G := τ.1.2.1.1.toHom)
            (G' := τ'.1.2.1.1.toHom) (H := τ.1.2.2.1.toHom) (H' := τ'.1.2.2.1.toHom)
            τ.2.1 τ'.2.1 s.1 s.2.1 s.2.2})
      (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun τ => objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (three τ.1.1))
      (fun τ => objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (three τ.1.2.1))
      (fun τ => objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (three τ.1.2.2))
      (fun s => objMap (homSpaceMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _)
            _ _) _ _) _ _) (four s.1.1))
      (fun s => objMap (homSpaceMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _)
            _ _) _ _) _ _) (four s.1.2.1))
      (fun s => objMap (homSpaceMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _)
            _ _) _ _) _ _) (four s.1.2.2))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim))

/-- The functions `obj`, `one`, `two`, `three` and `four` label the cells of the functor `A` by
those of the sub-4-category `S` of `BrTens`: `A` is a symmetric monoidal complete 4-fold Segal
space, the labels match the cells of `A⟨1⟩` and compose as in `BrTens`, with identities labelled by
identities, the category of vector spaces labels a unit object, and the monoidal product is the
Deligne–Kelly product in every dimension. -/
def BrTensPresentation.IsLabelling : Prop :=
  IsSymmetricMonoidalComplete A ∧
  BrTensPresentation.MatchesCells S (A.obj (1 : ℕ)) obj @one @two @three @four ∧
  BrTensPresentation.MatchesComposition S (A.obj (1 : ℕ)) obj @one @two @three @four ∧
  IsUnitObj A (obj ⟨BrTensCat.vect k, S.obj_vect⟩) ∧
  BrTensPresentation.MatchesProduct S A obj @one @two @three @four

end MatchesProduct

/-- An object of a sub-4-category as one of `BrTens`. -/
abbrev topObj {S : SubBrTens k} (X : S.Obj) : (⊤ : SubBrTens k).Obj :=
  ⟨X.1, trivial⟩

/-- A 1-morphism of a sub-4-category as one of `BrTens`. -/
abbrev topOne {S : SubBrTens k} {X Y : S.Obj} (C : S.One X Y) :
    (⊤ : SubBrTens k).One (topObj X) (topObj Y) :=
  ⟨C.1, trivial⟩

/-- A 2-morphism of a sub-4-category as one of `BrTens`. -/
abbrev topTwo {S : SubBrTens k} {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D) :
    (⊤ : SubBrTens k).Two (topOne C) (topOne D) :=
  ⟨M.1, trivial⟩

/-- A 3-morphism of a sub-4-category as one of `BrTens`. -/
abbrev topThree {S : SubBrTens k} {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    (F : S.Three M N) : (⊤ : SubBrTens k).Three (topTwo M) (topTwo N) :=
  ⟨F.1, trivial⟩

/-- The functor `A` is levelwise equivalent to the part of `BrTens` with the cells of `S`: to a
functor `B'`, labelled by the cells of `S`, with a map `F` to a functor `B`, labelled by all cells
of `BrTens`, which is the Morita 4-category of algebras with two compatible multiplications in the
symmetric monoidal 2-category `Pr` of locally presentable `k`-linear categories. The map `F` sends
every labelled cell to the one with the same label. -/
def IsPartOfBrTens (S : SubBrTens k) (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4) : Prop :=
  ∃ (B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4) (F : B' ⟶ B),
    ∃ obj one two three four obj' one' two' three' four',
    IsMoritaPr k 2 B ∧ IsLevelwiseEquivalent A B' ∧
    BrTensPresentation.IsLabelling ⊤ B obj @one @two @three @four ∧
    BrTensPresentation.IsLabelling S B' obj' @one' @two' @three' @four' ∧
    ∃ (h₀ : ∀ X : S.Obj, objMap (F.app (1 : ℕ)) (obj' X) = obj (topObj X))
      (h₁ : ∀ {X Y : S.Obj} (C : S.One X Y),
        objMap (homSpaceMapOfEq (F.app (1 : ℕ)) (h₀ X) (h₀ Y)) (one' C) = one (topOne C))
      (h₂ : ∀ {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D),
        objMap (homSpaceMapOfEq (homSpaceMapOfEq (F.app (1 : ℕ)) (h₀ X) (h₀ Y)) (h₁ C) (h₁ D))
          (two' M) = two (topTwo M))
      (h₃ : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N),
        objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq (F.app (1 : ℕ)) (h₀ X) (h₀ Y))
          (h₁ C) (h₁ D)) (h₂ M) (h₂ N)) (three' f) = three (topThree f)),
      ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N} (η : f.1 ⟶ g.1),
        objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq
          (F.app (1 : ℕ)) (h₀ X) (h₀ Y)) (h₁ C) (h₁ D)) (h₂ M) (h₂ N)) (h₃ f) (h₃ g))
            (four' η) = four (f := topThree f) (g := topThree g) η

set_option genInjectivity false in
/-- A presentation of a functor `A` from Segal's category `Γ` to 4-uple simplicial spaces as
the symmetric monoidal sub-4-category `S` of the Morita 4-category `BrTens` of braided tensor
categories over `k`.

The functor `A` is equivalent to the part with the cells of `S` of the Morita 4-category of algebras
with two compatible multiplications in the 2-category `Pr` of locally presentable `k`-linear
categories (`PrTensor.IsPartOfBrTens`). Its objects are labelled by the braided tensor categories of
`S`, its 1-morphisms by central algebras, its 2-morphisms by centered bimodule categories, its
3-morphisms by centered bimodule functors and its 4-morphisms by bimodule transformations
(`PrTensor.BrTensPresentation.IsLabelling`). The labels exhaust the cells of every dimension up to
equivalence (`PrTensor.BrTensPresentation.MatchesCells`), compose by relative Deligne–Kelly products
and by composition of functors and of transformations
(`PrTensor.BrTensPresentation.MatchesComposition`), and multiply by Deligne–Kelly products, with the
category of vector spaces as unit and the exchange of factors as symmetry
(`PrTensor.BrTensPresentation.MatchesProduct`).

The Morita 4-category of these algebras exists and is so labelled by all cells of `BrTens`
(`PrTensor.exists_brTensPresentation`, `PrTensor.IsMoritaPr.nonempty_brTensPresentation`), and any
two functors presented as `BrTens` are equivalent
(`PrTensor.BrTensPresentation.isLevelwiseEquivalent`).

The half-braidings of a central algebra are `F x ⊗ c ≅ c ⊗ F x`, as on p. 35. Definition 2.33 has
half-braidings `c ⊗ z ≅ z ⊗ c`; a central algebra between `X` and `Y` for that Drinfeld centre is
the multiplication opposite of one used here.

Convention: presented, not chosen: any functor equivalent to the source's Morita 4-category, or to the part of it with the cells of `S`, with labels for its cells; that one exists is a theorem, not part of the notion; `S` widens it to sub-4-categories, `S = ⊤` is BrTens; an `X`-`Y`-algebra goes from `X` to `Y`.

See more: standard textbooks
See more: brochier-jordan-snyder-dualizability p.8
See more: brochier-jordan-snyder-dualizability p.5 -/
structure BrTensPresentation (S : SubBrTens k) (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4) where
  /-- The object labelled by a braided tensor category. -/
  obj : S.Obj → (A.obj (1 : ℕ)).Obj
  /-- The 1-morphism labelled by a central algebra. -/
  one {X Y : S.Obj} : S.One X Y → ((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).Obj
  /-- The 2-morphism labelled by a centered bimodule category. -/
  two {X Y : S.Obj} {C D : S.One X Y} :
    S.Two C D → (((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).Obj
  /-- The 3-morphism labelled by a centered bimodule functor. -/
  three {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} :
    S.Three M N →
      ((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).Obj
  /-- The 4-morphism labelled by a bimodule transformation. -/
  four {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N} :
    (f.1 ⟶ g.1) →
      (((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).homSpace (three f) (three g)).Obj
  /-- The labels match the cells of `A`, their compositions and the monoidal product. -/
  isLabelling : BrTensPresentation.IsLabelling S A obj @one @two @three @four
  /-- The functor `A` is the part of the Morita 4-category with the cells of `S`. -/
  isPart : IsPartOfBrTens S A

namespace BrTensPresentation

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}

/-- The functor of a presentation is a symmetric monoidal complete 4-fold Segal space. -/
theorem monoidal (P : BrTensPresentation S A) : IsSymmetricMonoidalComplete A :=
  P.isLabelling.1

/-- The functor of a presentation is a symmetric monoidal 4-fold Segal space. -/
theorem symmetricMonoidal (P : BrTensPresentation S A) : IsSymmetricMonoidal A :=
  P.monoidal.1

/-- Every value of the functor of a presentation is a complete 4-fold Segal space. -/
theorem complete_values (P : BrTensPresentation S A) (m : SegalGamma) :
    IsCompleteNFoldSegal (A.obj m) :=
  P.monoidal.2 m

/-- The value at `⟨1⟩` of a presentation is a complete 4-fold Segal space. -/
theorem complete (P : BrTensPresentation S A) : IsCompleteNFoldSegal (A.obj (1 : ℕ)) :=
  P.complete_values _

/-- The unit object is the category of vector spaces. -/
theorem obj_vect (P : BrTensPresentation S A) :
    IsUnitObj A (P.obj ⟨BrTensCat.vect k, S.obj_vect⟩) :=
  P.isLabelling.2.2.2.1

/-- The monoidal product is the Deligne–Kelly product in every dimension. -/
theorem matchesProduct (P : BrTensPresentation S A) :
    MatchesProduct S A P.obj @P.one @P.two @P.three @P.four :=
  P.isLabelling.2.2.2.2

/-- Compositions and identities are those of the Morita 4-category. -/
theorem matchesComposition (P : BrTensPresentation S A) :
    MatchesComposition S (A.obj (1 : ℕ)) P.obj @P.one @P.two @P.three @P.four :=
  P.isLabelling.2.2.1

/-- The labels match the cells of the presented functor. -/
theorem matchesCells (P : BrTensPresentation S A) :
    MatchesCells S (A.obj (1 : ℕ)) P.obj @P.one @P.two @P.three @P.four :=
  P.isLabelling.2.1

/-- Every object is equivalent to the object of a braided tensor category. -/
theorem obj_essSurj (P : BrTensPresentation S A) :
    ∀ x : (A.obj (1 : ℕ)).Obj, ∃ X, IsEquivalentObj (A.obj (1 : ℕ)) (P.obj X) x :=
  P.matchesCells.1

/-- Every 1-morphism is equivalent to that of a central algebra. -/
theorem one_essSurj (P : BrTensPresentation S A) :
    ∀ {X Y : S.Obj} (x : ((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).Obj),
    ∃ C : S.One X Y, IsEquivalentObj _ (P.one C) x :=
  P.matchesCells.2.1

/-- Every 2-morphism is equivalent to that of a centered bimodule category. -/
theorem two_essSurj (P : BrTensPresentation S A) :
    ∀ {X Y : S.Obj} {C D : S.One X Y}
    (x : (((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D)).Obj),
    ∃ M : S.Two C D, IsEquivalentObj _ (P.two M) x :=
  P.matchesCells.2.2.1

/-- Every 3-morphism is equivalent to that of a centered bimodule functor. -/
theorem three_essSurj (P : BrTensPresentation S A) :
    ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    (x : ((((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D)).homSpace
      (P.two M) (P.two N)).Obj),
    ∃ f : S.Three M N, IsEquivalentObj _ (P.three f) x :=
  P.matchesCells.2.2.2.1

/-- Every 4-morphism lies in the path component of that of a bimodule transformation. -/
theorem four_surjective (P : BrTensPresentation S A) :
    ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N}
    (x : (((((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D)).homSpace
      (P.two M) (P.two N)).homSpace (P.three f) (P.three g)).Obj),
    ∃ η : f.1 ⟶ g.1, IsEquivalentObj _ (P.four η) x :=
  P.matchesCells.2.2.2.2.1

/-- Distinct bimodule transformations give 4-morphisms in distinct path components. -/
theorem four_injective (P : BrTensPresentation S A) :
    ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N}
    (η θ : f.1 ⟶ g.1), IsEquivalentObj _ (P.four η) (P.four θ) → η = θ :=
  P.matchesCells.2.2.2.2.2.1

/-- The spaces of 4-morphisms are homotopy discrete. -/
theorem four_discrete (P : BrTensPresentation S A) :
    ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f g : S.Three M N),
    IsHomotopyDiscrete
      (((((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D)).homSpace
        (P.two M) (P.two N)).homSpace (P.three f) (P.three g)).core :=
  P.matchesCells.2.2.2.2.2.2

/-- Composition along an object is the relative Deligne–Kelly tensor product, of
1-morphisms and of 2-morphisms, naturally. -/
theorem one_hcomp (P : BrTensPresentation S A) :
    ∀ (X Y Z : S.Obj),
    IsNaturalSpan ((A.obj (1 : ℕ)).compFirst (P.obj X) (P.obj Y) (P.obj Z))
      ((A.obj (1 : ℕ)).compSecond (P.obj X) (P.obj Y) (P.obj Z))
      ((A.obj (1 : ℕ)).compComposite (P.obj X) (P.obj Y) (P.obj Z))
      (T := Σ p : S.One X Y × S.One Y Z × S.One X Z,
        CentralAlg.Composite p.1.1 p.2.1.1 p.2.2.1)
      (S := fun τ τ' => Σ s : S.Two τ.1.1 τ'.1.1 × S.Two τ.1.2.1 τ'.1.2.1 ×
        S.Two τ.1.2.2 τ'.1.2.2, CenteredBimod.HComposite s.1.1 s.2.1.1 τ.2 τ'.2 s.2.2.1)
      (fun τ => (P.one τ.1.1, P.one τ.1.2.1, P.one τ.1.2.2))
      (fun s => (P.two s.1.1, P.two s.1.2.1, P.two s.1.2.2)) :=
  P.matchesComposition.1

/-- Composition of 3-morphisms along an object is the functor induced on relative
Deligne–Kelly tensor products: with the composites of centered bimodule categories along
the object, `three` of the functor that two centered bimodule functors induce on
composites is the composite of their arrows along the object, naturally, in the spaces of
all 2-morphisms between two objects. -/
theorem three_hinduced (P : BrTensPresentation S A) :
    ∀ {X Y Z : S.Obj} {C₁ D₁ : S.One X Y} {C₂ D₂ : S.One Y Z}
    {CC DD : S.One X Z} (cC : CentralAlg.Composite C₁.1 C₂.1 CC.1)
    (cD : CentralAlg.Composite D₁.1 D₂.1 DD.1),
    IsNaturalSpan ((curryMap ((A.obj (1 : ℕ)).compFirst
        (P.obj X) (P.obj Y) (P.obj Z))).app (op ⦋1⦌))
      ((curryMap ((A.obj (1 : ℕ)).compSecond (P.obj X) (P.obj Y) (P.obj Z))).app (op ⦋1⦌))
      ((curryMap ((A.obj (1 : ℕ)).compComposite (P.obj X) (P.obj Y) (P.obj Z))).app (op ⦋1⦌))
      (T := Σ p : S.Two C₁ D₁ × S.Two C₂ D₂ × S.Two CC DD,
        CenteredBimod.HComposite p.1.1 p.2.1.1 cC cD p.2.2.1)
      (S := fun τ τ' => {s : S.Three τ.1.1 τ'.1.1 × S.Three τ.1.2.1 τ'.1.2.1 ×
        S.Three τ.1.2.2 τ'.1.2.2 //
          CenteredBimod.IsHInducedFunctor τ.2 τ'.2 s.1.1 s.2.1.1 s.2.2.1})
      (fun τ => (objMap (homSpaceArrow _ (P.one C₁) (P.one D₁)) (P.two τ.1.1),
        objMap (homSpaceArrow _ (P.one C₂) (P.one D₂)) (P.two τ.1.2.1),
        objMap (homSpaceArrow _ (P.one CC) (P.one DD)) (P.two τ.1.2.2)))
      (fun s =>
        (objMap (homSpaceMap (homSpaceArrow _ (P.one C₁) (P.one D₁)) _ _) (P.three s.1.1),
          objMap (homSpaceMap (homSpaceArrow _ (P.one C₂) (P.one D₂)) _ _) (P.three s.1.2.1),
          objMap (homSpaceMap (homSpaceArrow _ (P.one CC) (P.one DD)) _ _) (P.three s.1.2.2))) :=
  P.matchesComposition.2.1

/-- Composition of 4-morphisms along an object is the transformation induced on relative
Deligne–Kelly tensor products: the 3-morphisms and the 4-morphisms of a diagram induced on
composites along an object are the composites along the object of those of the two
diagrams that induce it, naturally, in the spaces of all 3-morphisms between two objects. -/
theorem four_hcomposite (P : BrTensPresentation S A) :
    ∀ {X Y Z : S.Obj} {C₁ D₁ : S.One X Y} {C₂ D₂ : S.One Y Z} {CC DD : S.One X Z}
    {cC : CentralAlg.Composite C₁.1 C₂.1 CC.1} {cD : CentralAlg.Composite D₁.1 D₂.1 DD.1}
    {M M' : S.Two C₁ D₁} {N N' : S.Two C₂ D₂} {Q Q' : S.Two CC DD}
    {c : CenteredBimod.HComposite M.1 N.1 cC cD Q.1}
    {c' : CenteredBimod.HComposite M'.1 N'.1 cC cD Q'.1} {J : Type (u + 1)}
    [Category.{u + 1} J] {Φ₁ : J ⥤ (M.1 ⟶ M'.1)} {Φ₂ : J ⥤ (N.1 ⟶ N'.1)}
    {Φ₃ : J ⥤ (Q.1 ⟶ Q'.1)} (h₁ : ∀ j, S.three (Φ₁.obj j)) (h₂ : ∀ j, S.three (Φ₂.obj j))
    (h₃ : ∀ j, S.three (Φ₃.obj j)),
    CenteredBimod.IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃ →
      IsNaturalSpan
        ((curryMap ((curryMap ((A.obj (1 : ℕ)).compFirst
            (P.obj X) (P.obj Y) (P.obj Z))).app (op ⦋1⦌))).app
          (op ⦋1⦌))
        ((curryMap ((curryMap ((A.obj (1 : ℕ)).compSecond
            (P.obj X) (P.obj Y) (P.obj Z))).app (op ⦋1⦌))).app
          (op ⦋1⦌))
        ((curryMap ((curryMap ((A.obj (1 : ℕ)).compComposite
            (P.obj X) (P.obj Y) (P.obj Z))).app (op ⦋1⦌))).app
          (op ⦋1⦌))
        (T := J) (S := fun i j => i ⟶ j)
        (fun j =>
          (objMap (arrowsOver (homSpaceArrow _ (P.one C₁) (P.one D₁)) (P.two M) (P.two M'))
              (P.three ⟨Φ₁.obj j, h₁ j⟩),
            objMap (arrowsOver (homSpaceArrow _ (P.one C₂) (P.one D₂)) (P.two N) (P.two N'))
              (P.three ⟨Φ₂.obj j, h₂ j⟩),
            objMap (arrowsOver (homSpaceArrow _ (P.one CC) (P.one DD)) (P.two Q) (P.two Q'))
              (P.three ⟨Φ₃.obj j, h₃ j⟩)))
        (fun s =>
          (objMap (homSpaceMap (arrowsOver (homSpaceArrow _ (P.one C₁) (P.one D₁)) (P.two M)
              (P.two M')) _ _)
              (P.four (Φ₁.map s)),
            objMap (homSpaceMap (arrowsOver (homSpaceArrow _ (P.one C₂) (P.one D₂)) (P.two N)
              (P.two N')) _ _)
              (P.four (Φ₂.map s)),
            objMap (homSpaceMap (arrowsOver (homSpaceArrow _ (P.one CC) (P.one DD)) (P.two Q)
              (P.two Q')) _ _)
              (P.four (Φ₃.map s)))) :=
  P.matchesComposition.2.2.1

/-- Composition along a 1-morphism is the relative Deligne–Kelly tensor product, of
2-morphisms and of the functors induced by 3-morphisms, naturally. -/
theorem two_hcomp (P : BrTensPresentation S A) :
    ∀ {X Y : S.Obj} (C D E : S.One X Y),
    IsNaturalSpan (((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).compFirst
        (P.one C) (P.one D) (P.one E))
      (((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).compSecond (P.one C) (P.one D) (P.one E))
      (((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).compComposite (P.one C) (P.one D) (P.one E))
      (T := Σ p : S.Two C D × S.Two D E × S.Two C E,
        CenteredBimod.Composite p.1.1 p.2.1.1 p.2.2.1)
      (S := fun τ τ' => {s : S.Three τ.1.1 τ'.1.1 × S.Three τ.1.2.1 τ'.1.2.1 ×
        S.Three τ.1.2.2 τ'.1.2.2 //
          BimodCatB.IsInducedFunctor τ.2.toComposite τ'.2.toComposite s.1.1.toHom
            s.2.1.1.toHom s.2.2.1.toHom})
      (fun τ => (P.two τ.1.1, P.two τ.1.2.1, P.two τ.1.2.2))
      (fun s => (P.three s.1.1, P.three s.1.2.1, P.three s.1.2.2)) :=
  P.matchesComposition.2.2.2.1

/-- Composition of 4-morphisms along a 1-morphism is the transformation induced on
relative Deligne–Kelly tensor products: the 3-morphisms and the 4-morphisms of a diagram
induced on composites along a 1-morphism are the composites along the 1-morphism of those
of the two diagrams that induce it, naturally, in the spaces of all 3-morphisms between
two 1-morphisms. -/
theorem four_composite (P : BrTensPresentation S A) :
    ∀ {X Y : S.Obj} {C D E : S.One X Y} {M M' : S.Two C D} {N N' : S.Two D E}
    {Q Q' : S.Two C E} {c : CenteredBimod.Composite M.1 N.1 Q.1}
    {c' : CenteredBimod.Composite M'.1 N'.1 Q'.1} {J : Type (u + 1)} [Category.{u + 1} J]
    {Φ₁ : J ⥤ (M.1 ⟶ M'.1)} {Φ₂ : J ⥤ (N.1 ⟶ N'.1)} {Φ₃ : J ⥤ (Q.1 ⟶ Q'.1)}
    (h₁ : ∀ j, S.three (Φ₁.obj j)) (h₂ : ∀ j, S.three (Φ₂.obj j))
    (h₃ : ∀ j, S.three (Φ₃.obj j)),
    BimodCatB.IsInducedDiagram c.toComposite c'.toComposite
        (Φ₁ ⋙ CenteredBimod.toHomFunctor M.1 M'.1) (Φ₂ ⋙ CenteredBimod.toHomFunctor N.1 N'.1)
        (Φ₃ ⋙ CenteredBimod.toHomFunctor Q.1 Q'.1) →
      IsNaturalSpan
        ((curryMap (((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).compFirst (P.one C) (P.one D)
          (P.one E))).app (op ⦋1⦌))
        ((curryMap (((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).compSecond (P.one C) (P.one D)
          (P.one E))).app (op ⦋1⦌))
        ((curryMap (((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).compComposite (P.one C) (P.one D)
          (P.one E))).app (op ⦋1⦌))
        (T := J) (S := fun i j => i ⟶ j)
        (fun j => (objMap (homSpaceArrow _ (P.two M) (P.two M')) (P.three ⟨Φ₁.obj j, h₁ j⟩),
          objMap (homSpaceArrow _ (P.two N) (P.two N')) (P.three ⟨Φ₂.obj j, h₂ j⟩),
          objMap (homSpaceArrow _ (P.two Q) (P.two Q')) (P.three ⟨Φ₃.obj j, h₃ j⟩)))
        (fun s =>
          (objMap (homSpaceMap (homSpaceArrow _ (P.two M) (P.two M')) _ _)
              (P.four (Φ₁.map s)),
            objMap (homSpaceMap (homSpaceArrow _ (P.two N) (P.two N')) _ _)
              (P.four (Φ₂.map s)),
            objMap (homSpaceMap (homSpaceArrow _ (P.two Q) (P.two Q')) _ _)
              (P.four (Φ₃.map s)))) :=
  P.matchesComposition.2.2.2.2.1

/-- Composition along a 2-morphism is composition of functors, and with it horizontal
composition of transformations, naturally. -/
theorem three_hcomp (P : BrTensPresentation S A) :
    ∀ {X Y : S.Obj} {C D : S.One X Y} (M N Q : S.Two C D),
    IsNaturalSpan
      ((((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace
          (P.one C) (P.one D)).compFirst (P.two M)
        (P.two N) (P.two Q))
      ((((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace
          (P.one C) (P.one D)).compSecond (P.two M)
        (P.two N) (P.two Q))
      ((((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace
          (P.one C) (P.one D)).compComposite (P.two M)
        (P.two N) (P.two Q))
      (T := S.Three M N × S.Three N Q) (S := fun p q => (p.1.1 ⟶ q.1.1) × (p.2.1 ⟶ q.2.1))
      (fun p => (P.three p.1, P.three p.2, P.three ⟨p.1.1 ≫ p.2.1, S.three_comp p.1.2 p.2.2⟩))
      (fun {p q} s => (P.four s.1, P.four s.2, P.four ((s.1 ▷ p.2.1) ≫ (q.1.1 ◁ s.2)))) :=
  P.matchesComposition.2.2.2.2.2.1

/-- Composition of 4-morphisms is composition of transformations. -/
theorem four_comp (P : BrTensPresentation S A) :
    ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g h : S.Three M N}
    (η : f.1 ⟶ g.1) (θ : g.1 ⟶ h.1), IsCompositeArrow _ (P.four η) (P.four θ) (P.four (η ≫ θ)) :=
  P.matchesComposition.2.2.2.2.2.2.1

/-- The identity 1-morphism is the regular central algebra. -/
theorem one_regular (P : BrTensPresentation S A) :
    ∀ X : S.Obj,
    IsEquivalentObj _ (P.one ⟨CentralAlg.regular X.1, S.one_regular X.2⟩)
      ((A.obj (1 : ℕ)).idHom (P.obj X)) :=
  P.matchesComposition.2.2.2.2.2.2.2.1

/-- The identity 2-morphism is the identity centered bimodule category. -/
theorem two_regular (P : BrTensPresentation S A) :
    ∀ {X Y : S.Obj} (C : S.One X Y),
    IsEquivalentObj _ (P.two ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩)
      (((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).idHom (P.one C)) :=
  P.matchesComposition.2.2.2.2.2.2.2.2.1

/-- The identity 3-morphism is the identity functor. -/
theorem three_id (P : BrTensPresentation S A) :
    ∀ {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D),
    IsEquivalentObj _ (P.three ⟨𝟙 M.1, S.three_id M.2⟩)
      ((((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D)).idHom
        (P.two M)) :=
  P.matchesComposition.2.2.2.2.2.2.2.2.2.1

/-- The identity 4-morphism is the identity transformation. -/
theorem four_id (P : BrTensPresentation S A) :
    ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N),
    IsEquivalentObj _ (P.four (𝟙 f.1))
      (((((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D)).homSpace
        (P.two M) (P.two N)).idHom (P.three f)) :=
  P.matchesComposition.2.2.2.2.2.2.2.2.2.2

end BrTensPresentation

end PrTensor

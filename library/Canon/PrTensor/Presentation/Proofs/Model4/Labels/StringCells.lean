import Canon.PrTensor.Presentation.Proofs.Model4.Labels.DataCells

/-!
# The cells of cell data in the space of strings of grids

The strict cells of cell data among constant vertices are cells of the space of strings of grids
over one point.

## Main definitions

* `CellLabels4.stringObj`, `stringOne`, `stringTwo`, `stringThree`, `stringFour`: the cells.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace PrTensor

variable {k : Type u} [Field k] {S : SubBrTens k} {G : GridDiagram.{u + 1}}

variable (G) in
/-- Constant vertices over one point as points of the space of strings of grids. -/
abbrev GridDiagram.pointsToStrings : G.constantPoints.level 1 ⟶ G.stringSpace.level 1 :=
  (Functor.curry.map (constantInclusion G.stringSpace {2})).app (Canon.SegalGamma.mk 1)

namespace CellLabels4

variable (L : CellLabels4 S G)

/-- The object of a braided tensor category in the space of strings of grids. -/
abbrev stringObj (A : S.Obj) : (G.stringSpace.level 1).Object :=
  Object.map G.pointsToStrings (L.objCell A)

/-- The 1-morphism of a central algebra in the space of strings of grids. -/
abbrev stringOne {A B : S.Obj} (C : S.One A B) :
    (Hom (L.stringObj A) (L.stringObj B)).Object :=
  Object.map (mapHom G.pointsToStrings _ _) (L.oneCell C)

/-- The 2-morphism of a centered bimodule category in the space of strings of grids. -/
abbrev stringTwo {A B : S.Obj} {C D : S.One A B} (M : S.Two C D) :
    (Hom (L.stringOne C) (L.stringOne D)).Object :=
  Object.map (mapHom (mapHom G.pointsToStrings _ _) _ _) (L.twoCell M)

/-- The 3-morphism of a centered bimodule functor in the space of strings of grids. -/
abbrev stringThree {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} (F : S.Three M N) :
    (Hom (L.stringTwo M) (L.stringTwo N)).Object :=
  Object.map (mapHom (mapHom (mapHom G.pointsToStrings _ _) _ _) _ _) (L.threeCell F)

/-- The 4-morphism of a bimodule transformation in the space of strings of grids. -/
abbrev stringFour {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} {F F' : S.Three M N}
    (η : F.1 ⟶ F'.1) : (Hom (L.stringThree F) (L.stringThree F')).Object :=
  Object.map (mapHom (mapHom (mapHom (mapHom G.pointsToStrings _ _) _ _) _ _) _ _) (L.fourCell η)

/-- The vertex of an object. -/
theorem stringObj_eq (A : S.Obj) : L.stringObj A = objChain (L.obj A) :=
  constantInclusion_app _ _ _ (L.objCell A)

/-- The vertex of a 1-morphism. -/
theorem stringOne_val {A B : S.Obj} (C : S.One A B) : (L.stringOne C).1 = objChain (L.one C) :=
  constantInclusion_app _ _ _ (L.oneCell C).1

/-- The vertex of a 2-morphism. -/
theorem stringTwo_val {A B : S.Obj} {C D : S.One A B} (M : S.Two C D) :
    (L.stringTwo M).1.1 = objChain (L.two M) :=
  constantInclusion_app _ _ _ (L.twoCell M).1.1

/-- The vertex of a 3-morphism. -/
theorem stringThree_val {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} (F : S.Three M N) :
    (L.stringThree F).1.1.1 = objChain (L.three F) :=
  constantInclusion_app _ _ _ (L.threeCell F).1.1.1

/-- The vertex of a 4-morphism. -/
theorem stringFour_val {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} {F F' : S.Three M N}
    (η : F.1 ⟶ F'.1) : (L.stringFour η).1.1.1.1 = arrowChain (L.four η) :=
  constantInclusion_app _ _ _ (L.fourCell η).1.1.1.1

end CellLabels4

end BraidedDualizability.BrTensModel

end

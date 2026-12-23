import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ClassifiedTower
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.HomEnds
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictMap
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StringCells
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Points
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StageSpaces

/-!
# The cells in the replaced grids

The cells of cell data among constant vertices, pushed into the replaced grids, are the images of
the cells of the space of strings of grids under the maps of iterated morphisms of the replacement
and of the classification along the lengths of strings.

## Main definitions and results

* `GridDiagram.toReplacedStrings`, `GridDiagram.toReplacedGrids`: the two comparisons;
* `CellLabels4.towerCells`, `CellLabels4.map_constantPointMap_eq`.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace PrTensor

/-- Assignments of cells with the same underlying vertices are equal. -/
theorem StrictCells4.ext_vertices {k : Type u} [Field k] {S : SubBrTens k}
    {Y : GammaSpace.{u + 1} 4} {K L : StrictCells4 S Y} (h₀ : ∀ A, K.obj A = L.obj A)
    (h₁ : ∀ {A B : S.Obj} (C : S.One A B), (K.one C).1 = (L.one C).1)
    (h₂ : ∀ {A B : S.Obj} {C D : S.One A B} (M : S.Two C D), (K.two M).1.1 = (L.two M).1.1)
    (h₃ : ∀ {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} (F : S.Three M N),
      (K.three F).1.1.1 = (L.three F).1.1.1)
    (h₄ : ∀ {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} {F F' : S.Three M N}
      (η : F.1 ⟶ F'.1), (K.four η).1.1.1.1 = (L.four η).1.1.1.1) : K = L := by
  obtain ⟨o, a, b, c, d⟩ := K
  obtain ⟨o', a', b', c', d'⟩ := L
  obtain rfl : o = o' := funext h₀
  obtain rfl : @a = @a' := funext fun A ↦ funext fun B ↦ funext fun C ↦ Subtype.ext (h₁ C)
  obtain rfl : @b = @b' := funext fun A ↦ funext fun B ↦ funext fun C ↦ funext fun D ↦
    funext fun M ↦ Subtype.ext (Subtype.ext (h₂ M))
  obtain rfl : @c = @c' := funext fun A ↦ funext fun B ↦ funext fun C ↦ funext fun D ↦
    funext fun M ↦ funext fun N ↦ funext fun F ↦ Subtype.ext (Subtype.ext (Subtype.ext (h₃ F)))
  obtain rfl : @d = @d' := funext fun A ↦ funext fun B ↦ funext fun C ↦ funext fun D ↦
    funext fun M ↦ funext fun N ↦ funext fun F ↦ funext fun F' ↦ funext fun η ↦
      Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext (h₄ η))))
  rfl

/-- The vertex of the image of a 3-cell along a map is the image of its vertex. -/
theorem StrictCells4.map_three_val {k : Type u} [Field k] {S : SubBrTens k}
    {X Y : GammaSpace.{u + 1} 4} (K : StrictCells4 S X) (η : X ⟶ Y) {A B : S.Obj}
    {C D : S.One A B} {M N : S.Two C D} (F : S.Three M N) :
    ((K.map η).three F).1.1.1 =
      (η.app (Canon.SegalGamma.mk 1, op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj
        (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1)))))).app (op ⦋0⦌)
        (K.three F).1.1.1 :=
  rfl

/-- The vertex of the image of a 4-cell along a map is the image of its vertex. -/
theorem StrictCells4.map_four_val {k : Type u} [Field k] {S : SubBrTens k}
    {X Y : GammaSpace.{u + 1} 4} (K : StrictCells4 S X) (η : X ⟶ Y) {A B : S.Obj}
    {C D : S.One A B} {M N : S.Two C D} {F F' : S.Three M N} (a : F.1 ⟶ F'.1) :
    ((K.map η).four a).1.1.1.1 =
      (η.app (Canon.SegalGamma.mk 1, op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj
        (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌,
          (MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0))))))).app (op ⦋0⦌)
        (K.four a).1.1.1.1 :=
  rfl

/-- The vertex of the image of a morphism between objects is the image of its vertex. -/
theorem objectMap_mapHom_val {X Y : MultiSimplicialSpace.{u} 1} (F : X ⟶ Y)
    (x y : X.Object) (c : (Hom x y).Object) :
    (Object.map (mapHom F x y) c).1 =
      (F.app (op ((MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0)))).app (op ⦋0⦌) c.1 :=
  rfl

/-- The vertex of the image of a 1-morphism in a space of dimension four is the image of its
vertex. -/
theorem objectMap_mapHom_val_four {X Y : MultiSimplicialSpace.{u} 4} (F : X ⟶ Y)
    (x y : X.Object) (c : (Hom x y).Object) :
    (Object.map (mapHom F x y) c).1 =
      (F.app (op ((MultiSimplex.cons 3).obj (⦋1⦌, MultiSimplex.zero 3)))).app (op ⦋0⦌) c.1 :=
  rfl

/-- The vertex of the image of a 2-morphism in a space of dimension four is the image of its
vertex. -/
theorem objectMap_mapHom_mapHom_val_four {X Y : MultiSimplicialSpace.{u} 4} (F : X ⟶ Y)
    (x y : X.Object) (a b : (Hom x y).Object) (c : (Hom a b).Object) :
    (Object.map (mapHom (mapHom F x y) a b) c).1.1 =
      (F.app (op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj
        (⦋1⦌, MultiSimplex.zero 2))))).app (op ⦋0⦌) c.1.1 :=
  rfl

/-- A classified 1-morphism goes to the vertex it gives in the space. -/
theorem classifiedOne_object {X W : MultiSimplicialSpace.{u} 4}
    [∀ l, SSet.Quasicategory ((directionVertices 2 X).obj l)]
    [∀ (a b : X.Object) l, SSet.Quasicategory ((directionVertices 1 (Hom a b)).obj l)]
    (v : classify 2 X ⟶ W) {x y : X.Object} (c : (Hom x y).Object)
    (w : ((classify 2 X).obj (op ((MultiSimplex.cons 3).obj (⦋1⦌, MultiSimplex.zero 3)))) _⦋0⦌)
    (hw : w.1 = ihomVertex (selfSimplex 2 (k := (MultiSimplex.cons 3).obj
      (⦋1⦌, MultiSimplex.zero 3)) c.1)) :
    (Object.map (classifiedOne v x y) (classifyObject 1 c)).1 =
      (v.app (op ((MultiSimplex.cons 3).obj (⦋1⦌, MultiSimplex.zero 3)))).app (op ⦋0⦌) w :=
  classifiedOne_app_zero v x y (k := MultiSimplex.zero 3) (classifyObject 1 c) c
    (congrArg ihomVertex (selfSimplex_object 1 c).symm) w hw

/-- A classified 2-morphism goes to the vertex it gives in the space. -/
theorem classifiedTwo_object {X W : MultiSimplicialSpace.{u} 4}
    [∀ l, SSet.Quasicategory ((directionVertices 2 X).obj l)]
    [∀ (a b : X.Object) l, SSet.Quasicategory ((directionVertices 1 (Hom a b)).obj l)]
    [∀ (a b : X.Object) (f g : (Hom a b).Object) l,
      SSet.Quasicategory ((directionVertices 0 (Hom f g)).obj l)]
    (v : classify 2 X ⟶ W) {x y : X.Object} {M N : (Hom x y).Object} (c : (Hom M N).Object)
    (w : ((classify 2 X).obj (op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj
      (⦋1⦌, MultiSimplex.zero 2))))) _⦋0⦌)
    (hw : w.1 = ihomVertex (selfSimplex 2 (k := (MultiSimplex.cons 3).obj (⦋1⦌,
      (MultiSimplex.cons 2).obj (⦋1⦌, MultiSimplex.zero 2))) c.1.1)) :
    (Object.map (classifiedTwo v x y M N) (classifyObject 0 c)).1.1 =
      (v.app (op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj
        (⦋1⦌, MultiSimplex.zero 2))))).app (op ⦋0⦌) w :=
  classifiedTwo_app_zero v x y M N (k := MultiSimplex.zero 2) (classifyObject 0 c) c
    (congrArg ihomVertex (selfSimplex_object 0 c).symm) w hw

/-- A classified 4-morphism goes to the vertex it gives in the space. -/
theorem classifiedFour_app_zero {X W : MultiSimplicialSpace.{u} 4}
    [∀ l, SSet.Quasicategory ((directionVertices 2 X).obj l)]
    [∀ (a b : X.Object) l, SSet.Quasicategory ((directionVertices 1 (Hom a b)).obj l)]
    [∀ (a b : X.Object) (f g : (Hom a b).Object) l,
      SSet.Quasicategory ((directionVertices 0 (Hom f g)).obj l)]
    (v : classify 2 X ⟶ W) {x y : X.Object} {M N : (Hom x y).Object} (hX : IsInjectivelyFibrant X)
    {f g : (Hom M N).Object} {a b : (Hom f g).Object} (c : (Hom a b).Object)
    (w : ((classify 2 X).obj (op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj
      (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌,
        (MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0))))))) _⦋0⦌)
    (hw : w.1 = ihomVertex (selfSimplex 2 (k := (MultiSimplex.cons 3).obj (⦋1⦌,
      (MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌,
        (MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0))))) c.1.1.1.1)) :
    (Object.map (mapHom (classifiedThree v x y M N hX f g) a b) c).1.1.1.1 =
      (v.app (op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj (⦋1⦌,
        (MultiSimplex.cons 1).obj (⦋1⦌,
          (MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0))))))).app (op ⦋0⦌) w := by
  refine (congrArg (fun z ↦ z.1.1.1)
    (objectMap_mapHom_val (classifiedThree v x y M N hX f g) a b c)).trans ?_
  exact classifiedThree_app_zero v x y M N hX f g
    (k := (MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0)) c.1 w hw

/-- A classified 3-morphism between objects goes to the vertex it gives in the space. -/
theorem classifiedThree_object {X W : MultiSimplicialSpace.{u} 4}
    [∀ l, SSet.Quasicategory ((directionVertices 2 X).obj l)]
    [∀ (a b : X.Object) l, SSet.Quasicategory ((directionVertices 1 (Hom a b)).obj l)]
    [∀ (a b : X.Object) (f g : (Hom a b).Object) l,
      SSet.Quasicategory ((directionVertices 0 (Hom f g)).obj l)]
    (v : classify 2 X ⟶ W) {x y : X.Object} {M N : (Hom x y).Object} (hX : IsInjectivelyFibrant X)
    {f g : (Hom M N).Object} (c : (Hom f g).Object)
    (w : ((classify 2 X).obj (op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj
      (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1)))))) _⦋0⦌)
    (hw : w.1 = ihomVertex (selfSimplex 2 (k := (MultiSimplex.cons 3).obj (⦋1⦌,
      (MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌,
        MultiSimplex.zero 1)))) c.1.1.1)) :
    (Object.map (classifiedThree v x y M N hX f g) c).1.1.1 =
      (v.app (op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj (⦋1⦌,
        (MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1)))))).app (op ⦋0⦌) w :=
  classifiedThree_app_zero v x y M N hX f g (k := MultiSimplex.zero 1) c w hw

namespace GridDiagram

variable (G : GridDiagram.{u + 1})

/-- The strings of grids over one point in their replacement. -/
abbrev toReplacedStrings : G.stringSpace.level 1 ⟶ G.replacedStrings.level 1 :=
  pointComparison (InjectiveReplacement.unit G.stringSpace)

/-- The classified replaced strings over one point in the replaced grids. -/
abbrev toReplacedGrids :
    MultiSimplicialSpace.classify 2 (G.replacedStrings.level 1) ⟶ G.replacedGrids.level 1 :=
  Universe.GammaSpace.levelComparison 2 G.replacedStrings 1
    (InjectiveReplacement.unit G.gridSpace)

/-- The image of a constant vertex over one point in the replaced grids. -/
theorem exists_constantPointMap_app {k : MultiSimplex 4}
    (x : (Canon.GammaSpace.constantPart (vertexDiagram G.stringSpace) {2}).obj
      (Canon.SegalGamma.mk 1, op k)) :
    ∃ w : ((MultiSimplicialSpace.classify 2 (G.replacedStrings.level 1)).obj (op k)) _⦋0⦌,
      w.1 = ihomVertex (selfSimplex 2 (X := G.replacedStrings.level 1)
        ((G.toReplacedStrings.app (op k)).app (op ⦋0⦌)
          ((G.pointsToStrings.app (op k)).app (op ⦋0⦌) x))) ∧
      (G.constantPointMap.app (Canon.SegalGamma.mk 1, op k)).app (op ⦋0⦌) x =
        (G.toReplacedGrids.app (op k)).app (op ⦋0⦌) w :=
  ⟨(G.classifiedPointMap.app (Canon.SegalGamma.mk 1, op k)).app (op ⦋0⦌) x,
    congrArg Subtype.val (ofVertices_app_zero
      (X := (GammaSpace.classify 2 G.replacedStrings).obj (Canon.SegalGamma.mk 1, op k)) _ x), rfl⟩

end GridDiagram

namespace CellLabels4

variable {k : Type u} [Field k] {S : SubBrTens k} {G : GridDiagram.{u + 1}} (L : CellLabels4 S G)
  [∀ l, SSet.Quasicategory ((directionVertices 2 (G.replacedStrings.level 1)).obj l)]
  [∀ (x y : (G.replacedStrings.level 1).Object) l,
    SSet.Quasicategory ((directionVertices 1 (Hom x y)).obj l)]
  [∀ (x y : (G.replacedStrings.level 1).Object) (f g : (Hom x y).Object) l,
    SSet.Quasicategory ((directionVertices 0 (Hom f g)).obj l)]
  (hX : IsInjectivelyFibrant (G.replacedStrings.level 1))

/-- The images of the cells of the space of strings of grids in the replaced grids. -/
def towerCells : StrictCells4 S G.replacedGrids where
  obj A := Object.map G.toReplacedGrids
    (classifyObject 2 (Object.map G.toReplacedStrings (L.stringObj A)))
  one C := Object.map (classifiedOne G.toReplacedGrids _ _)
    (classifyObject 1 (Object.map (mapHom G.toReplacedStrings _ _) (L.stringOne C)))
  two M := Object.map (classifiedTwo G.toReplacedGrids _ _ _ _)
    (classifyObject 0 (Object.map (mapHom (mapHom G.toReplacedStrings _ _) _ _) (L.stringTwo M)))
  three F := Object.map (classifiedThree G.toReplacedGrids _ _ _ _ hX _ _)
    (Object.map (mapHom (mapHom (mapHom G.toReplacedStrings _ _) _ _) _ _) (L.stringThree F))
  four η := Object.map (mapHom (classifiedThree G.toReplacedGrids _ _ _ _ hX _ _) _ _)
    (Object.map (mapHom (mapHom (mapHom (mapHom G.toReplacedStrings _ _) _ _) _ _) _ _)
      (L.stringFour η))

/-- The cells pushed into the replaced grids are the images of those of the strings of grids. -/
theorem map_constantPointMap_eq :
    L.cells.map G.constantPointMap = L.towerCells hX := by
  refine StrictCells4.ext_vertices (fun A ↦ ?_) (fun C ↦ ?_) (fun M ↦ ?_) (fun F ↦ ?_)
    (fun η ↦ ?_)
  · obtain ⟨w, hw, e⟩ := G.exists_constantPointMap_app (L.objCell A)
    refine e.trans (congrArg ((G.toReplacedGrids.app _).app (op ⦋0⦌)) (Subtype.ext (hw.trans ?_)))
    exact congrArg ihomVertex (selfSimplex_object 2 _)
  · obtain ⟨w, hw, e⟩ := G.exists_constantPointMap_app (L.oneCell C).1
    let c := Object.map (mapHom G.toReplacedStrings _ _) (L.stringOne C)
    have h := classifiedOne_object G.toReplacedGrids c w hw
    exact ((objectMap_mapHom_val_four _ _ _ _).trans e).trans h.symm
  · obtain ⟨w, hw, e⟩ := G.exists_constantPointMap_app (L.twoCell M).1.1
    let c := Object.map (mapHom (mapHom G.toReplacedStrings _ _) _ _) (L.stringTwo M)
    have h := classifiedTwo_object G.toReplacedGrids c w hw
    exact ((objectMap_mapHom_mapHom_val_four _ _ _ _ _ _).trans e).trans h.symm
  · obtain ⟨w, hw, e⟩ := G.exists_constantPointMap_app (L.threeCell F).1.1.1
    let c := Object.map (mapHom (mapHom (mapHom G.toReplacedStrings _ _) _ _) _ _)
      (L.stringThree F)
    have h := classifiedThree_object G.toReplacedGrids hX c w hw
    exact (StrictCells4.map_three_val L.cells G.constantPointMap F).trans (e.trans h.symm)
  · obtain ⟨w, hw, e⟩ := G.exists_constantPointMap_app (L.fourCell η).1.1.1.1
    let c := Object.map (mapHom (mapHom (mapHom (mapHom G.toReplacedStrings _ _) _ _) _ _) _ _)
      (L.stringFour η)
    have h := classifiedFour_app_zero G.toReplacedGrids hX c w hw
    exact (StrictCells4.map_four_val L.cells G.constantPointMap η).trans (e.trans h.symm)

end CellLabels4

end BraidedDualizability.BrTensModel

end

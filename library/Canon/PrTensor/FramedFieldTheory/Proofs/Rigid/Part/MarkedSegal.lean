/-
Valid and good marked cells are tested at the Segal maps.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedFaces
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RowPointings
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.MarkedInvariance
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.MarkedProducts
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Predicates

/-!
# Marked cells and the Segal maps

A marked 1-cell at `⟨m⟩` has one pointing of its 1-morphism, and the marking of each of its images
at `⟨1⟩` is the image of this pointing. The same holds for the two sides of a marked 2-cell. As
cells with given pointings are tested at the Segal maps, so are the classes of marked cells.

* `BraidedDualizability.RigidField.exists_pointing_markClassAt`: the pointing.
* `BraidedDualizability.RigidField.mem_validMarked_of_segal`, `mem_goodMarked_of_segal`: the
  tests at the Segal maps.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FramedPart

section Vertex

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {m : SegalGamma} {a : ℕ}
  (hA : ∀ m, IsNUpleSegal (A.obj m))
  (x : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj ((m, op ⦋a⦌), op ⦋0⦌))

/-- The evaluation of the family of a vertex at the point. -/
abbrev vertexEval :=
  FFT.FamilyObj.evalMap (P := (readingFamilies hA).obj (vertexElement x)) (cellsRows hA m)
    (cellsColumns hA m) FFT.pointVertexZero

/-- The chain of the family of a vertex. -/
abbrev vertexChain :=
  (FFT.FamilyObj.toChain.obj ((readingFamilies hA).obj (vertexElement x))).data

/-- The pointed simplex of a vertex is the evaluation of its family. -/
theorem valueSimplex_eq_image :
    valueSimplex x hA = (((readingFamilies hA).obj (vertexElement x)).family.pointed
      (isMarked_pinned ((readingFamilies hA).obj (vertexElement x)).row
        ((readingFamilies hA).obj (vertexElement x)).column)).image
      (vertexEval hA x) OrderHom.id := rfl

/-- The evaluated points are those of the pointed simplex. -/
theorem edge_vertexEval_point (i : Fin (a + 1)) :
    ((vertexEval hA x).arr ((vertexChain hA x).point i)).edge = (valueSimplex x hA).point i := by
  rw [valueSimplex_eq_image]
  rfl

/-- The evaluated 1-morphisms of a family are the edges of its evaluated simplex. -/
theorem edge_evalMap_arr {P : FFT.FamilyObj.{u}} (hr : ∀ a, IsSegalSpace (P.space.obj a))
    (hc : ∀ b, IsSegalSpace (P.space ⋙ (CategoryTheory.evaluation _ _).obj b)) (v : P.param _⦋0⦌)
    (i j : Fin (P.length + 1)) (hij : i ≤ j) :
    ((FFT.FamilyObj.evalMap hr hc v).arr ((FFT.FamilyObj.toChain.obj P).data.arr i j hij)).edge =
      edgeOf _ (((P.family.pointed (isMarked_pinned P.row P.column)).image
        (FFT.FamilyObj.evalMap hr hc v) OrderHom.id)).simplex i j :=
  (IsPinned.mapPoint_edgeOf _ _ _ _).trans (FFT.PointedSimplex.image_edge _ _ OrderHom.id hij)

/-- The evaluated 1-morphisms are the edges of the pointed simplex. -/
theorem edge_vertexEval_arr (i j : Fin (a + 1)) (hij : i ≤ j) :
    ((vertexEval hA x).arr ((vertexChain hA x).arr i j hij)).edge =
      edgeOf _ (valueSimplex x hA).simplex i j := by
  rw [valueSimplex_eq_image]
  exact edge_evalMap_arr (P := (readingFamilies hA).obj (vertexElement x)) (cellsRows hA m)
    (cellsColumns hA m) FFT.pointVertexZero i j hij

/-- The pointing of a marked vertex is the evaluated pointing of its marking. -/
theorem markPointing_vertex (u : (vertexChain hA x).Marking) (i j : Fin (a + 1)) (hij : i ≤ j)
    {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} (G : MarkMap (cellsMarked hA m) h) :
    HoPoint.arrow (FFT.mapPointing G (markPointing hA x u FFT.pointVertexZero i j hij)) =
      HoPoint.arrow (FFT.mapPointing G
        (FFT.mapPointing (vertexEval hA x) (u.pointing i j hij))) := by
  unfold markPointing
  with_reducible rfl

end Vertex

section Image

variable {n : ℕ} {J : Type} [SmallCategory J] {B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {F : (simplices (rowObjects B)).Elements ⥤ Type u}
  (hp : ∀ x, IsCovering ((markingsProj F).app x)) {j j' : J} {K : Fin (n + 2) → SimplexCategory}

omit hp in
/-- The map of marked simplices along a map of the diagram. -/
theorem markings_map_app {x y : J × SimplexCategoryᵒᵖ} (g : x ⟶ y) (d : SimplexCategoryᵒᵖ)
    (s : ((markings F).obj x).obj d) :
    ((markings F).map g).app d s = (markedSimplices F).map (Prod.mkHom g (𝟙 d)) s := rfl

/-- The marking of a face of an image is the moved marking. -/
theorem cellMark_markings_image (φ : j ⟶ j')
    (w : (((markedPart B (markingsProj F)).obj j).obj (op K)) _⦋0⦌) (v : Fin ((K 1).len + 1)) :
    cellMark hp ((((markedPart B (markingsProj F)).map φ).app (op K)).app (op ⦋0⦌) w) v =
      (markedSimplices F).map (Prod.mkHom (Prod.mkHom φ (𝟙 (K 0)).op) (𝟙 (op ⦋0⦌)))
        (cellMark hp w v) := by
  have h := cellMark_map (p := markingsProj F) hp φ (𝟙 K) v (fun l => Category.comp_id _) w
  rw [op_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h.trans (markings_map_app (F := F) (Prod.mkHom φ (𝟙 (K 0)).op) (op ⦋0⦌)
    (cellMark hp w v))

end Image

section Face

variable {n b : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {m : SegalGamma}

/-- The marking of a face, as a marked vertex over the restricted cell, and its images. -/
theorem exists_markedVertex_rowCell (hA : ∀ m, IsNUpleSegal (A.obj m))
    (hp : ∀ x, IsCovering ((markingsProj (readingMarks (τ := τ) hA)).app x))
    (w : (((markedPart (repointed A (pointingTarget τ))
      (markingsProj (readingMarks (τ := τ) hA))).obj m).obj (op (cellIndex n ⦋1⦌ ⦋b⦌))) _⦋0⦌)
    (v : Fin (b + 1)) :
    ∃ (x : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj
        ((m, op ⦋1⦌), op ⦋0⦌)) (u : (readingMarks hA).obj (vertexElement x)),
      rowCell x = restrictPoint (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ v)
          ((((markedPartι (repointed A (pointingTarget τ))
            (markingsProj (readingMarks (τ := τ) hA))).app m).app
              (op (cellIndex n ⦋1⦌ ⦋b⦌))).app (op ⦋0⦌) w) ∧
        ∀ {m' : SegalGamma} (φ : m ⟶ m'),
          markArrow (x := ((m', op (cellIndex n ⦋1⦌ ⦋b⦌ 0)), op ⦋0⦌)) hA
              (cellMark hp ((((markedPart (repointed A (pointingTarget τ))
                (markingsProj (readingMarks (τ := τ) hA))).map φ).app
                  (op (cellIndex n ⦋1⦌ ⦋b⦌))).app (op ⦋0⦌) w) v)
              FFT.pointVertexZero (0 : Fin 2) 1 (Fin.zero_le _) =
            HoPoint.arrow (FFT.mapPointing (cellsImage hA φ)
              (markPointing hA x u FFT.pointVertexZero (0 : Fin 2) 1 (Fin.zero_le _))) := by
  let s : (markedSimplices (readingMarks (τ := τ) hA)).obj ((m, op ⦋1⦌), op ⦋0⦌) :=
    cellMark (K := cellIndex n ⦋1⦌ ⦋b⦌) hp w v
  refine ⟨s.1, s.2, rowCell_cellMark hp w v, fun {m'} φ => ?_⟩
  refine (congrArg (fun t => markArrow (x := ((m', op (cellIndex n ⦋1⦌ ⦋b⦌ 0)), op ⦋0⦌)) hA t
    FFT.pointVertexZero (0 : Fin 2) 1 (Fin.zero_le _))
      (cellMark_markings_image (K := cellIndex n ⦋1⦌ ⦋b⦌) hp φ w v)).trans ?_
  exact markArrow_map hA (Prod.mkHom (Prod.mkHom φ (𝟙 ⦋1⦌).op) (𝟙 (op ⦋0⦌))) s.1 s.2
    FFT.pointVertexZero 0 1 _

end Face

section Named

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {e : (A.obj (0 : ℕ)).Obj} {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e}
  (hA : ∀ m, IsNUpleSegal (A.obj m))
  (hp : ∀ x, IsCovering ((markingsProj (readingMarks (τ := τ) hA)).app x))
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  (hC : C = markedPart (repointed A (pointingTarget τ))
    (markingsProj (readingMarks (τ := τ) hA)))
  {m : SegalGamma}

/-- The marking of a face, as a marked vertex with the objects and the pin of the restricted
cell, and its images, over any names of the marked part. -/
theorem exists_markedVertex_faceArrow {b : ℕ}
    (w : ((C.obj m).obj (op (cellIndex n ⦋1⦌ ⦋b⦌))) _⦋0⦌) (v : Fin (b + 1))
    (T : Q ⟶ A ⋙ objectSpace (n + 1)) (hT : T = pointingTarget τ) (ι : C ⟶ repointed A T)
    (hι : HEq ι (markedPartι (repointed A (pointingTarget τ))
      (markingsProj (readingMarks (τ := τ) hA))))
    (z : (((repointed A T).obj m).obj (op (cellIndex n ⦋1⦌ ⦋b⦌))) _⦋0⦌)
    (hz : z = ((ι.app m).app (op (cellIndex n ⦋1⦌ ⦋b⦌))).app (op ⦋0⦌) w) :
    ∃ (x : (simplices (rowObjects (n := n) (repointed A (pointingTarget τ)))).obj
        ((m, op ⦋1⦌), op ⦋0⦌)) (u : (readingMarks hA).obj (vertexElement x)),
      (∀ i, repointedObject (rowCell x) i = repointedObject z i) ∧
        repointedPin (rowCell x) =
          repointedPin (restrictPoint (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ v) z) ∧
        ∀ {m' : SegalGamma} (φ : m ⟶ m'),
          faceArrow hA hp hC (K := cellIndex n ⦋1⦌ ⦋b⦌)
              (((C.map φ).app (op (cellIndex n ⦋1⦌ ⦋b⦌))).app (op ⦋0⦌) w) v (0 : Fin 2) 1
              (Fin.zero_le _) =
            HoPoint.arrow (FFT.mapPointing (cellsImage hA φ)
              (markPointing hA x u FFT.pointVertexZero (0 : Fin 2) 1 (Fin.zero_le _))) := by
  subst hC hT
  obtain rfl := eq_of_heq hι
  subst hz
  obtain ⟨x, u, hx, hu⟩ := exists_markedVertex_rowCell hA hp w v
  exact ⟨x, u, fun i => (congrArg (fun t => repointedObject t i) hx).trans
    (repointedObject_restrictPoint (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ v) _ i),
    congrArg repointedPin hx, hu⟩

end Named

section Four

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4}
  {e : (A.obj (0 : ℕ)).Obj} {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e}
  (hA : ∀ m, IsNUpleSegal (A.obj m))
  (hp : ∀ x, IsCovering ((markingsProj (readingMarks (τ := τ) hA)).app x))
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4}
  (hC : C = markedPart (n := 2) (repointed A (pointingTarget τ))
    (markingsProj (readingMarks (τ := τ) hA)))
  {m : SegalGamma}

/-- The marking of a face, as a marked vertex with the objects and the pin of the restricted
cell, and its images, over any names of the marked part of a 4-fold space. -/
theorem exists_markedVertex_faceArrowFour {b : ℕ}
    (w : ((C.obj m).obj (op (cellIndex 2 ⦋1⦌ ⦋b⦌))) _⦋0⦌) (v : Fin (b + 1))
    (T : Q ⟶ A ⋙ objectSpace (2 + 1)) (hT : T = pointingTarget τ) (ι : C ⟶ repointed A T)
    (hι : HEq ι (markedPartι (n := 2) (repointed A (pointingTarget τ))
      (markingsProj (readingMarks (τ := τ) hA))))
    (z : (((repointed A T).obj m).obj (op (cellIndex 2 ⦋1⦌ ⦋b⦌))) _⦋0⦌)
    (hz : z = ((ι.app m).app (op (cellIndex 2 ⦋1⦌ ⦋b⦌))).app (op ⦋0⦌) w) :
    ∃ (x : (simplices (rowObjects (n := 2) (repointed A (pointingTarget τ)))).obj
        ((m, op ⦋1⦌), op ⦋0⦌)) (u : (readingMarks hA).obj (vertexElement x)),
      (∀ i, repointedObject (rowCell x) i = repointedObject z i) ∧
        repointedPin (rowCell x) =
          repointedPin (restrictPoint (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ v) z) ∧
        ∀ {m' : SegalGamma} (φ : m ⟶ m'),
          faceArrowFour hA hp hC (K := cellIndex 2 ⦋1⦌ ⦋b⦌)
              (((C.map φ).app (op (cellIndex 2 ⦋1⦌ ⦋b⦌))).app (op ⦋0⦌) w) v (0 : Fin 2) 1
              (Fin.zero_le _) =
            HoPoint.arrow (FFT.mapPointing (cellsImage hA φ)
              (markPointing hA x u FFT.pointVertexZero (0 : Fin 2) 1 (Fin.zero_le _))) :=
  exists_markedVertex_faceArrow (n := 2) hA hp hC w v T hT ι hι z hz

end Four

end BraidedDualizability.FramedPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}
  {hA : IsSymmetricMonoidal A} {m : ℕ}

/-- The pointed cell under a marked cell at `⟨m⟩`. -/
abbrev baseCell {a b : ℕ}
    (w : (((markedSpace P hP R hA).obj (m : SegalGamma)).obj
      (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    (((pointed P hP R).obj (m : SegalGamma)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌ :=
  (((markedSpaceι P hP R hA).app (m : SegalGamma)).app (op (cellIndex 2 ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) w

/-- The image of a marked cell at `⟨1⟩`. -/
abbrev markedImage {K : Fin 4 → SimplexCategory} (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    (w : (((markedSpace P hP R hA).obj (m : SegalGamma)).obj (op K)) _⦋0⦌) :
    (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op K)) _⦋0⦌ :=
  (((markedSpace P hP R hA).map φ).app (op K)).app (op ⦋0⦌) w

/-- The cell under an image is the image of the cell under. -/
theorem underCell_markedImage {a b : ℕ} (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    (w : (((markedSpace P hP R hA).obj (m : SegalGamma)).obj
      (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    underCell P hP R hA (K := cellIndex 2 ⦋a⦌ ⦋b⦌) (markedImage φ w) = imageOf φ (baseCell w) :=
  congrArg (fun t => (t.app (op (cellIndex 2 ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) w)
    ((markedSpaceι P hP R hA).naturality φ)

/-- A 1-cell is its own restriction. -/
theorem restrictPoint_arrShape
    (z : (((pointed P hP R).obj (m : SegalGamma)).obj (op arrShape)) _⦋0⦌) :
    restrictPoint (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) z = z := by
  have e : cellIndexMap 2 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 arrShape := by
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
    exact CategoryTheory.Functor.map_id _ _
  rw [restrictPoint, e, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The 1-morphism of a 1-cell as that of its restriction. -/
theorem cellArr_edge_restrict
    (z : (((pointed P hP R).obj (m : SegalGamma)).obj (op arrShape)) _⦋0⦌) :
    (cellArr z).edge =
      repointedPin (restrictPoint (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) z) :=
  (congrArg repointedPin (restrictPoint_arrShape z)).symm

/-- The sides of a 2-cell are those of its restrictions. -/
theorem squareSide_edge_restrict
    (z : (((pointed P hP R).obj (m : SegalGamma)).obj (op squareShape)) _⦋0⦌) (j : Fin 2) :
    (squareSide z j).edge =
      repointedPin (restrictPoint (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) z) := rfl

/-- The pointing of a marking over a side of a cell, with its images. -/
theorem exists_pointing_of_mark (hA' : ∀ j, IsNUpleSegal (A.obj j))
    (x : (simplices (rowObjects (repointed (n := 2 + 1) A
      (pointingTarget (pointSpaceι P hP R))))).obj
      (((m : SegalGamma), op ⦋1⦌), op ⦋0⦌))
    (u : (readingMarks hA').obj (vertexElement x)) {b : ℕ}
    {z : (((pointed P hP R).obj (m : SegalGamma)).obj (op (cellIndex 2 ⦋1⦌ ⦋b⦌))) _⦋0⦌}
    (hx : ∀ i, repointedObject (rowCell x) i = repointedObject z i)
    {g : cellEnd P hP R z 0 ⟶ cellEnd P hP R z 1} (hg : g.edge = repointedPin (rowCell x)) :
    ∃ π : cellPointArr z 1 ⟶ cellPointArr z 0 ≫ g,
      ∀ φ : @Quiver.Hom SegalGamma _ m (1 : ℕ),
        HoPoint.arrow (FFT.mapPointing (cellsImage hA' φ)
            (markPointing hA' x u FFT.pointVertexZero (0 : Fin 2) 1 (Fin.zero_le _))) =
          HoPoint.arrow (FFT.mapPointing (gammaMarkMap P.symmetricMonoidal φ) π) := by
  have hobj : ∀ i : Fin 2,
      ((vertexEval hA' x).arr ((vertexChain hA' x).point i)).edge = (cellPointArr z i).edge :=
    fun i => (edge_vertexEval_point hA' x i).trans ((valueSimplex_point x hA' i).trans
      (congrArg (fun t => pointEdge (((pointSpaceι P hP R).app (m : SegalGamma)).app (op ⦋0⦌) t))
        (hx i)))
  have hg' : ((vertexEval hA' x).arr ((vertexChain hA' x).arr 0 1 (Fin.zero_le _))).edge =
      g.edge :=
    (edge_vertexEval_arr hA' x 0 1 (Fin.zero_le _)).trans
      ((CobordismLow.DimensionTwo.DualPart.edgeOf_self _).trans
        ((valueSimplex_simplex x hA').trans hg.symm))
  obtain ⟨π, -, hπ⟩ := FFT.exists_pointing_congr (FFT.markedBicat_eq (hobj 0)).1
    (FFT.markedBicat_eq (hobj 0)).2 (FFT.markedBicat_eq (hobj 1)).2 (hobj 0) (hobj 1) hg'
    (FFT.mapPointing (vertexEval hA' x)
      (FFT.ChainData.Marking.pointing (P := vertexChain hA' x) u 0 1 (Fin.zero_le _)))
  refine ⟨π, fun φ => ?_⟩
  refine (markPointing_vertex hA' x u 0 1 _ (cellsImage hA' φ)).trans ?_
  exact (hπ (gammaMarkMap P.symmetricMonoidal φ)).symm

/-- **The markings of the images of a face are the images of one pointing.** -/
theorem exists_pointing_markClassAt {b : ℕ}
    (w : (((markedSpace P hP R hA).obj (m : SegalGamma)).obj
      (op (cellIndex 2 ⦋1⦌ ⦋b⦌))) _⦋0⦌) (v : Fin (b + 1))
    {g : cellEnd P hP R (baseCell w) 0 ⟶ cellEnd P hP R (baseCell w) 1}
    (hg : g.edge =
      repointedPin (restrictPoint (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ v) (baseCell w))) :
    ∃ π : cellPointArr (baseCell w) 1 ⟶ cellPointArr (baseCell w) 0 ≫ g,
      ∀ φ : @Quiver.Hom SegalGamma _ m (1 : ℕ),
        markClassAt P hP R hA (K := cellIndex 2 ⦋1⦌ ⦋b⦌) (markedImage φ w) v (0 : Fin 2)
            (1 : Fin 2) (Fin.zero_le _) =
          HoPoint.arrow (FFT.mapPointing (gammaMarkMap P.symmetricMonoidal φ) π) := by
  refine (exists_markedVertex_faceArrowFour (fun j => (hA.1 j).1)
    (isCovering_pointedMarks P hP R hA) (C := markedSpace P hP R hA) rfl w v
    (pointSpaceTarget P hP R) rfl (markedSpaceι P hP R hA) HEq.rfl (baseCell w) rfl).elim
      fun x hx => hx.elim fun u hu => ?_
  obtain ⟨π, hπ⟩ := exists_pointing_of_mark (fun j => (hA.1 j).1) x u hu.1 (hg.trans hu.2.1.symm)
  exact ⟨π, fun φ =>
    ((markClassAt_eq_faceArrowFour (markedImage φ w) v 0 1 _).trans (hu.2.2 φ)).trans (hπ φ)⟩

/-- Membership of a valid marked 1-cell with named cell and pointing. -/
theorem mem_validMarked_iff_of_eq
    {w : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌}
    {z : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌}
    {a : HoArrow ((pinned ((A.obj (1 : ℕ)).cells 1)) _⦋1⦌)}
    (hz : underCell P hP R hA (K := cellIndex 2 ⦋1⦌ ⦋0⦌) w = z)
    (ha : markClassAt P hP R hA (K := cellIndex 2 ⦋1⦌ ⦋0⦌) w (0 : Fin 1) (0 : Fin 2) 1
      (Fin.zero_le _) = a) :
    w ∈ validEnds ↔
      ∃ (f : vertexEnd P hP R z 0 ⟶ vertexEnd P hP R z 1)
        (π : unitArr P hP (vertexPointAt P hP R z 1) ⟶ unitArr P hP (vertexPointAt P hP R z 0) ≫ f),
        f.edge = repointedPin z ∧ HoPoint.arrow π = a ∧
          IsValid P (markedComparison P.complete) R π := by
  subst ha
  exact (mem_validMarked_iff_underCell hz).trans ⟨fun ⟨f, hf, π, h₁, h₂⟩ => ⟨f, π, hf, h₁, h₂⟩,
    fun ⟨f, π, hf, h₁, h₂⟩ => ⟨f, hf, π, h₁, h₂⟩⟩

/-- Membership of a good marked 2-cell with named cell and pointings. -/
theorem mem_goodMarked_iff_of_eq
    {w : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋1⦌))) _⦋0⦌}
    {z : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋1⦌))) _⦋0⦌}
    {a a' : HoArrow ((pinned ((A.obj (1 : ℕ)).cells 1)) _⦋1⦌)}
    (hz : underCell P hP R hA (K := cellIndex 2 ⦋1⦌ ⦋1⦌) w = z)
    (ha : markClassAt P hP R hA (K := cellIndex 2 ⦋1⦌ ⦋1⦌) w (0 : Fin 2) (0 : Fin 2) 1
      (Fin.zero_le _) = a)
    (ha' : markClassAt P hP R hA (K := cellIndex 2 ⦋1⦌ ⦋1⦌) w (1 : Fin 2) (0 : Fin 2) 1
      (Fin.zero_le _) = a') :
    w ∈ goodEnds ↔
      ∃ (f f' : vertexEnd P hP R z 0 ⟶ vertexEnd P hP R z 1) (μ : f ⟶ f')
        (π : unitArr P hP (vertexPointAt P hP R z 1) ⟶ unitArr P hP (vertexPointAt P hP R z 0) ≫ f)
        (σ : unitArr P hP (vertexPointAt P hP R z 1) ⟶
          unitArr P hP (vertexPointAt P hP R z 0) ≫ f'),
        HoPoint.arrow μ = HoArrow.ofEdge (repointedPin z) ∧ HoPoint.arrow π = a ∧
          HoPoint.arrow σ = a' ∧ IsGood P (markedComparison P.complete) R π σ
            (unitArr P hP (vertexPointAt P hP R z 0) ◁ μ) := by
  subst hz ha ha'
  exact Iff.rfl

omit m in
/-- A class of 1-cells is tested at the Segal maps when it is so at the index of cells. -/
theorem arr_segal_of_cells {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    {V : Set (((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)} {m : ℕ}
    (h : ∀ w : ((C.obj (m : SegalGamma)).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌,
      (∀ β, ((C.map (SegalGamma.segalMorphism m β)).app _).app (op ⦋0⦌) w ∈ arrCells V) →
        ∀ φ : @Quiver.Hom SegalGamma _ m (1 : ℕ),
          ((C.map φ).app _).app (op ⦋0⦌) w ∈ arrCells V)
    (w : ((C.obj (m : SegalGamma)).obj (op arrShape)) _⦋0⦌)
    (hw : ∀ β, ((C.map (SegalGamma.segalMorphism m β)).app _).app (op ⦋0⦌) w ∈ V)
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) : ((C.map φ).app _).app (op ⦋0⦌) w ∈ V :=
  h w hw φ

omit m in
/-- A class of 2-cells is tested at the Segal maps when it is so at the index of cells. -/
theorem square_segal_of_cells {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    {V : Set (((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌)} {m : ℕ}
    (h : ∀ w : ((C.obj (m : SegalGamma)).obj (op (cellIndex 2 ⦋1⦌ ⦋1⦌))) _⦋0⦌,
      (∀ β, ((C.map (SegalGamma.segalMorphism m β)).app _).app (op ⦋0⦌) w ∈ squareCells V) →
        ∀ φ : @Quiver.Hom SegalGamma _ m (1 : ℕ),
          ((C.map φ).app _).app (op ⦋0⦌) w ∈ squareCells V)
    (w : ((C.obj (m : SegalGamma)).obj (op squareShape)) _⦋0⦌)
    (hw : ∀ β, ((C.map (SegalGamma.segalMorphism m β)).app _).app (op ⦋0⦌) w ∈ V)
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) : ((C.map φ).app _).app (op ⦋0⦌) w ∈ V :=
  h w hw φ

variable (hC : Closed P (markedComparison P.complete) R)

include hC in
/-- Marked 1-cells valid at the Segal maps are valid at every image, at the index of cells. -/
theorem mem_validEnds_of_segal
    (w : (((markedSpace P hP R hA).obj (m : SegalGamma)).obj
      (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌)
    (h : ∀ β, markedImage (SegalGamma.segalMorphism m β) w ∈ validEnds)
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) : markedImage φ w ∈ validEnds := by
  obtain ⟨π, hπ⟩ := exists_pointing_markClassAt w 0 (cellArr_edge_restrict (baseCell w))
  have key := fun φ : @Quiver.Hom SegalGamma _ m (1 : ℕ) =>
    (mem_validMarked_iff_of_eq (underCell_markedImage φ w) (hπ φ)).trans
      (exists_isValid_image_iff π φ)
  exact (key φ).2 (isValidAlong_cell_of_segal hC π (fun β => (key _).1 (h β)) φ)

include hC in
/-- **Marked 1-cells valid at the Segal maps are valid at every image.** -/
theorem mem_validMarked_of_segal
    (w : (((markedSpace P hP R hA).obj (m : SegalGamma)).obj (op arrShape)) _⦋0⦌)
    (h : ∀ β, markedImage (SegalGamma.segalMorphism m β) w ∈ validMarked P hP R hA)
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
    markedImage φ w ∈ validMarked P hP R hA :=
  arr_segal_of_cells (C := markedSpace P hP R hA) (mem_validEnds_of_segal hC) w h φ

include hC in
/-- Marked 2-cells good at the Segal maps are good at every image, at the index of cells. -/
theorem mem_goodEnds_of_segal
    (w : (((markedSpace P hP R hA).obj (m : SegalGamma)).obj
      (op (cellIndex 2 ⦋1⦌ ⦋1⦌))) _⦋0⦌)
    (h : ∀ β, markedImage (SegalGamma.segalMorphism m β) w ∈ goodEnds)
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) : markedImage φ w ∈ goodEnds := by
  obtain ⟨μ, hμ⟩ := exists_squareCell (baseCell w)
  obtain ⟨π, hπ⟩ := exists_pointing_markClassAt w 0 (squareSide_edge_restrict (baseCell w) 0)
  obtain ⟨σ, hσ⟩ := exists_pointing_markClassAt w 1 (squareSide_edge_restrict (baseCell w) 1)
  have key := fun φ : @Quiver.Hom SegalGamma _ m (1 : ℕ) =>
    (mem_goodMarked_iff_of_eq (underCell_markedImage φ w) (hπ φ) (hσ φ)).trans
      (exists_isGood_image_iff hμ π σ φ)
  exact (key φ).2 (isGoodAlong_cell_of_segal hC π σ (fun β => (key _).1 (h β)) φ)

include hC in
/-- **Marked 2-cells good at the Segal maps are good at every image.** -/
theorem mem_goodMarked_of_segal
    (w : (((markedSpace P hP R hA).obj (m : SegalGamma)).obj (op squareShape)) _⦋0⦌)
    (h : ∀ β, markedImage (SegalGamma.segalMorphism m β) w ∈ goodMarked P hP R hA)
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
    markedImage φ w ∈ goodMarked P hP R hA :=
  square_segal_of_cells (C := markedSpace P hP R hA) (mem_goodEnds_of_segal hC) w h φ

end BraidedDualizability.RigidField

end

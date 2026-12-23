/-
The reading of the fixed rows is natural in Segal's category.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointReadingFull

/-!
# Naturality of the reading of the fixed rows

A map of Segal's category carries marked simplices to marked simplices and their new objects
along `Q`, so it gives a map of the fixed rows. The reading of the image is the image of the
reading under the map of the 1-cells.

## Main definitions and results

* `BraidedDualizability.FramedPart.fixedRowsMap`, `fixedRowHom`
* `BraidedDualizability.FramedPart.map_comp_pointReading`
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory HigherCat.NUpleSimplicialSpace Limits
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

variable {W W' W'' : SimplicialObject (SimplicialObject SSet.{u})} {S S' S'' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
  {h' : IsMarked σ'} {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''} {h'' : IsMarked σ''}
  {a' : MarkedBicat h'} {a'' : MarkedBicat h''}

/-- The morphisms along a composite are the images of the morphisms along the first map. -/
theorem ChainData.Marking.valueArrow_comp {n : ℕ} {P : ChainData h n} (m : P.Marking)
    {F : MarkMap h h'} {G : MarkMap h' h''} (ha : F.obj P.base = a') (hb : G.obj a' = a'')
    (hc : (markMapComp F G).obj P.base = a'') {i j : Fin (n + 1)} (hij : i ≤ j) :
    m.valueArrow (markMapComp F G) hc hij =
      (mapPointed G hb).mapArrow.obj (m.valueArrow F ha hij) :=
  congrArg (fun T : PointedObj P.base ⥤ PointedObj a'' =>
    T.mapArrow.obj (Arrow.mk (m.functor.map (homOfLE hij)))) (mapPointed_comp F G ha hb hc)

/-- The edge of the point of an image. -/
theorem edge_obj_mapPointed {a : MarkedBicat h} (F : MarkMap h h') (ha : F.obj a = a')
    (P : PointedObj a) :
    ((mapPointed F ha).obj P).point.edge = mapPoint F.space P.point.edge := by
  subst ha
  rfl

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

section Fixed

variable {Z Z' : SimplicialObject SSet.{u}} {Q Q' : SSet.{u}}
  {d : Z ⟶ vertexPower.flip.obj Q} {d' : Z' ⟶ vertexPower.flip.obj Q'}

/-- The vertices of a space are natural. -/
theorem pointsInclusion_naturality (g : Q ⟶ Q') :
    discrete.map (g.app (op ⦋0⦌)) ≫ pointsInclusion Q' = pointsInclusion Q ≫ g := by
  ext Δ s
  exact (NatTrans.naturality_apply g (SimplexCategory.const Δ.unop ⦋0⦌ 0).op s).symm

/-- The map of fixed rows of a map of labelled simplices. -/
def fixedRowsMap (φ : Z ⟶ Z') (g : Q ⟶ Q') (h : φ ≫ d' = d ≫ vertexPower.flip.map g) :
    fixedRows d ⟶ fixedRows d' :=
  pullback.lift (fixedι d ≫ φ)
    (fixedLabels d ≫ vertexPower.flip.map (discrete.map (g.app (op ⦋0⦌)))) (by
      rw [Category.assoc, h, ← Category.assoc, fixedι_comp, Category.assoc, Category.assoc,
        pointsPower, pointsPower, ← Functor.map_comp, ← Functor.map_comp,
        pointsInclusion_naturality])

variable (φ : Z ⟶ Z') (g : Q ⟶ Q') (h : φ ≫ d' = d ≫ vertexPower.flip.map g)

/-- It lies over the map. -/
theorem fixedRowsMap_ι : fixedRowsMap φ g h ≫ fixedι d' = fixedι d ≫ φ :=
  pullback.lift_fst _ _ _

/-- It lies over the map, on simplices. -/
theorem fixedRowsMap_ι_apply (a b : SimplexCategoryᵒᵖ) (w : ((fixedRows d).obj a).obj b) :
    ((fixedι d').app a).app b (((fixedRowsMap φ g h).app a).app b w) =
      (φ.app a).app b (((fixedι d).app a).app b w) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (fixedRowsMap_ι φ g h) a) b) w

/-- It carries the labels along the map of labels. -/
theorem fixedRowsMap_labels :
    fixedRowsMap φ g h ≫ fixedLabels d' =
      fixedLabels d ≫ vertexPower.flip.map (discrete.map (g.app (op ⦋0⦌))) :=
  pullback.lift_snd _ _ _

end Fixed

section SectR

variable {J : Type w} [Category.{v} J] {M P : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} (p : M ⟶ P)
  {j j' : J} (f : j ⟶ j') {a : SimplexCategoryᵒᵖ}

/-- A map out of the rows is natural when the map out of its target is. -/
theorem markRowHom_app_comp {T T' : SSet.{u}} {s : (Prod.sectR j SimplexCategoryᵒᵖ ⋙ P).obj a ⟶ T}
    {s' : (Prod.sectR j' SimplexCategoryᵒᵖ ⋙ P).obj a ⟶ T'} {g : T ⟶ T'}
    (hs : P.map (Prod.mkHom f (𝟙 a)) ≫ s' = s ≫ g) :
    (markRowHom M f).app a ≫
        ((Functor.whiskerLeft (Prod.sectR j' SimplexCategoryᵒᵖ) p).app a ≫ s') =
      ((Functor.whiskerLeft (Prod.sectR j SimplexCategoryᵒᵖ) p).app a ≫ s) ≫ g := by
  show M.map (Prod.mkHom f (𝟙 a)) ≫ p.app (j', a) ≫ s' = (p.app (j, a) ≫ s) ≫ g
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s') (p.naturality _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs).trans (Category.assoc _ _ _).symm)))

variable {L : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} (F : (simplices L).Elements ⥤ Type u)

/-- What holds of a marked simplex moved along a morphism holds of its image in the rows. -/
theorem markRowHom_app_rec {i i' : J} (φ : i ⟶ i') {a d : ℕ}
    {z : ((markRow (markings F) i) _⦋a⦌) _⦋d⦌}
    {motive : ((markRow (markings F) i') _⦋a⦌) _⦋d⦌ → Prop}
    (h : motive ⟨(simplices L).map (Prod.mkHom (Prod.mkHom φ (𝟙 ⦋a⦌ : ⦋a⦌ ⟶ ⦋a⦌).op) (𝟙 _)) z.1,
      moveMark F (Prod.mkHom (Prod.mkHom φ (𝟙 ⦋a⦌ : ⦋a⦌ ⟶ ⦋a⦌).op) (𝟙 _)) rfl z.2⟩) :
    motive (((markRowHom (markings F) φ).app _).app _ z) :=
  h

end SectR

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} (hA : ∀ m, IsNUpleSegal (A.obj m))
  {m m' : SegalGamma} (f : m ⟶ m')

/-- The labels are natural. -/
theorem markRowHom_comp_rowLabels :
    markRowHom (markings (readingMarks (τ := τ) hA)) f ≫ rowLabels hA m' =
      rowLabels hA m ≫ vertexPower.flip.map (Q.map f) :=
  NatTrans.ext (funext fun a => markRowHom_app_comp
    (markingsProj (readingMarks hA) ≫ rowComparison τ) f
    ((pointedRow_map_snd (τ := τ) f (𝟙 a)).trans (congrArg (_ ≫ ·) (by
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id]
      rfl))))

/-- **The map of fixed rows along a map of Segal's category.** -/
def fixedRowHom : fixedRow (τ := τ) hA m ⟶ fixedRow (τ := τ) hA m' :=
  fixedRowsMap (markRowHom (markings (readingMarks hA)) f) (Q.map f)
    (markRowHom_comp_rowLabels hA f)

/-- It lies over the map of rows. -/
theorem fixedRowHom_ι : fixedRowHom (τ := τ) hA f ≫ fixedι (rowLabels hA m') =
    fixedι (rowLabels hA m) ≫ markRowHom (markings (readingMarks hA)) f :=
  fixedRowsMap_ι _ _ _

/-- It carries the new objects along `Q`. -/
theorem fixedLabel_fixedRowHom {a : ℕ} (w : ((fixedRow (τ := τ) hA m) _⦋a⦌) _⦋0⦌)
    (v : Fin (a + 1)) :
    fixedLabel (((fixedRowHom hA f).app _).app _ w) v =
      (Q.map f).app (op ⦋0⦌) (fixedLabel w v) := by
  rw [fixedLabel_eq, fixedLabel_eq]
  exact congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (fixedRowsMap_labels _ _ (markRowHom_comp_rowLabels (τ := τ) hA f)) (op ⦋a⦌)) (op ⦋0⦌)) w) v

/-- The base is carried to the base. -/
theorem cellsMarkMap_obj_cellsBase :
    (cellsMarkMap f hA).obj (cellsBase (e := e) hA m) = cellsBase (e := e) hA m' :=
  congrArg MarkedBicat.mk (mapPoint_baseVertex A e f)

/-- The morphisms of the image of a marked vertex are the images of its morphisms. -/
theorem valueArrowAt_map {a : ℕ}
    {x : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj ((m, op ⦋a⦌), op ⦋0⦌)}
    {x' : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj ((m', op ⦋a⦌), op ⦋0⦌)}
    (hx : (simplices (rowObjects (repointed A (pointingTarget τ)))).map
      (Prod.mkHom (Prod.mkHom f (𝟙 ⦋a⦌ : ⦋a⦌ ⟶ ⦋a⦌).op) (𝟙 _)) x = x')
    (y : (readingMarks hA).obj (vertexElement x)) {i j : Fin (a + 1)} (hij : i ≤ j) :
    valueArrowAt x' (moveMark (readingMarks hA)
        (Prod.mkHom (Prod.mkHom f (𝟙 ⦋a⦌ : ⦋a⦌ ⟶ ⦋a⦌).op) (𝟙 _)) hx y) hij =
      (FFT.mapPointed (cellsMarkMap f hA) (cellsMarkMap_obj_cellsBase hA f)).mapArrow.obj
        (valueArrowAt x y hij) := by
  rw [valueArrowAt, moveMark, valueMarking_map f (𝟙 ⦋a⦌) hx hA y]
  refine ((valueMarking x hA y).valueArrow_image
    (FFT.markMapComp (FFT.markMapId (h := cellsMarked hA m)) (cellsMarkMap f hA))
    ((congrArg (cellsMarkMap f hA).obj (congrArg MarkedBicat.mk (valueSimplex_base x hA))).trans
      (cellsMarkMap_obj_cellsBase hA f))
    (cellsMarkMap f hA) _ _ (FFT.markMapId (h := cellsMarked hA m')) _
    (FFT.FamilyObj.markMap_ext ((Category.comp_id _).trans (Category.id_comp _).symm) rfl)
    hij).trans ?_
  exact FFT.ChainData.Marking.valueArrow_comp _ _ _ _ hij

/-- The reading of the image of an edge is the image of its reading. -/
theorem arrow_pointEdgeFunctor_fixedRowHom (w : ((fixedRow (τ := τ) hA m) _⦋1⦌) _⦋0⦌) :
    (pointEdgeFunctor hA m').arrow (SSet.π₀.mk (((fixedRowHom hA f).app _).app _ w)) =
      (FFT.mapPointed (cellsMarkMap f hA) (cellsMarkMap_obj_cellsBase hA f)).mapArrow.obj
        ((pointEdgeFunctor hA m).arrow (SSet.π₀.mk w)) := by
  rw [arrow_pointEdgeFunctor, arrow_pointEdgeFunctor,
    fixedRowHom, fixedRowsMap_ι_apply]
  exact markRowHom_app_rec (readingMarks (τ := τ) hA) f
    (motive := fun y => valueArrowAt y.1 y.2 (Fin.zero_le (1 : Fin 2)) =
      (FFT.mapPointed (cellsMarkMap f hA) (cellsMarkMap_obj_cellsBase hA f)).mapArrow.obj
        (valueArrowAt (((fixedι (rowLabels hA m)).app _).app _ w).1
          (((fixedι (rowLabels hA m)).app _).app _ w).2 (Fin.zero_le (1 : Fin 2))))
    (valueArrowAt_map hA f rfl _ _)

/-- **The reading is natural in Segal's category.** -/
theorem map_comp_pointReading [SSet.KanComplex (Q.obj m)] [SSet.KanComplex (Q.obj m')]
    (hR : IsSegalSpace (readingRow (τ := τ) hA m))
    (hR' : IsSegalSpace (readingRow (τ := τ) hA m')) :
    HoPoint.map (hZ := isSegalSpace_fixedRow hA m hR) (hZ' := isSegalSpace_fixedRow hA m' hR')
        (fixedRowHom hA f) ⋙ pointReading hA m' hR' =
      pointReading hA m hR ⋙
        FFT.mapPointed (cellsMarkMap f hA) (cellsMarkMap_obj_cellsBase hA f) := by
  refine FFT.EdgeFunctor.map_comp_functor _ _ _ _ (fun x => ?_) (fun z => ?_)
  · obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective x
    rw [SSet.mapπ₀_mk]
    refine FFT.PointedObj.eq_of_edge ?_
    rw [point_obj_pointEdgeFunctor, FFT.edge_obj_mapPointed, point_obj_pointEdgeFunctor,
      fixedLabel_fixedRowHom]
    refine Eq.trans ?_ (mapPoint_pointEdge f _).symm
    exact congrArg pointEdge (ConcreteCategory.congr_hom
      (congrArg (fun t => NatTrans.app t (op ⦋0⦌)) (τ.naturality f)) (fixedLabel w 0))
  · obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective z
    rw [SSet.mapπ₀_mk]
    exact arrow_pointEdgeFunctor_fixedRowHom hA f w

end BraidedDualizability.FramedPart

end

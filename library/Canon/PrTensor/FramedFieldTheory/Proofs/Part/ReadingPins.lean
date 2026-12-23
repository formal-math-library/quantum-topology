/-
The reading of the fixed rows and the classes of pins.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkRowLift
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedReadingValues
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PinClasses

/-!
# The reading of the fixed rows and classes of pins

The fixed row of a change of objects maps to its first direction, and a morphism read as a
pointed 1-morphism goes, between the paths to the images of the new objects, to the class of that
1-morphism.

* `BraidedDualizability.FramedPart.fixedToLine`: the map.
* `BraidedDualizability.FramedPart.map_pointReading_pins`: the classes.
-/

noncomputable section

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory HigherCat.HoPoint HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras
open BraidedDualizability.FramedPointing (line lineMap hoPointsMap)

namespace BraidedDualizability.FFT

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a : MarkedBicat h}

/-- Morphisms with one arrow have isomorphic 1-morphisms. -/
theorem PointedObj.exists_iso_of_arrow_eq {X Y X' Y' : PointedObj a}
    {f : MarkedArr h X.obj Y.obj} {π : Pointing X.point Y.point f}
    {f' : MarkedArr h X'.obj Y'.obj} {π' : Pointing X'.point Y'.point f'}
    (e : Arrow.mk (PointedObj.homMk f π) = Arrow.mk (PointedObj.homMk f' π')) :
    ∃ g : MarkedArr h X.obj Y.obj, g.edge = f'.edge ∧ Nonempty (f.point ≅ g.point) := by
  obtain rfl : X = X' := congrArg Comma.left e
  obtain rfl : Y = Y' := congrArg Comma.right e
  obtain ⟨φ, -⟩ := PointedObj.homMk_eq_homMk_iff.1 (Arrow.mk_injective _ _ e)
  exact ⟨f', rfl, ⟨φ⟩⟩

/-- A value of a marking is the morphism of an edge of its chain. -/
theorem ChainData.Marking.exists_valueArrow_eq {n : ℕ} {P : ChainData h n} (m : P.Marking)
    (ha : (markMapId h).obj P.base = a) {i j : Fin (n + 1)} (hij : i ≤ j) :
    ∃ (X Y : PointedObj a) (f : MarkedArr h X.obj Y.obj) (π : Pointing X.point Y.point f),
      m.valueArrow (markMapId h) ha hij = Arrow.mk (PointedObj.homMk f π) ∧
        f.edge = (P.arr i j hij).edge := by
  obtain rfl : P.base = a := ha
  exact ⟨P.pointedObj i, P.pointedObj j, P.arr i j hij, m.pointing i j hij,
    m.valueArrow_markMapId rfl hij rfl rfl rfl rfl, rfl⟩

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

open Reading

section Marks

variable {n : ℕ} {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  {Q : J ⥤ SSet.{u}} (g : Q ⟶ A ⋙ objectSpace n) (j : J)

/-- The new objects at a vertex move along the first operator. -/
theorem hoPullback_map_snd_π {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a')
    {k k' : (Fin n → SimplexCategory)ᵒᵖ} (t : k ⟶ k') (v : Fin (a'.unop.len + 1)) :
    (hoPullbackFunctor (vertexLegs A) (markLegs A g)).map (Prod.mkHom (Prod.mkHom (𝟙 j) θ) t) ≫
        hoPullback.snd _ _ ≫ vertexPower.π a' (Q.obj j) v =
      hoPullback.snd (vertexLegAt A j a k) ((vertexPower.obj a).map (markAt A g j k)) ≫
        vertexPower.π a (Q.obj j) (θ.unop.toOrderHom v) := by
  let s := hoPullbackFunctor.snd (vertexLegs A) (markLegs A g)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ vertexPower.π a' (Q.obj j) v) (s.naturality _)).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (s.app ((j, a), k) ≫ ·) ?_)
  refine (uncurry_vertexPowers_map_π (Q ⋙ Functor.const _) (𝟙 j) θ t v).trans ?_
  exact (congrArg (_ ≫ ·) ((Category.comp_id _).trans
    (CategoryTheory.Functor.map_id Q j))).trans (Category.comp_id _)

/-- Marked simplices mapped to the first direction under their markings. -/
def markLine {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} {Z : SimplicialObject SSet.{u}}
    (B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)) (p : M ⟶ rowObjects B) (f : Z ⟶ markRow M j) :
    Z ⟶ (B.obj j).slice 0 (zeroIndex (n + 2)) :=
  f ≫ markRowLift B p j ≫ Functor.whiskerLeft (sliceFunctor 0 (zeroIndex (n + 2))).op
    ((markedPartι B p).app j)

/-- It relabels the simplices. -/
theorem markLine_app {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} {Z : SimplicialObject SSet.{u}}
    (B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)) (p : M ⟶ rowObjects B) (f : Z ⟶ markRow M j)
    (a : SimplexCategoryᵒᵖ) :
    (markLine j B p f).app a =
      f.app a ≫ p.app (j, a) ≫ (B.obj j).map (levelRelabel n a.unop).op :=
  congrArg (f.app a ≫ ·) (markRowLift_ι B p j a)

/-- The new objects at the vertices move along the first entry of an operator. -/
theorem repointed_map_snd_π {K K' : Fin (n + 1) → SimplexCategory} (f : K' ⟶ K)
    (v : Fin ((K' 0).len + 1)) :
    ((repointed A g).obj j).map f.op ≫
        hoPullback.snd (vertexLegAt A j (op (K' 0)) (op fun i : Fin n => K' i.succ))
          ((vertexPower.obj (op (K' 0))).map (markAt A g j (op fun i : Fin n => K' i.succ))) ≫
          vertexPower.π (op (K' 0)) (Q.obj j) v =
      hoPullback.snd (vertexLegAt A j (op (K 0)) (op fun i : Fin n => K i.succ))
          ((vertexPower.obj (op (K 0))).map (markAt A g j (op fun i : Fin n => K i.succ))) ≫
        vertexPower.π (op (K 0)) (Q.obj j) ((f 0).toOrderHom v) :=
  (congrArg (· ≫ _) (repointed_map_eq g j f)).trans (hoPullback_map_snd_π g j _ _ v)

end Marks

section Lines

/-- The structure maps of levels joined along operators of the later indices. -/
theorem joinFirst_map_tail {n : ℕ} (V : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1)))
    (a : SimplexCategory) {k k' : Fin (n + 1) → SimplexCategory} (r : k' ⟶ k) :
    ((joinFirst (n + 1)).obj V).map ((consFunctor (n + 1)).map (Prod.mkHom (𝟙 a) r)).op =
      (V.obj (op a)).map r.op := by
  refine Eq.trans (b := (V.map (𝟙 (op a))).app (op k) ≫ (V.obj (op a)).map r.op) rfl ?_
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

variable {n : ℕ} {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} (g : Q ⟶ A ⋙ objectSpace (n + 1)) (j : J)

/-- The relabelling through the index of cells. -/
theorem map_rowIndexHom_comp_lineCell (B : NUpleSimplicialSpace.{u} (n + 2)) (a : ℕ) :
    B.map (rowIndexHom n ⦋a⦌).op ≫ lineCell B a = B.map (levelRelabel n ⦋a⦌).op := by
  refine (Functor.map_comp _ _ _).symm.trans (congrArg (fun f => B.map f) ?_)
  refine Quiver.Hom.unop_inj (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · change (eqToHom (lineIndex_eq n ⦋a⦌)) 0 ≫ rowIndexHom n ⦋a⦌ 0 = levelRelabel n ⦋a⦌ 0
    simp only [CategoryTheory.Functor.eqToHom_proj]
    rfl
  · refine Fin.cases ?_ (fun _ => ?_) i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The operators of the later indices on the new objects at a vertex. -/
theorem map_consTail_comp_π (a : SimplexCategoryᵒᵖ) {k k' : Fin (n + 1) → SimplexCategory}
    (r : k' ⟶ k) (v : Fin (a.unop.len + 1)) :
    ((repointed A g).obj j).map ((consFunctor (n + 1)).map (Prod.mkHom (𝟙 a.unop) r)).op ≫
        hoPullback.snd (vertexLegAt A j (op ((consFunctor (n + 1)).obj (a.unop, k') 0))
            (op fun i => (consFunctor (n + 1)).obj (a.unop, k') i.succ))
          ((vertexPower.obj (op ((consFunctor (n + 1)).obj (a.unop, k') 0))).map
            (markAt A g j (op fun i => (consFunctor (n + 1)).obj (a.unop, k') i.succ))) ≫
          vertexPower.π (op ((consFunctor (n + 1)).obj (a.unop, k') 0)) (Q.obj j) v =
      (((repointedLevels A g).obj j).obj a).map r.op ≫
        hoPullback.snd (vertexLegAt A j a (op k'))
          ((vertexPower.obj a).map (markAt A g j (op k'))) ≫ vertexPower.π a (Q.obj j) v :=
  congrArg (· ≫ hoPullback.snd (vertexLegAt A j a (op k'))
      ((vertexPower.obj a).map (markAt A g j (op k'))) ≫ vertexPower.π a (Q.obj j) v)
    (joinFirst_map_tail ((repointedLevels A g).obj j) a.unop r)

/-- The new objects of the levels, through the index of cells. -/
theorem map_rowIndexHom_comp_objectMap {a : ℕ} (v : Fin (a + 1)) :
    ((repointed A g).obj j).map (rowIndexHom n ⦋a⦌).op ≫ repointedObjectMap (g := g) v =
      (((repointedLevels A g).obj j).obj (op ⦋a⦌)).map
          (relabelFirst n (zeroIndex (n + 1))).op ≫
        hoPullback.snd (vertexLegAt A j (op ⦋a⦌) (op (zeroIndex (n + 1))))
          ((vertexPower.obj (op ⦋a⦌)).map (markAt A g j (op (zeroIndex (n + 1))))) ≫
          vertexPower.π (op ⦋a⦌) (Q.obj j) v := by
  let r := (consFunctor (n + 1)).map
    (Prod.mkHom (𝟙 (⦋a⦌ : SimplexCategory)) (relabelFirst n (zeroIndex (n + 1))))
  let i := (simplexIndexIso n (⦋a⦌ : SimplexCategory)).hom
  refine (congrArg (· ≫ _) ((congrArg ((repointed A g).obj j).map
    (op_comp (f := i) (g := r))).trans (Functor.map_comp _ _ _))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (repointed_map_snd_π g j i v)).trans ?_)
  refine (map_consTail_comp_π g j (op ⦋a⦌) (relabelFirst n (zeroIndex (n + 1))) _).trans ?_
  rfl

/-- The new object of a simplex of dimension zero in the first direction. -/
theorem map_levelRelabel_comp_lineMark :
    ((repointed A g).obj j).map (levelRelabel n ⦋0⦌).op ≫ lineMark g j =
      (((repointedLevels A g).obj j).obj (op ⦋0⦌)).map
          (relabelFirst n (zeroIndex (n + 1))).op ≫
        hoPullback.snd (vertexLegAt A j (op ⦋0⦌) (op (zeroIndex (n + 1))))
          ((vertexPower.obj (op ⦋0⦌)).map (markAt A g j (op (zeroIndex (n + 1))))) ≫
          vertexPower.π (op ⦋0⦌) (Q.obj j) 0 :=
  (congrArg (· ≫ _) (map_rowIndexHom_comp_lineCell _ 0).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (IsIso.hom_inv_id_assoc (lineCell ((repointed A g).obj j) 0) _)).trans
        (map_rowIndexHom_comp_objectMap g j (0 : Fin 1))))

/-- The new object of marked simplices mapped to the first direction. -/
theorem markLine_comp_lineMark {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}}
    {Z : SimplicialObject SSet.{u}}
    (p : M ⟶ rowObjects (repointed A g)) (f : Z ⟶ markRow M j) :
    (markLine j (repointed A g) p f).app (op ⦋0⦌) ≫ lineMark g j =
      f.app (op ⦋0⦌) ≫ p.app (j, op ⦋0⦌) ≫
        (((repointedLevels A g).obj j).obj (op ⦋0⦌)).map
          (relabelFirst n (zeroIndex (n + 1))).op ≫
        hoPullback.snd (vertexLegAt A j (op ⦋0⦌) (op (zeroIndex (n + 1))))
          ((vertexPower.obj (op ⦋0⦌)).map (markAt A g j (op (zeroIndex (n + 1))))) ≫
          vertexPower.π (op ⦋0⦌) (Q.obj j) 0 := by
  rw [markLine_app]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (map_levelRelabel_comp_lineMark g j)))))

/-- The cells of marked simplices mapped to the first direction. -/
theorem markLine_lineCell {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} {Z : SimplicialObject SSet.{u}}
    (B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)) (p : M ⟶ rowObjects B) (f : Z ⟶ markRow M j)
    {a : ℕ} (w : (Z _⦋a⦌) _⦋0⦌) :
    (lineCell (B.obj j) a).app (op ⦋0⦌) (((B.obj j).map (rowIndexHom n ⦋a⦌).op).app (op ⦋0⦌)
        ((p.app (j, op ⦋a⦌)).app (op ⦋0⦌) ((f.app (op ⦋a⦌)).app (op ⦋0⦌) w))) =
      ((markLine j B p f).app (op ⦋a⦌)).app (op ⦋0⦌) w :=
  (congrArg (fun k => k.app (op ⦋0⦌) ((p.app (j, op ⦋a⦌)).app (op ⦋0⦌)
      ((f.app (op ⦋a⦌)).app (op ⦋0⦌) w)))
      (map_rowIndexHom_comp_lineCell (B.obj j) a)).trans
    (congrArg (fun k => k.app (op ⦋0⦌) w) (markLine_app j B p f (op ⦋a⦌))).symm

end Lines

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} (hA : ∀ m, IsNUpleSegal (A.obj m))
  (m : SegalGamma)

/-- The new objects of marked simplices mapped to the first direction are their labels, for
labels read off the change of objects. -/
theorem markLine_comp_lineMark_labels (g : Q ⟶ A ⋙ objectSpace (n + 1))
    {M : SegalGamma × SimplexCategoryᵒᵖ ⥤ SSet.{u}} (p : M ⟶ rowObjects (repointed A g))
    {Z : SimplicialObject SSet.{u}} (f : Z ⟶ markRow M m)
    (d : markRow M m ⟶ vertexPower.flip.obj (Q.obj m))
    (c : rowObjects (repointed A g) ⟶ Prod.sectL (SegalGamma × SimplexCategoryᵒᵖ)
      (op (zeroIndex (n + 1))) ⋙ hoPullbackFunctor (vertexLegs A) (markLegs A g))
    (hc : c.app (m, op ⦋0⦌) = (((repointedLevels A g).obj m).obj (op ⦋0⦌)).map
      (relabelFirst n (zeroIndex (n + 1))).op)
    (hd : d.app (op ⦋0⦌) =
      (Functor.whiskerLeft (Prod.sectR m SimplexCategoryᵒᵖ) (p ≫ c)).app (op ⦋0⦌) ≫
        hoPullback.snd (vertexLegAt A m (op ⦋0⦌) (op (zeroIndex (n + 1))))
          ((vertexPower.obj (op ⦋0⦌)).map (markAt A g m (op (zeroIndex (n + 1)))))) :
    (markLine m (repointed A g) p f).app (op ⦋0⦌) ≫ lineMark g m =
      (f ≫ d).app (op ⦋0⦌) ≫ vertexPower.π (op ⦋0⦌) (Q.obj m) 0 := by
  refine (markLine_comp_lineMark g m p f).trans (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (NatTrans.comp_app f d _).symm)))
  refine congrArg (f.app (op ⦋0⦌) ≫ ·) ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) hd).symm
  exact (congrArg (fun k => p.app (m, op ⦋0⦌) ≫ k ≫ hoPullback.snd _ _ ≫
      vertexPower.π (op ⦋0⦌) (Q.obj m) 0) hc.symm).trans
    ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm

/-- The fixed row mapped to the first direction of the change of objects. -/
def fixedToLine : fixedRow (τ := τ) hA m ⟶
    ((repointed A (pointingTarget τ)).obj m).slice 0 (zeroIndex (n + 2)) :=
  markLine m (repointed A (pointingTarget τ)) (markingsProj (readingMarks hA))
    (fixedι (rowLabels hA m))

/-- The new objects along the map are the labels. -/
theorem fixedToLine_comp_lineMark : (fixedToLine (τ := τ) hA m).app (op ⦋0⦌) ≫
      lineMark (pointingTarget τ) m =
    fixedObjects (rowLabels hA m) ≫ pointsInclusion (Q.obj m) := by
  let d := rowLabels (τ := τ) hA m
  have h₂ := congrArg (fun k => NatTrans.app k (op ⦋0⦌) ≫ vertexPower.π (op ⦋0⦌) (Q.obj m) 0)
    (fixedι_comp d)
  refine (markLine_comp_lineMark_labels m (pointingTarget τ) (markingsProj (readingMarks hA))
    (fixedι d) d (rowComparison τ) rfl ?_).trans (h₂.trans ?_)
  · rfl
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (vertexPower.map_π _ _)).trans
      (Category.assoc _ _ _).symm)

/-- A path of the fixed row has a constant new object. -/
theorem exists_fixedToLine_const (R : Δ[1] ⟶ (fixedRow (τ := τ) hA m) _⦋0⦌) :
    ∃ q, R ≫ (fixedToLine (τ := τ) hA m).app (op ⦋0⦌) ≫
      (lineMap (𝟙 (repointed A (pointingTarget τ))) m).app (op ⦋0⦌) ≫
        lineMark (pointingTarget τ) m = SSet.const q := by
  refine ⟨(fixedObjects (rowLabels hA m)).app (op ⦋1⦌) (SSet.yonedaEquiv R), ?_⟩
  refine (congrArg (R ≫ ·) ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
    (fixedToLine_comp_lineMark hA m))).trans (SSet.yonedaEquiv.injective ?_)
  exact (SSet.yonedaEquiv_comp _ _).trans rfl

/-- The cells along the map are the cells of the simplices. -/
theorem fixedToLine_lineCell {a : ℕ}
    (w : ((fixedRow (τ := τ) hA m) _⦋a⦌) _⦋0⦌) :
    (lineCell ((repointed A (pointingTarget τ)).obj m) a).app (op ⦋0⦌)
        (rowCell (((fixedι (rowLabels hA m)).app _).app _ w).1) =
      ((fixedToLine hA m).app (op ⦋a⦌)).app (op ⦋0⦌) w :=
  markLine_lineCell m (repointed A (pointingTarget τ)) (markingsProj (readingMarks hA))
    (fixedι (rowLabels hA m)) w

section Reading

variable {m : ℕ} [SSet.KanComplex (Q.obj m)] (hT : IsSymmetricMonoidalComplete A)
  (hx : ∀ (j : levelPoint ((A.obj m).cells 1) 0), levelObject (markObj (A.obj m) j) = j)
  (hR : IsSegalSpace (readingRow (τ := τ) hA (m : SegalGamma)))

include hx in
/-- The mark of the new object is the object read. -/
theorem markedObj_objectEnd_fixedToLine
    (p : HoPoint (isSegalSpace_fixedRow (τ := τ) hA (m : SegalGamma) hR)) :
    markedObj (hT.2 m) (objectEnd (pointingTarget τ) (𝟙 (repointed A (pointingTarget τ)))
        (((fixedToLine hA m).app (op ⦋0⦌)).app (op ⦋0⦌) p.point)) =
      ((pointReading hA (m : SegalGamma) hR).obj p).obj := by
  refine congrArg MarkedBicat.mk ((hx _).trans
    (Eq.trans ?_ (mark_obj_pointEdgeFunctor p.point).symm))
  refine congrArg (objectMark (pointingTarget τ) (m : SegalGamma)) ?_
  refine (congrArg (fun k => k.app (op ⦋0⦌) p.point) (fixedToLine_comp_lineMark hA m)).trans ?_
  exact (discreteVertexMap_app_zero id _).trans (fixedLabel_eq p.point 0).symm

variable (hB : IsSymmetricMonoidal (repointed A (pointingTarget τ)))
  [SSet.KanComplex (((A.obj m).slice 0 (zeroIndex (n + 2))) _⦋0⦌)]

/-- **A morphism of the fixed row goes to the class of the 1-morphism it is read as.** -/
theorem map_pointReading_pins
    {p q : HoPoint (isSegalSpace_fixedRow (τ := τ) hA (m : SegalGamma) hR)} (c : p ⟶ q)
    {f : MarkedArr (cellsMarked hA (m : SegalGamma))
      ((pointReading hA (m : SegalGamma) hR).obj p).obj
      ((pointReading hA (m : SegalGamma) hR).obj q).obj}
    {π : FFT.Pointing ((pointReading hA (m : SegalGamma) hR).obj p).point
      ((pointReading hA (m : SegalGamma) hR).obj q).point f}
    (h : (pointReading hA (m : SegalGamma) hR).map c = FFT.PointedObj.homMk f π) :
    (gammaFunctor (hoPointsMap hB hT.1 (𝟙 _ ≫ repointedι A (pointingTarget τ))) m).map
        ((HoPoint.map (hZ' := isSegalSpace_firstSlice hB m) (fixedToLine hA m)).map c) ≫
        (objectPathIso hT (pointingTarget τ) hB (𝟙 _) hx _).hom =
      (objectPathIso hT (pointingTarget τ) hB (𝟙 _) hx _).hom ≫
        (hoPointsFunctor hT m).map (markedClass (hT.2 m)
          (markedObj_objectEnd_fixedToLine hA hT hx hR p)
          (markedObj_objectEnd_fixedToLine hA hT hx hR q) f) := by
  refine map_comp_objectPathIso_of_constant hT hB (𝟙 _) hx (fixedToLine hA m)
    (exists_fixedToLine_const hA m) c _ _ _ fun w z hw hz => ?_
  obtain rfl : z = rowCell (((fixedι (rowLabels hA (m : SegalGamma))).app _).app _ w).1 :=
    (isIso_iff_bijective _).1 (inferInstance : IsIso ((lineCell
      ((repointed A (pointingTarget τ)).obj (m : SegalGamma)) 1).app (op ⦋0⦌))) |>.1
        (hz.trans (fixedToLine_lineCell hA m w).symm)
  let x := (((fixedι (rowLabels hA (m : SegalGamma))).app _).app _ w).1
  obtain ⟨X, Y, f₀, π₀, hv, hf₀⟩ := (valueMarking x hA
    (((fixedι (rowLabels hA (m : SegalGamma))).app _).app _ w).2).exists_valueArrow_eq
      (congrArg MarkedBicat.mk (valueSimplex_base x hA)) (Fin.zero_le (1 : Fin 2))
  obtain ⟨f', hf', ⟨i⟩⟩ := FFT.PointedObj.exists_iso_of_arrow_eq
    ((congrArg Arrow.mk h).symm.trans ((mapArrow_pointReading hR c hw.symm).trans hv))
  exact ⟨f', hf'.trans (hf₀.trans
    ((CobordismLow.DimensionTwo.DualPart.edgeOf_self _).trans (valueSimplex_simplex x hA))),
    ⟨isoOfCell i⟩⟩

end Reading

end BraidedDualizability.FramedPart

end

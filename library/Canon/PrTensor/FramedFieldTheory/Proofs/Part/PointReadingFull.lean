/-
The reading of the fixed rows is full.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointReading
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedLifts
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RowPointings

/-!
# Fullness of the reading of the fixed rows

The value of a point of the fixed row is the pinned edge of its new object. Between two points
every pinned edge with a pointing is the value of an edge: its change of objects exists, and its
markings are the pointings.

## Main results

* `BraidedDualizability.FramedPart.fixedLabel`, `point_obj_pointEdgeFunctor`,
  `mark_obj_pointEdgeFunctor`
* `BraidedDualizability.FramedPart.mk_eq_of_fixedLabel_eq`
* `BraidedDualizability.FramedPart.exists_arrow_pointEdgeFunctor_eq`, `full_pointReading`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a : MarkedBicat h}

/-- Pointed objects with equal points are equal. -/
theorem PointedObj.eq_of_edge {P Q : PointedObj a} (e : P.point.edge = Q.point.edge) : P = Q := by
  obtain ⟨b, p⟩ := P
  obtain ⟨c, q⟩ := Q
  obtain ⟨-, rfl⟩ := markedBicat_eq (p := p) (p' := q) e
  obtain rfl := markedArr_ext (f := p) (g := q) e
  rfl

/-- Morphisms of pointed objects with equal edges and pointings are equal. -/
theorem PointedObj.arrow_homMk_eq {P Q P' Q' : PointedObj a} {f : MarkedArr h P.obj Q.obj}
    {π : Pointing P.point Q.point f} {f' : MarkedArr h P'.obj Q'.obj}
    {π' : Pointing P'.point Q'.point f'} (eP : P.point.edge = P'.point.edge)
    (eQ : Q.point.edge = Q'.point.edge) (ef : f.edge = f'.edge)
    (eπ : HoPoint.arrow π = HoPoint.arrow π') :
    Arrow.mk (PointedObj.homMk f π) = Arrow.mk (PointedObj.homMk f' π') := by
  obtain rfl := PointedObj.eq_of_edge eP
  obtain rfl := PointedObj.eq_of_edge eQ
  obtain rfl := markedArr_ext (f := f) (g := f') ef
  rw [HoPoint.arrow_injective eπ]

/-- The morphisms of a marking, as morphisms between given pointed objects. -/
theorem ChainData.Marking.valueArrow_markMapId {n : ℕ} {P : ChainData h n} (m : P.Marking)
    (ha : (markMapId h).obj P.base = a) {i j : Fin (n + 1)} (hij : i ≤ j) {X Y : PointedObj a}
    {f : MarkedArr h X.obj Y.obj} {π : Pointing X.point Y.point f}
    (eX : (P.point i).edge = X.point.edge) (eY : (P.point j).edge = Y.point.edge)
    (ef : (P.arr i j hij).edge = f.edge)
    (eπ : HoPoint.arrow (m.pointing i j hij) = HoPoint.arrow π) :
    m.valueArrow (markMapId h) ha hij = Arrow.mk (PointedObj.homMk f π) := by
  obtain rfl : P.base = a := ha
  refine Eq.trans ?_ (PointedObj.arrow_homMk_eq (P := P.pointedObj i) (Q := P.pointedObj j)
    (f := P.arr i j hij) (π := m.pointing i j hij) eX eY ef eπ)
  exact congrArg (fun T : PointedObj P.base ⥤ PointedObj P.base =>
    T.mapArrow.obj (Arrow.mk (m.functor.map (homOfLE hij)))) (mapPointed_id rfl)

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {hY : ∀ a, IsSegalSpace (Y.obj a)}
  {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)} {e : levelPoint Y 0}

/-- The value of a point is the pointed object of its values. -/
theorem MarkedFamilies.obj_postcomp_eval {Z : SimplicialObject SSet.{u}}
    {M : MarkedFamilies hY hc e Z} (hM : M.IsConstant) (z : (Z _⦋0⦌) _⦋0⦌)
    (hb : (markMapId (isMarked_pinned hY hc)).obj ((M.family z).value hY hc).chain.base = ⟨e⟩) :
    ((edgeFunctor hM).postcomp (mapPointed (evalMarkMap hY hc pointVertexZero)
        evalMarkMap_obj_baseObj)).obj (SSet.π₀.mk z) =
      (mapPointed (markMapId (isMarked_pinned hY hc)) hb).obj
        (((M.family z).value hY hc).chain.pointedObj 0) :=
  (congrArg Comma.left ((M.family z).valueArrow_valueMarking (M.marking z) hb
    evalMarkMap_obj_baseObj (le_refl 0))).symm

/-- The point of a pointed object keeps its edge along the identity. -/
theorem edge_obj_mapPointed_id {b : MarkedBicat h} (hb : (markMapId h).obj b = a)
    (P : PointedObj b) : ((mapPointed (markMapId h) hb).obj P).point.edge = P.point.edge := by
  obtain rfl : b = a := hb
  exact congrArg (fun T : PointedObj b ⥤ PointedObj b => (T.obj P).point.edge)
    (mapPointed_id rfl)

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {hA : ∀ m, IsNUpleSegal (A.obj m)}
  {m : SegalGamma}

/-- The image of a new object is the end of its pointing edge. -/
theorem objectMark_pointingTarget (q : (Q.obj m) _⦋0⦌) :
    objectMark (pointingTarget τ) m q = pointEnd ((τ.app m).app (op ⦋0⦌) q) := by
  show ((A.obj m).map (simplexIndexIso n ⦋0⦌).hom.op).app (op ⦋0⦌)
    (((A.obj m).map (simplexIndexIso n ⦋0⦌).inv.op).app (op ⦋0⦌) _) = _
  rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, Iso.hom_inv_id]
  simp
  rfl

/-- The new object at a vertex of a point of the fixed row. -/
abbrev fixedLabel {a : ℕ} (w : ((fixedRow (τ := τ) hA m) _⦋a⦌) _⦋0⦌) (v : Fin (a + 1)) :
    (Q.obj m) _⦋0⦌ :=
  repointedObject (rowCell (((fixedι (rowLabels hA m)).app _).app _ w).1) v

/-- The new objects are the fixed labels. -/
theorem fixedLabel_eq {a : ℕ} (w : ((fixedRow (τ := τ) hA m) _⦋a⦌) _⦋0⦌) (v : Fin (a + 1)) :
    fixedLabel w v = ((fixedLabels (rowLabels hA m)).app (op ⦋a⦌)).app (op ⦋0⦌) w v := by
  have h := congrArg (fun φ => φ.app (op ⦋0⦌))
    (isPullback_fixedRows (rowLabels (τ := τ) hA m) (op ⦋a⦌)).w
  refine (repointedObject_rowCell _ v).trans ((congrArg SSet.yonedaEquiv
    (readPoint_rowElement hA m (((fixedι (rowLabels hA m)).app _).app _ w) v)).trans ?_)
  exact (Equiv.apply_symm_apply _ _).trans ((congrFun (ConcreteCategory.congr_hom h w) v).trans
    (discreteVertexMap_app_zero id _))

/-- The new object of an end is that at the vertex. -/
theorem fixedLabel_map {a : ℕ} (w : ((fixedRow (τ := τ) hA m) _⦋a⦌) _⦋0⦌) (v : Fin (a + 1)) :
    fixedLabel (((fixedRow hA m).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op).app (op ⦋0⦌) w) 0 =
      fixedLabel w v := by
  rw [fixedLabel_eq, fixedLabel_eq, ← NatTrans.comp_app_apply,
    (fixedLabels (rowLabels hA m)).naturality, NatTrans.comp_app_apply]
  rfl

/-- Points with the same new object are in one component. -/
theorem mk_eq_of_fixedLabel_eq [SSet.KanComplex (Q.obj m)]
    (hR : IsSegalSpace (readingRow (τ := τ) hA m))
    {w w' : ((fixedRow (τ := τ) hA m) _⦋0⦌) _⦋0⦌} (h : fixedLabel w 0 = fixedLabel w' 0) :
    SSet.π₀.mk w = SSet.π₀.mk w' := by
  have := fibration_rowLabels (τ := τ) hA m
  refine (isWeakEquivalence_fixedObjects hR
    (isWeakEquivalence_rowLabels hA m)).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact congrArg SSet.π₀.mk ((fixedLabel_eq w 0).symm.trans (h.trans (fixedLabel_eq w' 0)))

/-- **The value of a point is the edge of its new object.** -/
theorem point_obj_pointEdgeFunctor (w : ((fixedRow (τ := τ) hA m) _⦋0⦌) _⦋0⦌) :
    ((pointEdgeFunctor hA m).obj (SSet.π₀.mk w)).point.edge =
      pointEdge ((τ.app m).app (op ⦋0⦌) (fixedLabel w 0)) :=
  (congrArg (fun P : FFT.PointedObj (cellsBase hA m) => P.point.edge)
      (FFT.MarkedFamilies.obj_postcomp_eval (isConstant_fixedFamilies hA m) w
        (congrArg MarkedBicat.mk
          (valueSimplex_base (((fixedι (rowLabels hA m)).app _).app _ w).1 hA)))).trans
    ((FFT.edge_obj_mapPointed_id _ _).trans
      (valueSimplex_point (((fixedι (rowLabels hA m)).app _).app _ w).1 hA 0))

/-- The object of the value of a point is the image of its new object. -/
theorem mark_obj_pointEdgeFunctor (w : ((fixedRow (τ := τ) hA m) _⦋0⦌) _⦋0⦌) :
    ((pointEdgeFunctor hA m).obj (SSet.π₀.mk w)).obj.mark =
      objectMark (pointingTarget τ) m (fixedLabel w 0) := by
  rw [objectMark_pointingTarget]
  refine ((pointEdgeFunctor hA m).obj (SSet.π₀.mk w)).point.end_eq.symm.trans ?_
  rw [point_obj_pointEdgeFunctor]
  exact markOf_endOf_pointEdge _

/-- Every vertex of a change of objects at the index of cells is that of a vertex of the rows. -/
theorem rowCell_surjective {a : ℕ}
    (z : (((repointed A (pointingTarget τ)).obj m).obj (op (cellIndex n ⦋a⦌ ⦋0⦌))) _⦋0⦌) :
    ∃ x, rowCell x = z := by
  have := isIso_relabelFirst n (zeroIndex (n + 1))
  have : IsIso (Prod.mkHom (𝟙 (⦋a⦌ : SimplexCategory))
      (relabelFirst n (zeroIndex (n + 1)))) := by
    rw [isIso_prod_iff]
    exact ⟨inferInstance, inferInstance⟩
  have : IsIso (rowIndexHom n ⦋a⦌) := inferInstance
  let φ := ((repointed A (pointingTarget τ)).obj m).map (rowIndexHom n ⦋a⦌).op
  refine ⟨(inv φ).app (op ⦋0⦌) z, ?_⟩
  exact (NatTrans.comp_app_apply (inv φ) φ _ _).symm.trans (ConcreteCategory.congr_hom
    (NatTrans.congr_app (IsIso.inv_hom_id φ) (op ⦋0⦌)) z)

/-- **Every pointed edge between the values of two points is the value of an edge.** -/
theorem exists_arrow_pointEdgeFunctor_eq (w₀ w₁ : ((fixedRow (τ := τ) hA m) _⦋0⦌) _⦋0⦌)
    (f : (pointEdgeFunctor hA m).obj (SSet.π₀.mk w₀) ⟶
      (pointEdgeFunctor hA m).obj (SSet.π₀.mk w₁)) :
    ∃ w : ((fixedRow (τ := τ) hA m) _⦋1⦌) _⦋0⦌, fixedLabel w 0 = fixedLabel w₀ 0 ∧
      fixedLabel w 1 = fixedLabel w₁ 0 ∧
        (pointEdgeFunctor hA m).arrow (SSet.π₀.mk w) = Arrow.mk f := by
  obtain ⟨g, π, rfl⟩ := FFT.PointedObj.homMk_surjective f
  let q : Fin 2 → (Q.obj m) _⦋0⦌ := ![fixedLabel w₀ 0, fixedLabel w₁ 0]
  have hq : (marksApp (op ⦋1⦌) (op ⦋0⦌)).app (op ⦋0⦌) g.edge =
      fun v => objectMark (pointingTarget τ) m (q v) := by
    refine (marksOf_edge (hr := cellsRow hA m) (hc := cellsColumn hA m) g).trans
      (funext fun v => ?_)
    fin_cases v
    · exact mark_obj_pointEdgeFunctor w₀
    · exact mark_obj_pointEdgeFunctor w₁
  obtain ⟨z, hz, hzq⟩ := exists_repointed_of_pin g.edge q
    ((const_comp_marksApp_iff (Y := (A.obj m).cells 1) g.edge _).2 hq)
  obtain ⟨x, rfl⟩ := rowCell_surjective z
  have e₀ := (valueSimplex_point x hA 0).trans ((congrArg
    (fun t => pointEdge ((τ.app m).app (op ⦋0⦌) t)) (hzq 0)).trans
      (point_obj_pointEdgeFunctor w₀).symm)
  have e₁ := (valueSimplex_point x hA 1).trans ((congrArg
    (fun t => pointEdge ((τ.app m).app (op ⦋0⦌) t)) (hzq 1)).trans
      (point_obj_pointEdgeFunctor w₁).symm)
  obtain ⟨s, hs, -⟩ := (valueSimplex x hA).existsUnique_marking_arrow
    (p := ((pointEdgeFunctor hA m).obj (SSet.π₀.mk w₀)).point)
    (q := ((pointEdgeFunctor hA m).obj (SSet.π₀.mk w₁)).point) (f := g)
    e₀ e₁
    ((valueSimplex_simplex x hA).trans hz) π
  obtain ⟨y, rfl⟩ := (bijective_valueMarking x hA).2 s
  obtain ⟨w, hw⟩ := app_fixedι_surjective (d := rowLabels (τ := τ) hA m) (op ⦋1⦌) ⟨x, y⟩
  have hl : ∀ v, fixedLabel w v = q v := fun v =>
    (congrArg (fun p => repointedObject (rowCell p.1) v) hw).trans (hzq v)
  refine ⟨w, hl 0, hl 1, (arrow_pointEdgeFunctor hA m w).trans ?_⟩
  rw [hw]
  refine FFT.ChainData.Marking.valueArrow_markMapId (valueMarking x hA y) _ _ ?_ ?_ ?_ hs.symm
  · exact e₀
  · exact e₁
  · exact (CobordismLow.DimensionTwo.DualPart.edgeOf_self _).trans
      ((valueSimplex_simplex x hA).trans hz)

/-- **The reading of the fixed row is full.** -/
theorem full_pointReading [SSet.KanComplex (Q.obj m)]
    (hR : IsSegalSpace (readingRow (τ := τ) hA m)) : (pointReading hA m hR).Full := by
  refine FFT.EdgeFunctor.full _ fun x y f => ?_
  obtain ⟨w₀, rfl⟩ := SSet.π₀.mk_surjective x
  obtain ⟨w₁, rfl⟩ := SSet.π₀.mk_surjective y
  obtain ⟨w, h₀, h₁, hw⟩ := exists_arrow_pointEdgeFunctor_eq w₀ w₁ f
  exact ⟨SSet.π₀.mk w, (SSet.mapπ₀_mk _ _).trans
      (mk_eq_of_fixedLabel_eq hR ((fixedLabel_map w 0).trans h₀)),
    (SSet.mapπ₀_mk _ _).trans (mk_eq_of_fixedLabel_eq hR ((fixedLabel_map w 1).trans h₁)), hw⟩

end BraidedDualizability.FramedPart

end

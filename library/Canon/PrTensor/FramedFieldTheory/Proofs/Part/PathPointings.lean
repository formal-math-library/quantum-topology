/-
The pointings of the ends of a marked edge.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkValue
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PathMarkEdges
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PathValues
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedFaithful
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RowPointings

/-!
# The monodromy of the pointings of a marked edge

Along an edge of marked simplices of length one with constant new objects the pinned cells of the
rows form a path with fixed marks. The marking of the edge is a pointing over this path, and the
evaluation at the start is bijective on cells; so the pointing at the end is the pointing at the
start moved along the cell of the path.

## Main results

* `BraidedDualizability.FFT.eq_moveTo_of_powerPointing`: for a pointing over a path.
* `BraidedDualizability.FramedPart.readCell_rowComparison`, `readPoint_rowComparison`,
  `readPath_rowComparison`: the components of a row at an index of cells.
* `BraidedDualizability.FramedPart.pointing_eq_of_markedEdge`: for a marked edge.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

section Marked

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c a' b' c' : MarkedBicat h}
  {p : MarkedArr h a b} {q : MarkedArr h a c} {f : MarkedArr h b c} {p' : MarkedArr h a' b'}
  {q' : MarkedArr h a' c'} {f' : MarkedArr h b' c'}

/-- Equal pointings over equal edges have equal arrows. -/
theorem arrow_eq_of_pointing_heq (ep : p.edge = p'.edge) (eq : q.edge = q'.edge)
    (ef : f.edge = f'.edge) {π : Pointing p q f} {π' : Pointing p' q' f'} (e : HEq π π') :
    HoPoint.arrow π = HoPoint.arrow π' := by
  obtain ⟨rfl, rfl⟩ := markedBicat_eq ep
  obtain ⟨-, rfl⟩ := markedBicat_eq eq
  obtain rfl := markedArr_ext ep
  obtain rfl := markedArr_ext eq
  obtain rfl := markedArr_ext ef
  exact congrArg HoPoint.arrow (eq_of_heq e)

end Marked

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {hY : ∀ a, IsSegalSpace (Y.obj a)}
  {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- The evaluation at a vertex of a simplex is bijective on cells. -/
theorem bijective_cell_evalMarkMap_simplex {d : ℕ} (v : (Δ[d] : SSet.{u}) _⦋0⦌)
    {a b : MarkedBicat (isMarked_pinned_powerSpace hY hc d)}
    (f g : MarkedArr (isMarked_pinned_powerSpace hY hc d) a b) :
    Function.Bijective fun α : f.point ⟶ g.point => (evalMarkMap hY hc v).cell α := by
  have hW : ∀ a b, IsWeakEquivalence (((powerEval Y v).app a).app b) := fun a b => by
    have := (hY a).kanComplex_obj b
    exact IsWeakEquivalence.of_comp_left (isWeakEquivalence_constFamily d _)
      ((congrArg IsWeakEquivalence (constFamily_evalAt v _)).mpr (isWeakEquivalence_id _))
  exact FramedPart.bijective_cell_pinnedMarkMap (powerEval Y v) hY hc (fun b => hW _ b)
    (fun b => hW _ b) f g

/-- A pointing over a path is determined by its value at the start. -/
theorem injective_mapPointing_evalMarkMap {d : ℕ} (v : (Δ[d] : SSet.{u}) _⦋0⦌)
    {a b c : MarkedBicat (isMarked_pinned_powerSpace hY hc d)}
    {p : MarkedArr (isMarked_pinned_powerSpace hY hc d) a b}
    {q : MarkedArr (isMarked_pinned_powerSpace hY hc d) a c}
    {f : MarkedArr (isMarked_pinned_powerSpace hY hc d) b c} :
    Function.Injective fun π : Pointing p q f => mapPointing (evalMarkMap hY hc v) π :=
  fun _ _ e => (bijective_cell_evalMarkMap_simplex v q (compArr p f)).1
    ((cancel_mono ((evalMarkMap hY hc v).compCell p f)).1 e)

variable {a b c : MarkedBicat (isMarked_pinned hY hc)}
  {p : MarkedArr (isMarked_pinned hY hc) a b} {q : MarkedArr (isMarked_pinned hY hc) a c}
  {g g' : MarkedArr (isMarked_pinned hY hc) b c}
  {a' b' c' : MarkedBicat (isMarked_pinned_powerSpace hY hc 1)}
  {P : MarkedArr (isMarked_pinned_powerSpace hY hc 1) a' b'}
  {Q : MarkedArr (isMarked_pinned_powerSpace hY hc 1) a' c'}
  {K : MarkedArr (isMarked_pinned_powerSpace hY hc 1) b' c'}

/-- **A pointing over a path has at the end the pointing at the start moved along the cell of the
path.** -/
theorem eq_moveTo_of_powerPointing (R : (Δ[1] : SSet.{u}) ⟶ ((pinned Y) _⦋1⦌) _⦋0⦌)
    {φ : g.point ⟶ g'.point}
    (hφ : HoPoint.arrow φ = (pathArrow R).map (constMap ((pinned Y) _⦋1⦌)))
    (hP : P.edge = mapPoint (pinnedMap (powerConst Δ[1] Y)) p.edge)
    (hQ : Q.edge = mapPoint (pinnedMap (powerConst Δ[1] Y)) q.edge)
    (hK : K.edge = pathPoint R) (π : Pointing P Q K) {ψ₀ : Pointing p q g}
    {ψ₁ : Pointing p q g'}
    (h₀ : HoPoint.arrow ψ₀ = HoPoint.arrow
      (mapPointing (evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm 0)) π))
    (h₁ : HoPoint.arrow ψ₁ = HoPoint.arrow
      (mapPointing (evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm 1)) π)) :
    ψ₁ = moveTo ψ₀ φ := by
  have hend₀ : pathEnd R 0 = g.edge :=
    ((constMap_app_zero_apply _ _).symm.trans (congrArg HoArrow.src hφ).symm)
  have hend₁ : pathEnd R 1 = g'.edge :=
    ((constMap_app_zero_apply _ _).symm.trans (congrArg HoArrow.tgt hφ).symm)
  have hR₀ : intervalVertex 0 ≫ R = SSet.const g.edge :=
    (eq_const_yonedaEquiv _).trans (congrArg SSet.const hend₀)
  obtain ⟨k, π', hk, e₀, e₁⟩ := exists_pointing_of_path ψ₀ R hR₀ hφ
  obtain ⟨π'', hπ''⟩ := exists_pointing_of_edges (h' := isMarked_pinned hY hc) π
    (p' := (constMarkMap hY hc 1).arr p) (q' := (constMarkMap hY hc 1).arr q) (f' := k)
    hP hQ (hK.trans hk.symm)
  let E := fun i : Fin 2 =>
    evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌)
  have hconst : ∀ (i : Fin 2) {x y : MarkedBicat (isMarked_pinned hY hc)}
      (t : MarkedArr (isMarked_pinned hY hc) x y),
      ((E i).arr ((constMarkMap hY hc 1).arr t)).edge = t.edge := fun i x y t =>
    congrArg (fun F : MarkMap (isMarked_pinned hY hc) (isMarked_pinned hY hc) =>
      mapPoint F.space t.edge) (markMapComp_const_eval hY hc _) |>.trans rfl
  have hk' : ∀ (i : Fin 2), ((E i).arr k).edge = pathEnd R i := fun i =>
    (congrArg (mapPoint (E i).space) hk).trans (mapPoint_powerEval_pathPoint R i)
  have a₀ : HoPoint.arrow (mapPointing (E 0) π') = HoPoint.arrow ψ₀ :=
    arrow_eq_of_pointing_heq (hconst 0 p) (hconst 0 q) ((hk' 0).trans hend₀) e₀
  have a₁ : HoPoint.arrow (mapPointing (E 1) π') = HoPoint.arrow (moveTo ψ₀ φ) :=
    arrow_eq_of_pointing_heq (hconst 1 p) (hconst 1 q) ((hk' 1).trans hend₁) e₁
  obtain rfl : π'' = π' := injective_mapPointing_evalMarkMap _
    (HoPoint.arrow_injective (((hπ'' (E 0)).trans h₀.symm).trans a₀.symm))
  exact HoPoint.arrow_injective ((h₁.trans (hπ'' (E 1)).symm).trans a₁)

/-- **A marking of a family over the interval has at the end the pointing at the start moved along
the cell of the path.** -/
theorem FamilyObj.eq_whiskerLeft_of_marking {e : levelPoint Y 0}
    {a b c : MarkedBicat (isMarked_pinned hY hc)} {p : a ⟶ b} {q : a ⟶ c} {g g' : b ⟶ c}
    {hr : ∀ a, IsSegalSpace ((powerSpace (Δ[1] : SSet.{u}) Y).obj a)}
    {hr' : ∀ b, IsSegalSpace (powerSpace (Δ[1] : SSet.{u}) Y ⋙ (evaluation _ _).obj b)}
    (F : SimplexFamily Y e (Δ[1] : SSet.{u}) 1)
    (y : (F.pointed (isMarked_pinned_powerSpace hY hc 1)).chain.Marking)
    (R : (Δ[1] : SSet.{u}) ⟶ ((pinned Y) _⦋1⦌) _⦋0⦌)
    {φ : g ⟶ g'}
    (hφ : HoPoint.arrow φ = (pathArrow R).map (constMap ((pinned Y) _⦋1⦌)))
    (hP : (F.pointed (isMarked_pinned_powerSpace hY hc 1)).point 0 =
      mapPoint (pinnedMap (powerConst Δ[1] Y)) p.edge)
    (hQ : (F.pointed (isMarked_pinned_powerSpace hY hc 1)).point 1 =
      mapPoint (pinnedMap (powerConst Δ[1] Y)) q.edge)
    (hK : (F.pointed (isMarked_pinned_powerSpace hY hc 1)).simplex = pathPoint R)
    {ψ₀ : q ⟶ p ≫ g} {ψ₁ : q ⟶ p ≫ g'}
    (h₀ : HoPoint.arrow ψ₀ = HoPoint.arrow (mapPointing
      (evalMap (P := ⟨Y, e, Δ[1], hr, hr', 1, F⟩) hY hc (SSet.stdSimplex.obj₀Equiv.symm 0))
      (y.pointing 0 1 (Fin.zero_le _))))
    (h₁ : HoPoint.arrow ψ₁ = HoPoint.arrow (mapPointing
      (evalMap (P := ⟨Y, e, Δ[1], hr, hr', 1, F⟩) hY hc (SSet.stdSimplex.obj₀Equiv.symm 1))
      (y.pointing 0 1 (Fin.zero_le _)))) :
    ψ₁ = ψ₀ ≫ Bicategory.whiskerLeft p φ :=
  eq_moveTo_of_powerPointing R hφ
    (P := (F.pointed (isMarked_pinned_powerSpace hY hc 1)).chain.point 0)
    (Q := (F.pointed (isMarked_pinned_powerSpace hY hc 1)).chain.point 1)
    hP hQ ((CobordismLow.DimensionTwo.DualPart.edgeOf_self _).trans hK)
    (y.pointing 0 1 (Fin.zero_le _)) h₀ h₁

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {m : SegalGamma}

section Levels

variable {a : ℕ}

/-- The relabelling of a row as a level of cells is inverse to the face at the vertex. -/
theorem markFace_comp_rowIndexHom :
    markFace (cellIndex n ⦋a⦌ ⦋0⦌) (0 : Fin 1) ≫ rowIndexHom n ⦋a⦌ = 𝟙 _ := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun i => ?_) i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

variable (b : Δ[1] ⟶ (rowObjects (repointed A (pointingTarget τ))).obj (m, op ⦋a⦌))

/-- The same simplices at the index of cells. -/
abbrev rowCells : Δ[1] ⟶ ((repointed A (pointingTarget τ)).obj m).obj
    (op (cellIndex n ⦋a⦌ ⦋0⦌)) :=
  b ≫ ((repointed A (pointingTarget τ)).obj m).map (rowIndexHom n ⦋a⦌).op

/-- The faces of the cells of a simplex of a row are the simplex. -/
theorem faceSimplices_rowCells : faceSimplices (rowCells b) (0 : Fin 1) = b := by
  refine (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) ?_).trans (Category.comp_id b))
  refine (((repointed A (pointingTarget τ)).obj m).map_comp _ _).symm.trans ?_
  exact (congrArg (fun t => ((repointed A (pointingTarget τ)).obj m).map (Quiver.Hom.op t))
    markFace_comp_rowIndexHom).trans (CategoryTheory.Functor.map_id _ _)

/-- The vertex of the point is the identity. -/
theorem const_zero_vertex_eq_id : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ :=
  SimplexCategory.isTerminalZero.hom_ext _ _

/-- The cell of a simplex of a row is that of its image at the index of cells. -/
theorem readCell_rowComparison :
    readCell (b ≫ (rowComparison τ).app (m, op ⦋a⦌)) = rowCells b ≫
      ((repointedι A (pointingTarget τ)).app m).app (op (cellIndex n ⦋a⦌ ⦋0⦌)) := by
  refine Eq.trans ?_ ((readCell_faceElement (rowCells b) (0 : Fin 1)).trans ?_)
  · rw [elementMap_faceElement, ← faceSimplices_rowComparison, faceSimplices_rowCells]
  · rw [const_zero_vertex_eq_id, op_id, CategoryTheory.Functor.map_id]
    exact Category.comp_id _

variable (v : Fin (a + 1))

/-- The new object of a simplex of a row is that of its image at the index of cells. -/
theorem readPoint_rowComparison :
    readPoint (b ≫ (rowComparison τ).app (m, op ⦋a⦌)) v =
      rowCells b ≫ repointedObjectMap v := by
  refine Eq.trans ?_ (readPoint_faceElement (rowCells b) (0 : Fin 1) v)
  rw [elementMap_faceElement, ← faceSimplices_rowComparison, faceSimplices_rowCells]

/-- The path of a simplex of a row is that of its image at the index of cells. -/
theorem readPath_rowComparison :
    readPath (b ≫ (rowComparison τ).app (m, op ⦋a⦌)) v =
      rowCells b ≫ repointedPinsMap v := by
  refine Eq.trans ?_ ((readPath_faceElement (rowCells b) (0 : Fin 1) v).trans ?_)
  · rw [elementMap_faceElement, ← faceSimplices_rowComparison, faceSimplices_rowCells]
  · rw [const_zero_vertex_eq_id, op_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    exact Category.comp_id _

end Levels

/-- **The point of a constant new object is the constant family of its pinned edge.** -/
theorem pointed_point_of_const {d a : ℕ} (hA : ∀ m, IsNUpleSegal (A.obj m))
    (b : (Δ[d] : SSet.{u}) ⟶ (pointedRow τ).obj (m, op ⦋a⦌)) (v : Fin (a + 1))
    {q : (Q.obj m) _⦋0⦌} (hq : readPoint b v = SSet.const q) :
    ((readFamily b).pointed
        (FFT.isMarked_pinned_powerSpace (cellsRow hA m) (cellsColumn hA m) d)).point v =
      mapPoint (pinnedMap (FFT.powerConst Δ[d] ((A.obj m).cells 1)))
        (pointEdge ((τ.app m).app (op ⦋0⦌) q)) := by
  let Y := (A.obj m).cells 1
  let r : (Δ[0] : SSet.{u}) ⟶ Q.obj m := SSet.const q
  let κ : (Δ[d] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  let t : (Δ[0] : SSet.{u}) ⟶ (Y _⦋0⦌) _⦋0⦌ :=
    pointEdgeMap (τ := τ) r ≫ FFT.vertexMap Y (1 : Fin 2)
  have h₀ : ∀ w : Fin 2, pointEdgeMap (τ := τ) r ≫ FFT.vertexMap Y w =
      ![pointStartMap (τ := τ) r, t ≫ pathSpace.const _] w ≫ pathSpace.ev _ 0 :=
    Fin.forall_fin_two.2 ⟨pointStartMap_zero r,
      ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (pathSpace.const_ev _ 0)).trans
        (Category.comp_id _))).symm⟩
  have h₁ : ∀ w : Fin 2, ![SSet.const (baseVertex A e m), t] w =
      ![pointStartMap (τ := τ) r, t ≫ pathSpace.const _] w ≫ pathSpace.ev _ 1 :=
    Fin.forall_fin_two.2 ⟨pointStartMap_one r,
      ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (pathSpace.const_ev _ 1)).trans
        (Category.comp_id _))).symm⟩
  have hr : κ ≫ r = readPoint b v := (SSet.comp_const _ _).trans hq.symm
  have het : κ ≫ pointEdgeMap (τ := τ) r = (readFamily b).edge v :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hr)
  have htt : κ ≫ t = (readFamily b).target v :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) het)
  have hz : mapPoint (pinnedMap (FFT.powerEval Y FFT.pointVertexZero))
      (FFT.pinnedPowerPoint (pointEdgeMap (τ := τ) r) _ _ h₀ h₁) =
      pointEdge ((τ.app m).app (op ⦋0⦌) q) :=
    (mapPoint_powerEval_pointEdge (τ := τ) r _ _ h₀ h₁ rfl rfl rfl rfl).trans
      (congrArg (fun z => pointEdge ((τ.app m).app (op ⦋0⦌) z)) (SSet.yonedaEquiv_const q))
  have hm : ∀ w : Fin 2, κ ≫ ![SSet.const (baseVertex A e m), t] w =
      (readFamily b).pointMarks v w := Fin.forall_fin_two.2 ⟨SSet.comp_const _ _, htt⟩
  have hp : ∀ w : Fin 2, κ ≫ ![pointStartMap (τ := τ) r, t ≫ pathSpace.const _] w =
      (readFamily b).pointPaths v w :=
    Fin.forall_fin_two.2 ⟨(Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hr),
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) htt)⟩
  have hP : mapPoint (pinnedMap (FFT.powerRestrict κ Y))
      (FFT.pinnedPowerPoint (pointEdgeMap (τ := τ) r) _ _ h₀ h₁) =
      FFT.pinnedPowerPoint ((readFamily b).edge v) ((readFamily b).pointMarks v)
        ((readFamily b).pointPaths v) ((readFamily b).pointPaths_zero v)
        ((readFamily b).pointPaths_one v) :=
    FFT.mapPoint_powerRestrict_pinnedPowerPoint _ _ _ h₀ h₁ κ het hm hp _ _
  have hcomp : pinnedMap (FFT.powerEval Y FFT.pointVertexZero) ≫
      pinnedMap (FFT.powerConst Δ[d] Y) = pinnedMap (FFT.powerRestrict κ Y) := by
    rw [Bridge.pinnedMap_comp, FFT.powerEval_comp_powerConst]
  refine hP.symm.trans (Eq.trans ?_ (congrArg (mapPoint (pinnedMap (FFT.powerConst Δ[d] Y))) hz))
  exact congrArg (fun f => mapPoint f _) hcomp.symm

/-- The marks of new objects, read from the edges of the new objects. -/
theorem pointEdgeMap_comp_vertexMap_one (r : (Δ[1] : SSet.{u}) ⟶ Q.obj m) {q : (Q.obj m) _⦋0⦌}
    (hr : r = SSet.const q) :
    pointEdgeMap (τ := τ) r ≫ FFT.vertexMap ((A.obj m).cells 1) (1 : Fin 2) =
      SSet.const (objectMark (pointingTarget τ) m q) := by
  subst hr
  let z₀ := (τ.app m).app (op ⦋0⦌) q
  refine ((congrArg (· ≫ _) (SSet.const_comp q _)).trans (SSet.const_comp _ _)).trans
    (congrArg SSet.const ?_)
  refine Eq.trans ((congrArg _ (NatTrans.comp_app_apply _ _ _ _)).trans
    ((levelMap_ends (pointCell z₀)).2.trans (pointEnd_eq z₀).symm)) ?_
  refine Eq.symm ((map_app_map_app (A.obj m) (simplexIndexIso n ⦋0⦌).inv
    (simplexIndexIso n ⦋0⦌).hom (pointEnd z₀)).trans ?_)
  rw [Iso.hom_inv_id, op_id, (A.obj m).map_id]
  rfl

variable (hA : ∀ m, IsNUpleSegal (A.obj m))

/-- An end of a marked edge. -/
abbrev markedEdgeEnd
    (s : (markedSimplices (readingMarks (τ := τ) hA)).obj ((m, op ⦋1⦌), op ⦋1⦌)) (i : Fin 2) :
    (markedSimplices (readingMarks (τ := τ) hA)).obj ((m, op ⦋1⦌), op ⦋0⦌) :=
  (markedSimplices (readingMarks (τ := τ) hA)).map
    (Prod.mkHom (𝟙 (m, op ⦋1⦌)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) s

/-- The pointing at an end of a marked edge is the value of its marking there. -/
theorem arrow_pointing_markedEdgeEnd
    (z : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj ((m, op ⦋1⦌), op ⦋1⦌))
    (u : Marks _ (readingMarks (τ := τ) hA) ((m, op ⦋1⦌), op ⦋1⦌) z) (i : Fin 2) :
    HoPoint.arrow ((valueMarking (markedEdgeEnd hA ⟨z, u⟩ i).1 hA
        (markedEdgeEnd hA ⟨z, u⟩ i).2).pointing 0 1 (Fin.zero_le _)) =
      HoPoint.arrow (markPointing hA z u (SSet.stdSimplex.obj₀Equiv.symm i) 0 1
        (Fin.zero_le _)) :=
  (markArrow_eq_valueMarking hA (markedEdgeEnd hA ⟨z, u⟩ i) FFT.pointVertexZero 0 1 _).symm.trans
    (markArrow_intervalVertex hA z u i 0 1 (Fin.zero_le _))

/-- **Along a marked edge with constant new objects the pointing at the end is the pointing at the
start moved along the cell of the path.** -/
theorem pointing_eq_of_markedEdge
    (s : (markedSimplices (readingMarks (τ := τ) hA)).obj ((m, op ⦋1⦌), op ⦋1⦌))
    (q : Fin 2 → (Q.obj m) _⦋0⦌)
    (hq : ∀ v, rowCells (SSet.yonedaEquiv.symm s.1) ≫ repointedObjectMap v = SSet.const (q v))
    (R : (Δ[1] : SSet.{u}) ⟶ ((pinned ((A.obj m).cells 1)) _⦋1⦌) _⦋0⦌)
    (hι : R ≫ ((pinnedι ((A.obj m).cells 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      rowCells (SSet.yonedaEquiv.symm s.1) ≫
        ((repointedι A (pointingTarget τ)).app m).app (op (cellIndex n ⦋1⦌ ⦋0⦌)))
    (hmark : ∀ v, FFT.pathMarks R v = objectMark (pointingTarget τ) m (q v))
    (hpins : ∀ v, R ≫ pinsApp (op ⦋1⦌) (op ⦋0⦌) ≫
        (ihom Δ[1]).map (vertexPower.π (op ⦋1⦌) _ v) =
      rowCells (SSet.yonedaEquiv.symm s.1) ≫ repointedPinsMap v)
    {b X Y : MarkedBicat (cellsMarked hA m)} {p₀ : b ⟶ X} {p₁ : b ⟶ Y} {f₀ f₁ : X ⟶ Y}
    (hp₀ : p₀.edge = pointEdge ((τ.app m).app (op ⦋0⦌) (q 0)))
    (hp₁ : p₁.edge = pointEdge ((τ.app m).app (op ⦋0⦌) (q 1)))
    (φ : f₀ ⟶ f₁) (hφ : HoPoint.arrow φ = (pathArrow R).map (constMap _))
    (ψ₀ : p₁ ⟶ p₀ ≫ f₀) (ψ₁ : p₁ ⟶ p₀ ≫ f₁)
    (hψ₀ : HoPoint.arrow ψ₀ = HoPoint.arrow ((valueMarking (markedEdgeEnd hA s 0).1 hA
      (markedEdgeEnd hA s 0).2).pointing 0 1 (Fin.zero_le _)))
    (hψ₁ : HoPoint.arrow ψ₁ = HoPoint.arrow ((valueMarking (markedEdgeEnd hA s 1).1 hA
      (markedEdgeEnd hA s 1).2).pointing 0 1 (Fin.zero_le _))) :
    ψ₁ = ψ₀ ≫ Bicategory.whiskerLeft p₀ φ := by
  obtain ⟨z, u⟩ := s
  let b₁ : (Δ[1] : SSet.{u}) ⟶ (pointedRow τ).obj (m, op ⦋1⦌) :=
    SSet.yonedaEquiv.symm z ≫ (rowComparison τ).app (m, op ⦋1⦌)
  let F := readFamily b₁
  have hcell : R ≫ ((pinnedι ((A.obj m).cells 1)).app (op ⦋1⦌)).app (op ⦋0⦌) = readCell b₁ :=
    hι.trans (readCell_rowComparison (SSet.yonedaEquiv.symm z)).symm
  have hpoint : ∀ v, readPoint b₁ v = SSet.const (q v) := fun v =>
    (readPoint_rowComparison (SSet.yonedaEquiv.symm z) v).trans (hq v)
  have htarget : ∀ v, F.target v = SSet.const (FFT.pathMarks R v) := fun v =>
    (pointEdgeMap_comp_vertexMap_one _ (hpoint v)).trans (congrArg SSet.const (hmark v).symm)
  have hpath : ∀ v, R ≫ pinsApp (op ⦋1⦌) (op ⦋0⦌) ≫
      (ihom Δ[1]).map (vertexPower.π (op ⦋1⦌) _ v) = readPath b₁ v := fun v =>
    (hpins v).trans (readPath_rowComparison (SSet.yonedaEquiv.symm z) v).symm
  let h := FFT.isMarked_pinned_powerSpace (cellsRow hA m) (cellsColumn hA m) 1
  have hsimplex : (F.pointed h).simplex = FFT.pathPoint R := by
    refine Eq.trans ?_ (FFT.pathPoint_eq_pinnedPowerPoint R
      (fun v => by rw [hcell, hpath]; exact F.path_zero v)
      (fun v => by rw [hpath, ← htarget]; exact F.path_one v)).symm
    exact FFT.pinnedPowerPoint_congr (h₀ := F.path_zero) (h₁ := F.path_one) hcell.symm
      (funext htarget)
      (funext fun v => (hpath v).symm)
  have hP : (F.pointed h).point 0 =
      mapPoint (pinnedMap (FFT.powerConst Δ[1] ((A.obj m).cells 1))) p₀.edge :=
    (pointed_point_of_const hA b₁ 0 (hpoint 0)).trans (congrArg _ hp₀.symm)
  have hQ : (F.pointed h).point 1 =
      mapPoint (pinnedMap (FFT.powerConst Δ[1] ((A.obj m).cells 1))) p₁.edge :=
    (pointed_point_of_const hA b₁ 1 (hpoint 1)).trans (congrArg _ hp₁.symm)
  have a₀ := hψ₀.trans (arrow_pointing_markedEdgeEnd hA z u 0)
  have a₁ := hψ₁.trans (arrow_pointing_markedEdgeEnd hA z u 1)
  unfold markPointing at a₀ a₁
  change (FFT.FamilyObj.toChain.obj ((readingFamilies hA).obj
    ⟨((m, op ⦋1⦌), op ⦋1⦌), z⟩)).data.Marking at u
  dsimp only [markChain, readingFamilies, FFT.FamilyObj.toChain, FFT.FamilyObj.toChainObj,
    unop_op, SimplexCategory.len_mk] at u a₀ a₁
  have t := FFT.FamilyObj.eq_whiskerLeft_of_marking (hY := cellsRow hA m) (hc := cellsColumn hA m)
    (hr := FFT.isSegalSpace_powerSpace_row (cellsRow hA m) 1)
    (hr' := FFT.isSegalSpace_powerSpace_column (cellsRow hA m) (cellsColumn hA m) 1)
    (readFamily (elementMap (τ := τ) ⟨((m, op ⦋1⦌), op ⦋1⦌), z⟩)) u R hφ hP hQ
    hsimplex (ψ₀ := ψ₀) (ψ₁ := ψ₁)
  dsimp only [markChain, readingFamilies, FFT.FamilyObj.toChain, FFT.FamilyObj.toChainObj,
    unop_op, SimplexCategory.len_mk] at t
  exact t a₀ a₁

end BraidedDualizability.FramedPart

end

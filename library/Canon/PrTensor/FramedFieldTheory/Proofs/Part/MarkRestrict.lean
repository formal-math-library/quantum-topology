/-
The markings of the faces of restricted cells of a marked part.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkValue
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedFaces

/-!
# Markings of faces of restricted cells

The marking of a face of a restricted point of a marked part is the restriction of the marking of
the face of the point at the image vertex, so its pointings are pointings of the latter. The
pointed simplex of the marking of a face is a row of the pinned cell under the point, with the
pinned edges of its new objects.

## Main results

* `BraidedDualizability.FramedPart.cellMark_restrict`: the markings.
* `BraidedDualizability.FramedPart.markArrow_cellMark_map`: the pointings.
* `BraidedDualizability.FramedPart.valueSimplex_cellMark_simplex`, `valueSimplex_cellMark_point`,
  `exists_markedSimplex_face`: the pointed simplex.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FramedPart

/-- **The markings of the faces of a restricted point are restricted markings of faces.** -/
theorem cellMark_restrict {n : ℕ} {J : Type w} [Category.{v} J]
    {B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)} {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}}
    {p : M ⟶ rowObjects B} (hp : ∀ x, IsCovering (p.app x)) {j : J}
    {K K' : Fin (n + 2) → SimplexCategory} (z : (((markedPart B p).obj j).obj (op K)) _⦋0⦌)
    (f : K' ⟶ K)
    (hf : ∀ l : Fin n, zeroVertex (fun l : Fin n => K' l.succ.succ) l ≫ f l.succ.succ =
      zeroVertex (fun l : Fin n => K l.succ.succ) l)
    (v' : Fin ((K' 1).len + 1)) :
    cellMark hp ((((markedPart B p).obj j).map f.op).app (op ⦋0⦌) z) v' =
      (M.map (Prod.mkHom (𝟙 j) (f 0).op)).app (op ⦋0⦌)
        (cellMark hp z ((f 1).toOrderHom v')) := by
  have h := cellMark_map hp (𝟙 j) f v' hf z
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id] at h
  exact h

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} (hA : ∀ m, IsNUpleSegal (A.obj m))
  (hp : ∀ x, IsCovering ((markingsProj (readingMarks (τ := τ) hA)).app x)) {m : SegalGamma}
  {a b a' b' : ℕ}
  (w : (((markedPart (repointed A (pointingTarget τ))
    (markingsProj (readingMarks (τ := τ) hA))).obj m).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌)

omit hp w in
/-- The pointings of a restricted marked vertex are those of the vertex. -/
theorem markArrow_map_restrict {r r' : SimplexCategory} (θ : r' ⟶ r)
    (s : (markedSimplices (readingMarks (τ := τ) hA)).obj ((m, op r), op ⦋0⦌))
    (i j : Fin (r'.len + 1)) (hij : i ≤ j) :
    markArrow hA ((markedSimplices (readingMarks (τ := τ) hA)).map
        (Prod.mkHom (Prod.mkHom (𝟙 m) θ.op) (𝟙 _)) s) FFT.pointVertexZero i j hij =
      markArrow hA s FFT.pointVertexZero (θ.toOrderHom i) (θ.toOrderHom j)
        (θ.toOrderHom.monotone hij) := by
  obtain ⟨z, y⟩ := s
  refine (markArrow_map hA (x := ((m, op r), op ⦋0⦌)) (y := ((m, op r'), op ⦋0⦌))
    (Prod.mkHom (Prod.mkHom (𝟙 m) θ.op) (𝟙 _)) z y FFT.pointVertexZero i j hij).trans ?_
  have hid : cellsImage hA (𝟙 m) = FFT.markMapId (isMarked_pinned (cellsRows hA m)
      (cellsColumns hA m)) := by
    have e₀ : cellsMap 1 (A.map (𝟙 m)) = 𝟙 _ := (congrArg (cellsMap 1) (A.map_id m)).trans rfl
    refine FFT.FamilyObj.markMap_ext ?_ (funext fun x => ?_)
    · exact (congrArg pinnedMap e₀).trans (Bridge.pinnedMap_id _)
    · exact congrArg (fun t => mapPoint t x) e₀
  have hv : (SSet.stdSimplex.map (𝟙 (⦋0⦌ : SimplexCategory))).app (op ⦋0⦌) FFT.pointVertexZero =
      (FFT.pointVertexZero : (Δ[0] : SSet.{u}) _⦋0⦌) := by
    have := subsingleton_stdSimplex_zero.{u} (op ⦋0⦌)
    exact Subsingleton.elim _ _
  refine (FFT.arrow_mapPointing_of_eq_id hid _).trans ?_
  exact congrArg (fun t => HoPoint.arrow (markPointing hA (x := ((m, op r), op ⦋0⦌)) z y t
    (θ.toOrderHom i) (θ.toOrderHom j) (θ.toOrderHom.monotone hij))) hv

omit w in
/-- **The pointings of a face of a restricted point are those of the face of the point.** -/
theorem markArrow_cellMark_map {K K' : Fin (n + 2) → SimplexCategory}
    (w : (((markedPart (repointed A (pointingTarget τ))
      (markingsProj (readingMarks (τ := τ) hA))).obj m).obj (op K)) _⦋0⦌) (f : K' ⟶ K)
    (hf : ∀ l : Fin n, zeroVertex (fun l : Fin n => K' l.succ.succ) l ≫ f l.succ.succ =
      zeroVertex (fun l : Fin n => K l.succ.succ) l)
    (v' : Fin ((K' 1).len + 1)) (i j : Fin ((K' 0).len + 1)) (hij : i ≤ j) :
    markArrow (x := ((m, op (K' 0)), op ⦋0⦌)) hA
        (cellMark hp ((((markedPart (repointed A (pointingTarget τ))
          (markingsProj (readingMarks (τ := τ) hA))).obj m).map f.op).app (op ⦋0⦌) w) v')
        FFT.pointVertexZero i j hij =
      markArrow (x := ((m, op (K 0)), op ⦋0⦌)) hA (cellMark hp w ((f 1).toOrderHom v'))
        FFT.pointVertexZero ((f 0).toOrderHom i) ((f 0).toOrderHom j)
        ((f 0).toOrderHom.monotone hij) := by
  exact (congrArg (fun s => markArrow (x := ((m, op (K' 0)), op ⦋0⦌)) hA s FFT.pointVertexZero
    i j hij) (cellMark_restrict hp w f hf v')).trans (markArrow_map_restrict hA (r := K 0)
      (r' := K' 0) (f 0) (cellMark hp w ((f 1).toOrderHom v')) i j hij)

/-- **The simplex of the marking of a face is a row of the pinned cell under the point.** -/
theorem valueSimplex_cellMark_simplex (v : Fin (b + 1)) :
    (valueSimplex (cellMark (K := cellIndex n ⦋a⦌ ⦋b⦌) hp w v).1 hA).simplex =
      (((pinned ((A.obj m).cells 1)).obj (op ⦋a⦌)).map
          (SimplexCategory.const ⦋0⦌ ⦋b⦌ v).op).app (op ⦋0⦌)
        (repointedPin ((((markedPartι (repointed A (pointingTarget τ))
          (markingsProj (readingMarks (τ := τ) hA))).app m).app
            (op (cellIndex n ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) w)) := by
  refine (valueSimplex_simplex _ hA).trans
    ((congrArg repointedPin (rowCell_cellMark hp w v)).trans ?_)
  refine (repointedPin_restrictPoint _ _ _).trans ?_
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The points of the marking of a face are the pinned edges of the new objects. -/
theorem valueSimplex_cellMark_point (v : Fin (b + 1)) (i : Fin (a + 1)) :
    (valueSimplex (cellMark (K := cellIndex n ⦋a⦌ ⦋b⦌) hp w v).1 hA).point i =
      pointEdge ((τ.app m).app (op ⦋0⦌) (repointedObject
        ((((markedPartι (repointed A (pointingTarget τ))
          (markingsProj (readingMarks (τ := τ) hA))).app m).app
            (op (cellIndex n ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) w) i)) := by
  refine (valueSimplex_point _ hA i).trans (congrArg (fun q => pointEdge ((τ.app m).app _ q)) ?_)
  exact (congrArg (fun z => repointedObject z i) (rowCell_cellMark hp w v)).trans
    (repointedObject_restrictPoint _ _ _ i)

/-- **The marking of a face is a marked simplex over a row of the pinned cell under the point**,
with the pointings of the face. -/
theorem exists_markedSimplex_face (v : Fin (b + 1)) :
    ∃ (T : FFT.PointedSimplex (cellsMarked hA m) a) (y : T.chain.Marking),
      T.simplex = (((pinned ((A.obj m).cells 1)).obj (op ⦋a⦌)).map
          (SimplexCategory.const ⦋0⦌ ⦋b⦌ v).op).app (op ⦋0⦌)
        (repointedPin ((((markedPartι (repointed A (pointingTarget τ))
          (markingsProj (readingMarks (τ := τ) hA))).app m).app
            (op (cellIndex n ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) w)) ∧
      (∀ i, T.point i = pointEdge ((τ.app m).app (op ⦋0⦌) (repointedObject
        ((((markedPartι (repointed A (pointingTarget τ))
          (markingsProj (readingMarks (τ := τ) hA))).app m).app
            (op (cellIndex n ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) w) i))) ∧
      ∀ i j hij, HoPoint.arrow (y.pointing i j hij) =
        markArrow (x := ((m, op ⦋a⦌), op ⦋0⦌)) hA
          (cellMark (K := cellIndex n ⦋a⦌ ⦋b⦌) hp w v) FFT.pointVertexZero i j hij :=
  ⟨valueSimplex (cellMark (K := cellIndex n ⦋a⦌ ⦋b⦌) hp w v).1 hA,
    valueMarking (cellMark (K := cellIndex n ⦋a⦌ ⦋b⦌) hp w v).1 hA
      (cellMark (K := cellIndex n ⦋a⦌ ⦋b⦌) hp w v).2,
    valueSimplex_cellMark_simplex hA hp w v, valueSimplex_cellMark_point hA hp w v,
    fun i j hij => (markArrow_eq_valueMarking hA _ _ i j hij).symm⟩

end BraidedDualizability.FramedPart

end

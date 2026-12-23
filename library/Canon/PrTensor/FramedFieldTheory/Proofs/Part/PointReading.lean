/-
The morphisms of the rows of a change of objects read as morphisms of pointed objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ReadingRows

/-!
# The reading of the fixed rows

The homotopy category of the fixed row of a change of objects goes to the objects of the pinned
1-cells pointed from the image of the unit: the morphisms of a vertex are those of the marking of
its pointed simplex.

## Main definitions and results

* `BraidedDualizability.FFT.EdgeFunctor.postcomp`
* `BraidedDualizability.FramedPart.pointEdgeFunctor`, `valueArrowAt`, `arrow_pointEdgeFunctor`
* `BraidedDualizability.FramedPart.pointReading`
-/

universe u v w v'

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

namespace EdgeFunctor

variable {W : SimplicialObject SSet.{u}} {C : Type w} [Category.{v} C]

/-- An assignment on edges followed by a functor. -/
def postcomp {C' : Type w} [Category.{v} C'] (E : EdgeFunctor W C) (G : C ⥤ C') :
    EdgeFunctor W C' where
  obj x := G.obj (E.obj x)
  arrow z := G.mapArrow.obj (E.arrow z)
  left_arrow z := congrArg G.obj (E.left_arrow z)
  right_arrow z := congrArg G.obj (E.right_arrow z)
  arrow_σ x := (congrArg G.mapArrow.obj (E.arrow_σ x)).trans (congrArg Arrow.mk (G.map_id _))
  arrow_δ t := by
    obtain ⟨X, Y, Z, f, g, hf, hg, hfg⟩ := E.arrow_δ t
    exact ⟨_, _, _, G.map f, G.map g, congrArg G.mapArrow.obj hf, congrArg G.mapArrow.obj hg,
      (congrArg G.mapArrow.obj hfg).trans (congrArg Arrow.mk (G.map_comp f g))⟩

end EdgeFunctor

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {hY : ∀ a, IsSegalSpace (Y.obj a)}
  {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)} {e : levelPoint Y 0}

/-- The evaluation at the point keeps the base. -/
theorem evalMarkMap_obj_baseObj :
    (evalMarkMap hY hc pointVertexZero).obj (baseObj hY hc e 0) = ⟨e⟩ :=
  congrArg MarkedBicat.mk ((mapPoint_powerEval_familyPoint _).trans (SSet.yonedaEquiv_const _))

/-- The morphisms of the values of a marking. -/
theorem SimplexFamily.valueArrow_valueMarking {a : ℕ} (F : SimplexFamily Y e (Δ[0] : SSet.{u}) a)
    (y : (F.pointed (isMarked_pinned_powerSpace hY hc 0)).chain.Marking)
    (hb : (markMapId (isMarked_pinned hY hc)).obj (F.value hY hc).chain.base = ⟨e⟩)
    (hb' : (evalMarkMap hY hc pointVertexZero).obj
      (F.pointed (isMarked_pinned_powerSpace hY hc 0)).chain.base = ⟨e⟩)
    {i j : Fin (a + 1)} (hij : i ≤ j) :
    (F.valueMarking hY hc y).valueArrow (markMapId (isMarked_pinned hY hc)) hb hij =
      y.valueArrow (evalMarkMap hY hc pointVertexZero) hb' hij :=
  y.valueArrow_image _ hb' (evalMarkMap hY hc pointVertexZero) OrderHom.id
    (PointedSimplex.chain_image _ _ _) _ hb (FamilyObj.markMap_ext (Category.comp_id _) rfl) hij

/-- **The evaluated functor on edges at an edge.** -/
theorem MarkedFamilies.arrow_postcomp_eval {Z : SimplicialObject SSet.{u}}
    {M : MarkedFamilies hY hc e Z} (hM : M.IsConstant) (z : (Z _⦋1⦌) _⦋0⦌)
    (hb : (markMapId (isMarked_pinned hY hc)).obj ((M.family z).value hY hc).chain.base = ⟨e⟩) :
    ((edgeFunctor hM).postcomp (mapPointed (evalMarkMap hY hc pointVertexZero)
        evalMarkMap_obj_baseObj)).arrow (SSet.π₀.mk z) =
      ((M.family z).valueMarking hY hc (M.marking z)).valueArrow
        (markMapId (isMarked_pinned hY hc)) hb (Fin.zero_le (1 : Fin 2)) :=
  ((M.family z).valueArrow_valueMarking (M.marking z) hb evalMarkMap_obj_baseObj _).symm

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} (hA : ∀ m, IsNUpleSegal (A.obj m))
  (m : SegalGamma)

/-- The base of the pointed objects of the 1-cells. -/
abbrev cellsBase : MarkedBicat (cellsMarked hA m) :=
  ⟨baseVertex A e m⟩

/-- **The reading of the fixed row on edges.** -/
def pointEdgeFunctor :
    FFT.EdgeFunctor (fixedRow (τ := τ) hA m) (FFT.PointedObj (cellsBase (e := e) hA m)) :=
  (fixedEdgeFunctor hA m).postcomp
    (FFT.mapPointed (FFT.evalMarkMap (cellsRow hA m) (cellsColumn hA m) FFT.pointVertexZero)
      FFT.evalMarkMap_obj_baseObj)

variable {hA m} in
/-- The morphism of pointed objects between two vertices of a marked vertex. -/
def valueArrowAt {a : ℕ}
    (x : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj ((m, op ⦋a⦌), op ⦋0⦌))
    (y : (readingMarks hA).obj (vertexElement x)) {i j : Fin (a + 1)} (hij : i ≤ j) :
    Arrow (FFT.PointedObj (cellsBase (e := e) hA m)) :=
  (valueMarking x hA y).valueArrow (FFT.markMapId (h := cellsMarked hA m))
    (congrArg MarkedBicat.mk (valueSimplex_base x hA)) hij

/-- The value of an edge of the fixed row is that of its pointed simplex and marking. -/
theorem arrow_pointEdgeFunctor (w : ((fixedRow (τ := τ) hA m) _⦋1⦌) _⦋0⦌) :
    (pointEdgeFunctor hA m).arrow (SSet.π₀.mk w) =
      valueArrowAt (((fixedι (rowLabels hA m)).app _).app _ w).1
        (((fixedι (rowLabels hA m)).app _).app _ w).2 (Fin.zero_le (1 : Fin 2)) :=
  FFT.MarkedFamilies.arrow_postcomp_eval (isConstant_fixedFamilies hA m) w
    (congrArg MarkedBicat.mk
      (valueSimplex_base (((fixedι (rowLabels hA m)).app _).app _ w).1 hA))

variable [SSet.KanComplex (Q.obj m)]

include hA in
/-- The fixed row is a Segal space. -/
theorem isSegalSpace_fixedRow (hR : IsSegalSpace (readingRow (τ := τ) hA m)) :
    IsSegalSpace (fixedRow (τ := τ) hA m) :=
  have := fibration_rowLabels (τ := τ) hA m
  isSegalSpace_fixedRows _ hR

/-- **The reading of the fixed row.** -/
def pointReading (hR : IsSegalSpace (readingRow (τ := τ) hA m)) :
    HoPoint (isSegalSpace_fixedRow hA m hR) ⥤ FFT.PointedObj (cellsBase (e := e) hA m) :=
  (pointEdgeFunctor hA m).functor _

end BraidedDualizability.FramedPart

end

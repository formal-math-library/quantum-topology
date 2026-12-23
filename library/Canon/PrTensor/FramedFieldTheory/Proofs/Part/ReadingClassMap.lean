/-
The markings at vertices are natural.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ReadingClass

/-!
# Naturality of the markings at vertices

Along a map of Segal's category and a monotone map of indices the pointed simplex of a marked
vertex goes to the pointed simplex of its image, and its marking to the marking of the image.

## Main results

* `BraidedDualizability.FramedPart.valueSimplex_map`, `valueMarking_map`.
* `BraidedDualizability.FramedPart.arrow_pointing_valueMarking_map`: the pointings.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

/-- An image of an image of a pointed simplex is the image under the composites. -/
theorem PointedSimplex.image_image {W W' W'' : SimplicialObject (SimplicialObject SSet.{u})}
    {S S' S'' : Type u} {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}
    {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h' : IsMarked σ'} {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''}
    {h'' : IsMarked σ''} {n n' n'' : ℕ} (P : PointedSimplex h n) (F : MarkMap h h')
    (G : MarkMap h' h'') (θ : Fin (n' + 1) →o Fin (n + 1)) (θ' : Fin (n'' + 1) →o Fin (n' + 1)) :
    (P.image F θ).image G θ' = P.image (markMapComp F G) (θ.comp θ') := by
  refine pointedSimplex_ext ?_ rfl fun _ => rfl
  refine (congrArg (levelMap _) (levelMap_mapPoint G.space _ _).symm).trans ?_
  exact IsPinned.levelMap_levelMap rfl _

/-- Pointings of a marking transported along an equality of chains have equal arrows. -/
theorem PointedChain.arrow_pointing_transportMarking
    {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {n : ℕ} {C C' : ChainData h n} (e : C = C')
    (y : C.Marking) (i j : Fin (n + 1)) (hij : i ≤ j) :
    HoPoint.arrow ((PointedChain.transportMarking e y).pointing i j hij) =
      HoPoint.arrow (y.pointing i j hij) := by
  subst e
  rfl

/-- Pointings of a transported image of a marking are images of its pointings. -/
theorem PointedChain.arrow_pointing_of_eq_transportMarking_image
    {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S S' : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
    {h' : IsMarked σ'} {n n' : ℕ} {C : ChainData h n} {C' : ChainData h' n'} {M : C'.Marking}
    {F : MarkMap h h'} {θ : Fin (n' + 1) →o Fin (n + 1)} {e : C.image F θ = C'} {y : C.Marking}
    (hM : M = PointedChain.transportMarking e (y.image F θ)) (i j : Fin (n' + 1)) (hij : i ≤ j) :
    HoPoint.arrow (M.pointing i j hij) =
      HoPoint.arrow (mapPointing F (y.pointing (θ i) (θ j) (θ.monotone hij))) :=
  hM ▸ PointedChain.arrow_pointing_transportMarking e _ i j hij

namespace SimplexFamily

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}
  (hY : ∀ a, IsSegalSpace (Y.obj a))
  (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) (hY' : ∀ a, IsSegalSpace (Y'.obj a))
  (hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b)) {e : levelPoint Y 0}
  {e' : levelPoint Y' 0} {a a' : ℕ} {F : SimplexFamily Y e (Δ[0] : SSet.{u}) a}
  {F' : SimplexFamily Y' e' (Δ[0] : SSet.{u}) a'} {φ : Y ⟶ Y'}
  {κ : (Δ[0] : SSet.{u}) ⟶ Δ[0]} {θ : ⦋a'⦌ ⟶ ⦋a⦌}

/-- Evaluating after a map of powers over the point is mapping after evaluating. -/
theorem markMapComp_spaceMap_eval (φ : Y ⟶ Y') (κ : (Δ[0] : SSet.{u}) ⟶ Δ[0]) :
    markMapComp (pinnedMarkMap (spaceMap φ κ) (isSegalSpace_powerSpace_row hY 0)
        (isSegalSpace_powerSpace_column hY hc 0) (isSegalSpace_powerSpace_row hY' 0)
        (isSegalSpace_powerSpace_column hY' hc' 0)) (evalMarkMap hY' hc' pointVertexZero) =
      markMapComp (evalMarkMap hY hc pointVertexZero) (pinnedMarkMap φ hY hc hY' hc') := by
  have e : spaceMap φ κ ≫ powerEval Y' pointVertexZero = powerEval Y pointVertexZero ≫ φ := by
    rw [spaceMap_comp_powerEval]
    congr 2
    have := FramedPart.subsingleton_stdSimplex_zero.{u} (op ⦋0⦌)
    exact Subsingleton.elim _ _
  refine FamilyObj.markMap_ext ?_ (funext fun x => ?_)
  · exact (Bridge.pinnedMap_comp _ _).trans
      ((congrArg pinnedMap e).trans (Bridge.pinnedMap_comp _ _).symm)
  · exact congrArg (fun t => mapPoint t x) e

/-- The values of an image are the image of the values. -/
theorem value_image (H : IsImage F F' φ κ θ) :
    (F.value hY hc).image (pinnedMarkMap φ hY hc hY' hc') θ.toOrderHom = F'.value hY' hc' := by
  refine (PointedSimplex.image_image _ _ _ _ _).trans ?_
  rw [← markMapComp_spaceMap_eval hY hc hY' hc' φ κ]
  exact (PointedSimplex.image_image (F.pointed (isMarked_pinned_powerSpace hY hc 0)) _ _
    θ.toOrderHom OrderHom.id).symm.trans
    (congrArg (fun P : PointedSimplex (isMarked_pinned_powerSpace hY' hc' 0) a' =>
      P.image (evalMarkMap hY' hc' pointVertexZero) OrderHom.id) (pointed_image H))

/-- The marking of the values of an image is the image of the marking of the values. -/
theorem valueMarking_image (H : IsImage F F' φ κ θ)
    (y : (F.pointed (isMarked_pinned_powerSpace hY hc 0)).chain.Marking) :
    F'.valueMarking hY' hc' (PointedChain.transportMarking
        ((PointedSimplex.chain_image _ _ _).trans (congrArg PointedSimplex.chain (pointed_image H)))
        (y.image (pinnedMarkMap (spaceMap φ κ) (isSegalSpace_powerSpace_row hY 0)
          (isSegalSpace_powerSpace_column hY hc 0) (isSegalSpace_powerSpace_row hY' 0)
          (isSegalSpace_powerSpace_column hY' hc' 0)) θ.toOrderHom)) =
      PointedChain.transportMarking
        ((PointedSimplex.chain_image _ _ _).trans
          (congrArg PointedSimplex.chain (value_image hY hc hY' hc' H)))
        ((F.valueMarking hY hc y).image (pinnedMarkMap φ hY hc hY' hc') θ.toOrderHom) := by
  refine eq_of_heq (((PointedChain.heq_image_image y _ _).symm.trans ?_).trans
    (PointedChain.heq_image_image y _ _))
  rw [markMapComp_spaceMap_eval hY hc hY' hc' φ κ]
  rfl

/-- The pointings of the marking of the values of an image are the images of the pointings. -/
theorem arrow_pointing_valueMarking_image (H : IsImage F F' φ κ θ)
    (y : (F.pointed (isMarked_pinned_powerSpace hY hc 0)).chain.Marking) (i j : Fin (a' + 1))
    (hij : i ≤ j) :
    HoPoint.arrow ((F'.valueMarking hY' hc' (PointedChain.transportMarking
        ((PointedSimplex.chain_image _ _ _).trans (congrArg PointedSimplex.chain (pointed_image H)))
        (y.image (pinnedMarkMap (spaceMap φ κ) (isSegalSpace_powerSpace_row hY 0)
          (isSegalSpace_powerSpace_column hY hc 0) (isSegalSpace_powerSpace_row hY' 0)
          (isSegalSpace_powerSpace_column hY' hc' 0)) θ.toOrderHom))).pointing i j hij) =
      HoPoint.arrow (mapPointing (pinnedMarkMap φ hY hc hY' hc')
        ((F.valueMarking hY hc y).pointing (θ.toOrderHom i) (θ.toOrderHom j)
          (θ.toOrderHom.monotone hij))) := by
  exact PointedChain.arrow_pointing_of_eq_transportMarking_image
    (valueMarking_image hY hc hY' hc' H y) i j hij

end SimplexFamily

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {m m' : SegalGamma} {a a' : ℕ}
  {x : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj ((m, op ⦋a⦌), op ⦋0⦌)}
  {x' : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj ((m', op ⦋a'⦌), op ⦋0⦌)}
  (f : m ⟶ m') (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
  (hx : (simplices (rowObjects (repointed A (pointingTarget τ)))).map
    (Prod.mkHom (Prod.mkHom f θ.op) (𝟙 _)) x = x')
  (hA : ∀ m, IsNUpleSegal (A.obj m))

/-- The map of the elements of two vertices. -/
abbrev vertexElementMap : vertexElement x ⟶ vertexElement x' :=
  CategoryOfElements.homMk (vertexElement x) (vertexElement x')
    (Prod.mkHom (Prod.mkHom f θ.op) (𝟙 _)) hx

/-- The map of marked 1-cells along a map of Segal's category. -/
abbrev cellsMarkMap : MarkMap (cellsMarked hA m) (cellsMarked hA m') :=
  pinnedMarkMap (cellsMap 1 (A.map f)) (cellsRow hA m) (cellsColumn hA m) (cellsRow hA m')
    (cellsColumn hA m')

include hx in
/-- The pointed simplex of the image of a vertex is the image of its pointed simplex. -/
theorem valueSimplex_map :
    (valueSimplex x hA).image (cellsMarkMap f hA) θ.toOrderHom = valueSimplex x' hA :=
  FFT.SimplexFamily.value_image _ _ _ _
    ((readingFamilies hA).map (vertexElementMap f θ hx)).isImage

/-- **The marking of the image of a marked vertex is the image of the marking.** -/
theorem valueMarking_map (y : (readingMarks hA).obj (vertexElement x)) :
    valueMarking x' hA ((readingMarks hA).map (vertexElementMap f θ hx) y) =
      FFT.PointedChain.transportMarking
        ((FFT.PointedSimplex.chain_image _ _ _).trans
          (congrArg FFT.PointedSimplex.chain (valueSimplex_map f θ hx hA)))
        ((valueMarking x hA y).image (cellsMarkMap f hA) θ.toOrderHom) :=
  FFT.SimplexFamily.valueMarking_image _ _ _ _
    ((readingFamilies hA).map (vertexElementMap f θ hx)).isImage y

/-- The pointings of the image of a marked vertex are the images of its pointings. -/
theorem arrow_pointing_valueMarking_map (y : (readingMarks hA).obj (vertexElement x))
    (i j : Fin (a' + 1)) (hij : i ≤ j) :
    HoPoint.arrow ((valueMarking x' hA ((readingMarks hA).map (vertexElementMap f θ hx) y)).pointing
        i j hij) =
      HoPoint.arrow (FFT.mapPointing (cellsMarkMap f hA)
        ((valueMarking x hA y).pointing (θ.toOrderHom i) (θ.toOrderHom j)
          (θ.toOrderHom.monotone hij))) :=
  FFT.SimplexFamily.arrow_pointing_valueMarking_image _ _ _ _
    ((readingFamilies hA).map (vertexElementMap f θ hx)).isImage y i j hij

end BraidedDualizability.FramedPart

end

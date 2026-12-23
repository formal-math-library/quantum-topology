/-
2-morphisms of homotopy bicategories of 3-fold spaces whose cells have adjointable lifts.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointPairs
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.Levels
import Canon.Lemmas.HigherCat.ArrowVertex
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.CellImages
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.EdgeClass
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.TopLifts

/-!
# Cells whose lifts have adjoints

In the homotopy bicategory of a complete 3-fold Segal space a 2-morphism has an underlying cell.
Its lift to a space of arrows has adjoints or not, whatever isomorphisms the 2-morphism is
composed with. For the 2-morphism of an arrow between arrows this says that the arrow has
adjoints.

* `BraidedDualizability.FFT.HasAdjointCellLift`: the property.
* `BraidedDualizability.FFT.underlyingCell_conj`, `underlyingCell_map₂`: isomorphisms and maps.
* `BraidedDualizability.FFT.hasAdjointCellLift_markedHom_iff`: arrows between arrows.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras
open TensorCat.TCPresentation (homSpaceArrow)
open scoped Bicategory

namespace BraidedDualizability.FFT

open Reading FramedPart

section Underlying

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{v})}
  {hr : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  {a b : MarkedBicat (isMarked_pinned hr hc)} {F G F' G' : a ⟶ b}

/-- The underlying cell of the class of an arrow of edges is that of its image in the row. -/
theorem underlyingCell_eq_edgeClass (θ : F ⟶ G) :
    underlyingCell θ = (HoPoint.arrow
      ((HoPoint.map (hZ' := hr (op ⦋1⦌)) ((pinnedι Y).app (op ⦋1⦌))).map θ)).edgeClass := by
  refine (SSet.mapπ₀_comp_apply _ _ _).symm.trans (Eq.trans ?_ (SSet.mapπ₀_comp_apply _ _ _))
  exact congrArg (fun t => SSet.mapπ₀ t _) (hoPullback.map_fst _ _ _ _ _).symm

/-- The underlying cell of the image of an arrow is the image of the arrow. -/
theorem underlyingCell_mapπ₀ {Z : SimplicialObject SSet.{v}}
    (f : Z ⟶ (pinned Y).obj (op ⦋1⦌)) {p q : (Z _⦋0⦌) _⦋0⦌} (t : (mapSpace Z p q) _⦋0⦌) :
    underlyingCell (SSet.mapπ₀ (mapSpace.map f p q) (SSet.π₀.mk t)) =
      SSet.π₀.mk (((f.app (op ⦋1⦌) ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌))).app (op ⦋0⦌)
        ((hoPullback.fst _ _).app (op ⦋0⦌) t)) := by
  refine ((SSet.mapπ₀_comp_apply (mapSpace.map f p q ≫ hoPullback.fst _ _)
    (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)) (SSet.π₀.mk t)).trans
      (congrArg _ (SSet.mapπ₀_comp_apply _ _ _))).symm.trans ?_
  refine (SSet.mapπ₀_mk _ t).trans (congrArg SSet.π₀.mk ?_)
  exact congrArg (fun s : mapSpace Z p q ⟶ (Y.obj (op ⦋1⦌)).obj (op ⦋1⦌) => s.app (op ⦋0⦌) t)
    ((congrArg (fun s => s ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌))
      (hoPullback.map_fst (f.app (op ⦋1⦌)) _ _ _ _)).trans (Category.assoc _ _ _))

/-- Composing with isomorphisms keeps the underlying cell when the row of cells is complete. -/
theorem underlyingCell_conj (h₁ : IsCompleteSegalSpace (Y.obj (op ⦋1⦌))) (i : F' ≅ F)
    (θ : F ⟶ G) (j : G ≅ G') : underlyingCell (i.hom ≫ θ ≫ j.hom) = underlyingCell θ := by
  rw [underlyingCell_eq_edgeClass (hr := hr) (hc := hc),
    underlyingCell_eq_edgeClass (hr := hr) (hc := hc)]
  let Φ := HoPoint.map (hZ := (isMarked_pinned hr hc).isPinned.segal 1) (hZ' := hr (op ⦋1⦌))
    ((pinnedι Y).app (op ⦋1⦌))
  have e : Φ.map (i.hom ≫ θ ≫ j.hom) = Φ.map i.hom ≫ Φ.map θ ≫ Φ.map j.hom := by
    exact (Φ.map_comp i.hom (θ ≫ j.hom)).trans (congrArg (_ ≫ ·) (Φ.map_comp θ j.hom))
  let pt : (a ⟶ b) → HoPoint ((isMarked_pinned hr hc).isPinned.segal 1) :=
    fun f => MarkedArr.point (h := isMarked_pinned hr hc) f
  let i' : pt F' ≅ pt F := ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩
  let j' : pt G ≅ pt G' := ⟨j.hom, j.inv, j.hom_inv_id, j.inv_hom_id⟩
  exact (congrArg (fun s => (HoPoint.arrow s).edgeClass) e).trans
    (@FFT.edgeClass_conj _ _ _ _ _ _ h₁ _ (Φ.mapIso i').isIso_hom (Φ.map θ) _
      (Φ.mapIso j').isIso_hom)

variable {hr' : ∀ a, IsSegalSpace (Y'.obj a)}
  {hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b)}

/-- The underlying cell of an image is the image of the underlying cell. -/
theorem underlyingCell_map₂ (φ : Y ⟶ Y') (θ : F ⟶ G) :
    underlyingCell ((pinnedMarkMap φ hr hc hr' hc').pseudofunctor.map₂ θ) =
      SSet.mapπ₀ ((φ.app (op ⦋1⦌)).app (op ⦋1⦌)) (underlyingCell θ) := by
  refine (SSet.mapπ₀_comp_apply _ _ _).symm.trans ?_
  refine (SSet.mapπ₀_comp_apply _ _ _).symm.trans (Eq.trans ?_
    ((SSet.mapπ₀_comp_apply _ _ _).trans (SSet.mapπ₀_comp_apply _ _ _)))
  refine congrArg (fun s => SSet.mapπ₀ s θ) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (hoPullback.map_fst _ _ _ _ _)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  exact congrArg (fun s => (s.app (op ⦋1⦌)).app (op ⦋1⦌)) (pinnedMap_comp_pinnedι φ)

end Underlying

/-- The underlying cell of the 2-morphism of an arrow between arrows is the point under it. -/
theorem underlyingCell_markedHom {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} {a b : (X.homSpace x y).Obj}
    (u : ((X.homSpace x y).homSpace a b).Obj) :
    underlyingCell ((markedHom hX x y).map (hoCat.homMk u)) =
      SSet.π₀.mk (((cellsLevel X (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
        (((homSpaceArrow X x y).app (placeIndex n (op ⦋1⦌))).app (op ⦋0⦌) (arrowVertex u))) := by
  have e : (markedHom hX x y).map (hoCat.homMk u) =
      SSet.mapπ₀ (mapSpace.map (pinHom X x y) _ _) (SSet.π₀.mk u) :=
    congrArg (SSet.mapπ₀ _) (toPoints_map_homMk (isCompleteNFoldSegal_homSpace hX x y) u)
  refine (congrArg underlyingCell e).trans ((underlyingCell_mapπ₀ _ _).trans
    (congrArg SSet.π₀.mk ?_))
  exact congrArg (fun s => s.app (op ⦋0⦌) (arrowVertex u))
    (hoPullback.map_fst ((cellsLevel X (op ⦋1⦌)).app (op ⦋1⦌)) _ _
      (congrArg (fun t => t.app (op ⦋1⦌)) (ends_comp_endsBack X))
      (congrArg (fun t => t.app (op ⦋1⦌)) (objPoints_comp_endsBack X x y)))

/-- The index of arrows between arrows as one of 1- and 2-cells. -/
def arrowShapeIso : arrowShape ≅ (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋1⦌) :=
  Pi.isoMk fun i => eqToIso (by fin_cases i <;> rfl)

/-- The cells of level `(1, 1)` as arrows between arrows. -/
abbrev arrowLevel (H : NUpleSimplicialSpace.{v} 3) :
    ((H.cells 1).obj (op ⦋1⦌)).obj (op ⦋1⦌) ⟶ H.obj (op arrowShape) :=
  H.map arrowShapeIso.hom.op

/-- A component of cells with a lift to a space of arrows that has adjoints. -/
def HasAdjointCellLift {H : NUpleSimplicialSpace.{v} 3}
    (c : SSet.π₀ (((H.cells 1).obj (op ⦋1⦌)).obj (op ⦋1⦌))) : Prop :=
  ∃ w, SSet.π₀.mk w = SSet.mapπ₀ (arrowLevel H) c ∧ HasAdjointArrowLift H w

variable {H H' : NUpleSimplicialSpace.{v} (1 + 2)}

/-- The cells of level `(1, 1)` of a complete space form a complete Segal space. -/
theorem isCompleteSegalSpace_oneCells_one (hH : IsCompleteNFoldSegal H) :
    IsCompleteSegalSpace ((H.cells 1).obj (op ⦋1⦌)) :=
  CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hH.2.2 _) _

/-- The projection of a space of arrows carries operators to operators. -/
theorem homSpaceArrow_app_map {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 1)} {x y : X.Obj}
    {K K' : Fin n → SimplexCategory} (f : K ⟶ K') (z : ((X.homSpace x y).obj (op K')) _⦋0⦌) :
    ((homSpaceArrow X x y).app (op K)).app (op ⦋0⦌)
        (((X.homSpace x y).map f.op).app (op ⦋0⦌) z) =
      (X.map ((consFunctor n).map ((𝟙 ⦋1⦌, f) :
          ((⦋1⦌, K) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, K'))).op).app
        (op ⦋0⦌) (((homSpaceArrow X x y).app (op K')).app (op ⦋0⦌) z) :=
  congrArg (fun s => s.app (op ⦋0⦌) z) ((homSpaceArrow X x y).naturality f.op)

/-- The 1-cell of an arrow of a 2-fold space is its vertex, relabelled. -/
theorem cellOfArrowTwo_eq_arrowVertex {G : NUpleSimplicialSpace.{v} 2} {a b : G.Obj}
    (u : (G.homSpace a b).Obj) :
    cellOfArrowTwo u = (G.map (simplexIndexIso 0 ⦋1⦌).hom.op).app (op ⦋0⦌) (arrowVertex u) :=
  rfl

/-- The 1-cell of an arrow between arrows, among the cells of the space. -/
theorem homSpaceArrow_cellOfArrow {H : NUpleSimplicialSpace.{v} (1 + 2)} {x y : H.Obj}
    {a b : (H.homSpace x y).Obj} (u : ((H.homSpace x y).homSpace a b).Obj) :
    ((homSpaceArrow H x y).app (op cellShape)).app (op ⦋0⦌) (cellOfArrowTwo u) =
      (H.map ((consFunctor 2).map ((𝟙 ⦋1⦌, (simplexIndexIso 0 ⦋1⦌).hom) :
          ((⦋1⦌, cellShape) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶
            (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).op).app
        (op ⦋0⦌) (((homSpaceArrow H x y).app
          (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) (arrowVertex u)) := by
  rw [cellOfArrowTwo_eq_arrowVertex]
  exact homSpaceArrow_app_map (n := 2) (X := H) (x := x) (y := y) (simplexIndexIso 0 ⦋1⦌).hom
    (arrowVertex u)

variable (hH : IsCompleteNFoldSegal H) {x y : H.Obj}

/-- The underlying cell of the 2-morphism of an arrow between arrows lifts to its 1-cell. -/
theorem mapπ₀_underlyingCell_markedHom {a b : (H.homSpace x y).Obj}
    (u : ((H.homSpace x y).homSpace a b).Obj) :
    SSet.mapπ₀ (arrowLevel H)
        (underlyingCell ((markedHom (n := 1) hH x y).map (hoCat.homMk u))) =
      SSet.π₀.mk (((homSpaceArrow H x y).app (op cellShape)).app (op ⦋0⦌)
        (cellOfArrowTwo u)) := by
  refine (congrArg (SSet.mapπ₀ (arrowLevel H))
    (underlyingCell_markedHom (n := 1) hH u)).trans ((SSet.mapπ₀_mk _ _).trans ?_)
  refine congrArg SSet.π₀.mk ?_
  refine Eq.trans ?_ (homSpaceArrow_cellOfArrow u).symm
  refine (map_map_point H _ _ _).trans ?_
  refine congrArg (fun t : arrowShape ⟶ (consFunctor 2).obj (⦋1⦌, (placeIndex 1 (op ⦋1⦌)).unop) =>
    (H.map (Quiver.Hom.op t)).app (op ⦋0⦌) (((homSpaceArrow H x y).app (placeIndex 1 (op ⦋1⦌))).app
      (op ⦋0⦌) (arrowVertex u))) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The 2-morphism of an arrow between arrows has an adjointable lift exactly when the arrow has
adjoints. -/
theorem hasAdjointCellLift_markedHom_iff {a b : (H.homSpace x y).Obj}
    (u : ((H.homSpace x y).homSpace a b).Obj) :
    HasAdjointCellLift (underlyingCell ((markedHom (n := 1) hH x y).map (hoCat.homMk u))) ↔
      HasAdjointCells ((H.homSpace x y).cells 1) (cellOfArrowTwo u) := by
  refine ⟨fun ⟨w, hw, ha⟩ => (hasAdjointArrowLift_iff hH _).1
    (ha.congr (hw.trans (mapπ₀_underlyingCell_markedHom hH u))), fun h => ⟨_,
      (mapπ₀_underlyingCell_markedHom hH u).symm, (hasAdjointArrowLift_iff hH _).2 h⟩⟩

end BraidedDualizability.FFT

end

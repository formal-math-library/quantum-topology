import Canon.TangleGeneral.Values.Proofs.Exchange.Rows.First
import Canon.TangleGeneral.Values.Proofs.Exchange.Rows.Second
import Canon.TangleGeneral.Values.Proofs.Exchange.SolidStep

/-!
# The values read by the exchange step in a solid

The exchange step reads four configurations of the members: the two rows before the handles with
the cuts of their ends in the bottom plane, the first handle with its triangle and the second
with its triangle in the edge plane.  Forgetting the paths, they are values of parts of sheets.

## Main results

* `TangleGeneral.Values.hasBottomCap_first`, `hasBottomCap_second`: **caps before the handles.**
* `TangleGeneral.Values.first_handle_reading`, `second_handle_reading`: **the handles.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))} {A G E a : ℕ}
  (S : Sheet W A G E) {f : ⦋a⦌ ⟶ ⦋A⦌} {mk : Fin (a + 1) → Objects W}

/-- The square of a part without the paths is its value. -/
theorem Sheet.imageAt_chainForget_point {b e : ℕ} {g : ⦋b⦌ ⟶ ⦋G⦌} {k : ⦋e⦌ ⟶ ⦋E⦌}
    (h : S.IsPiece f g k) (hmk : ∀ i, S.mark (f.toOrderHom i) = mk i) :
    imageAt (chainForget (⟨a, mk⟩ : ChainShape (Objects W))) (S.point h hmk) =
      SSet.yonedaEquiv (S.value h) :=
  S.chainForget_point h hmk

variable {Z : Local.Diagram 3} (hZ : IsSolid Z) {o : Bool → Objects (tripleCells Z)}
  {S S' C C' : Sheet (tripleCells Z) 3 3 1} (hS : IsFirstMember o S)
  (D : WordPoints (tripleCells Z) o) (hD : HasLetters hZ.isTripleSegal hS D)
  (hw : ∀ (c : ChainShape (Objects (tripleCells Z))) {q q' : SimplexCategoryᵒᵖ} (ψ : q ⟶ q'),
    IsWeakEquivalence ((((chainFibre (tripleCells Z)).obj c) _⦋0⦌).map ψ))
  (hf : IsAlternating false true 1) (hh : IsAlternating true false 1)

/-- **The cap before the first handle**: a universal cap of the bottom plane with box the value of
the row right of the first cut and top that of the column over the last three vertices. -/
theorem hasBottomCap_first
    (h : S.IsPiece (between (m := 3) 1 3) (between (m := 3) 0 1)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    (h' : S.IsPiece (SimplexCategory.δ (0 : Fin 4)) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    {q : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram (bottomPlane Z)) _⦋0⦌}
    (hq : SSet.π₀.mk q ∈ capClasses hZ.isPlane_bottomPlane)
    (hbox : imageAt (bottomCells Z).inv (SSet.yonedaEquiv (S.value h)) = capBox q)
    (htop : mapPoint (bottomCells Z).inv (SSet.yonedaEquiv (S.value h')) = capTop q) :
    HasBottomCap hZ
      (edgeSource _ (imageAt ((chainFibre (tripleCells Z)).map
        (markPair hZ.isTripleSegal o true false false).sndMap)
          (firstSplitBefore hS D hf hh hD hw).square))
      (mapPoint ((chainFibre (tripleCells Z)).map
          (markTriple hZ.isTripleSegal o true false true false).right)
        (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
          ((firstSplitAfter hS D hf hh hD hw).column 0))) := by
  have hm : ∀ i, S.mark ((between (m := 3) 1 3).toOrderHom i) = ![o false, o false] i :=
    fun i ↦ by rw [hS.mark_eq]; fin_cases i <;> rfl
  have hm' : ∀ i, S.mark ((SimplexCategory.δ (0 : Fin 4)).toOrderHom i) =
      ![o false, o true, o false] i := fun i ↦ by rw [hS.mark_eq]; fin_cases i <;> rfl
  have hc : S.IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    S.isPiece_of_comp (hS.column 0) (𝟙 _) (𝟙 _) _ (Category.id_comp _) (by decide)
      (Category.comp_id _)
  have hb : S.IsPiece (between (m := 3) 1 3) (between (m := 3) 0 1) (𝟙 ⦋1⦌) :=
    S.isPiece_of_comp hS.before (between (m := 2) 1 2) (𝟙 _) (𝟙 _) (by decide)
      (Category.id_comp _) (Category.id_comp _)
  have eb : edgeSource _ (imageAt ((chainFibre (tripleCells Z)).map
      (markPair hZ.isTripleSegal o true false false).sndMap)
        (firstSplitBefore hS D hf hh hD hw).square) = S.point h hm :=
    (congrArg (rowAt _) (S.imageAt_point_eq hS.before _ _ (by ext i; fin_cases i <;> rfl) hb
      hm)).trans (S.rowAt_point_eq hb hm _ (Category.comp_id _) h)
  have et : mapPoint ((chainFibre (tripleCells Z)).map
      (markTriple hZ.isTripleSegal o true false true false).right)
        (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ((firstSplitAfter hS D hf hh hD hw).column 0)) =
      S.point h' hm' :=
    (congrArg (fun z ↦ mapPoint _ z) ((S.rowAt_point_eq (hS.column 0) _ _ (Category.comp_id _)
      (S.isPiece_of_comp hc (𝟙 _) (𝟙 _) (𝟙 _) (Category.id_comp _) (by decide)
        (Category.id_comp _))).trans
      (S.point_congr _ _ hc rfl (by decide) rfl fun i ↦ hS.mark_eq i))).trans
      (S.imageAt_point_eq hc _ _ (by ext i; fin_cases i <;> rfl) h' hm')
  refine ⟨q, hq, ?_, ?_⟩
  · rw [eb]
    exact (congrArg (imageAt (bottomCells Z).inv) (S.imageAt_chainForget_point h hm)).trans hbox
  · rw [et]
    exact (congrArg (mapPoint (bottomCells Z).inv) (S.imageAt_chainForget_point h' hm')).trans htop

variable (hS' : IsSecondMember o S S')

/-- **The cap before the second handle**: a universal cap of the bottom plane with box the value
of the row left of the second cut and top that of the column over the first three vertices. -/
theorem hasBottomCap_second
    (h : S'.IsPiece (between (m := 3) 0 2) (between (m := 3) 0 1)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    (h' : S'.IsPiece (SimplexCategory.δ (3 : Fin 4)) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    {q : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram (bottomPlane Z)) _⦋0⦌}
    (hq : SSet.π₀.mk q ∈ capClasses hZ.isPlane_bottomPlane)
    (hbox : imageAt (bottomCells Z).inv (SSet.yonedaEquiv (S'.value h)) = capBox q)
    (htop : mapPoint (bottomCells Z).inv (SSet.yonedaEquiv (S'.value h')) = capTop q) :
    HasBottomCap hZ
      (edgeSource _ (imageAt ((chainFibre (tripleCells Z)).map
        (markPair hZ.isTripleSegal o true true false).fstMap)
          (hS'.splitBefore hZ.isTripleSegal hw hS hD hf hh).square))
      (mapPoint ((chainFibre (tripleCells Z)).map
          (markTriple hZ.isTripleSegal o true false true false).left)
        (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
          ((hS'.splitAfter hZ.isTripleSegal hw hS hD hf hh).column 0))) := by
  have hm : ∀ i, S'.mark ((between (m := 3) 0 2).toOrderHom i) = ![o true, o true] i :=
    fun i ↦ by rw [hS'.mark_eq]; fin_cases i <;> rfl
  have hm' : ∀ i, S'.mark ((SimplexCategory.δ (3 : Fin 4)).toOrderHom i) =
      ![o true, o false, o true] i := fun i ↦ by rw [hS'.mark_eq]; fin_cases i <;> rfl
  have hc : S'.IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    S'.isPiece_of_comp (hS'.column 0) (𝟙 _) (𝟙 _) _ (Category.id_comp _) (by decide)
      (Category.comp_id _)
  have hb : S'.IsPiece (between (m := 3) 0 2) (between (m := 3) 0 1) (𝟙 ⦋1⦌) :=
    S'.isPiece_of_comp hS'.before (between (m := 2) 0 1) (𝟙 _) (𝟙 _) (by decide)
      (Category.id_comp _) (Category.id_comp _)
  have eb : edgeSource _ (imageAt ((chainFibre (tripleCells Z)).map
      (markPair hZ.isTripleSegal o true true false).fstMap)
        (hS'.splitBefore hZ.isTripleSegal hw hS hD hf hh).square) = S'.point h hm :=
    (congrArg (rowAt _) (S'.imageAt_point_eq hS'.before _ _ (by ext i; fin_cases i <;> rfl) hb
      hm)).trans (S'.rowAt_point_eq hb hm _ (Category.comp_id _) h)
  have et : mapPoint ((chainFibre (tripleCells Z)).map
      (markTriple hZ.isTripleSegal o true false true false).left)
        (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
          ((hS'.splitAfter hZ.isTripleSegal hw hS hD hf hh).column 0)) = S'.point h' hm' :=
    (congrArg (fun z ↦ mapPoint _ z) ((S'.rowAt_point_eq (hS'.column 0) _ _ (Category.comp_id _)
      (S'.isPiece_of_comp hc (𝟙 _) (𝟙 _) (𝟙 _) (Category.id_comp _) (by decide)
        (Category.id_comp _))).trans
      (S'.point_congr _ _ hc rfl (by decide) rfl hS'.mark_vertex))).trans
      (S'.imageAt_point_eq hc _ _ (by ext i; fin_cases i <;> rfl) h' hm')
  refine ⟨q, hq, ?_, ?_⟩
  · rw [eb]
    exact (congrArg (imageAt (bottomCells Z).inv) (S'.imageAt_chainForget_point h hm)).trans hbox
  · rw [et]
    exact (congrArg (mapPoint (bottomCells Z).inv) (S'.imageAt_chainForget_point h' hm')).trans htop

/-- **The first handle and its triangle**, read in the edge plane, are values of parts. -/
theorem first_handle_reading (hC : IsFirstCut S C)
    (h : S.IsPiece (between (m := 3) 0 2) (between (m := 3) 1 2) (𝟙 ⦋1⦌))
    (h' : C.IsPiece (between (m := 3) 0 2)
      (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) :
    imageAt (forgetPlane (o true) (o true)) (imageAt ((chainFibre (tripleCells Z)).map
        (markPair hZ.isTripleSegal o true true false).fstMap)
          (firstRows hZ.isTripleSegal hS D hf hh).handle) =
      imageAt (tripleSlice Z).hom (SSet.yonedaEquiv (S.value h)) ∧
    mapPoint (forgetPlane (o true) (o true)) (mapPoint ((chainFibre (tripleCells Z)).map
        (markPair hZ.isTripleSegal o true true false).fstMap)
          (firstTriangle hS D hf hh hD hC).triangle) =
      mapPoint (tripleSlice Z).hom (SSet.yonedaEquiv (C.value h')) := by
  have hm : ∀ i, S.mark ((between (m := 3) 0 2).toOrderHom i) = ![o true, o true] i :=
    fun i ↦ by rw [hS.mark_eq]; fin_cases i <;> rfl
  have hm' : ∀ i, C.mark ((between (m := 3) 0 2).toOrderHom i) = ![o true, o true] i :=
    fun i ↦ by rw [hC.mark_eq]; exact hm i
  exact ⟨congrArg (imageAt (tripleSlice Z).hom) ((congrArg (imageAt _) (S.imageAt_point_eq
      hS.handle _ _ (by ext i; fin_cases i <;> rfl) h hm)).trans
        (S.imageAt_chainForget_point h hm)),
    congrArg (mapPoint (tripleSlice Z).hom) ((congrArg (mapPoint _) (C.imageAt_point_eq
      hC.triangle _ _ (by ext i; fin_cases i <;> rfl) h' hm')).trans
        (C.imageAt_chainForget_point h' hm'))⟩

/-- **The second handle and its triangle**, read in the edge plane, are values of parts. -/
theorem second_handle_reading (hC' : IsSecondCut S S' C')
    (h : S'.IsPiece (between (m := 3) 1 3) (between (m := 3) 1 2) (𝟙 ⦋1⦌))
    (h' : C'.IsPiece (between (m := 3) 1 3)
      (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) :
    imageAt (forgetPlane (o false) (o false)) (imageAt ((chainFibre (tripleCells Z)).map
        (markPair hZ.isTripleSegal o true false false).sndMap)
          (hS'.wordRows hZ.isTripleSegal (D := D) hf hh).handle) =
      imageAt (tripleSlice Z).hom (SSet.yonedaEquiv (S'.value h)) ∧
    mapPoint (forgetPlane (o false) (o false)) (mapPoint ((chainFibre (tripleCells Z)).map
        (markPair hZ.isTripleSegal o true false false).sndMap)
          (hC'.handleTriangle hZ.isTripleSegal hS' hS hD hf hh).triangle) =
      mapPoint (tripleSlice Z).hom (SSet.yonedaEquiv (C'.value h')) := by
  have hm : ∀ i, S'.mark ((between (m := 3) 1 3).toOrderHom i) = ![o false, o false] i :=
    fun i ↦ by rw [hS'.mark_eq]; fin_cases i <;> rfl
  have hm' : ∀ i, C'.mark ((between (m := 3) 1 3).toOrderHom i) = ![o false, o false] i :=
    fun i ↦ by rw [hC'.mark_eq]; exact hm i
  exact ⟨congrArg (imageAt (tripleSlice Z).hom) ((congrArg (imageAt _) (S'.imageAt_point_eq
      hS'.handle _ _ (by ext i; fin_cases i <;> rfl) h hm)).trans
        (S'.imageAt_chainForget_point h hm)),
    congrArg (mapPoint (tripleSlice Z).hom) ((congrArg (mapPoint _) (C'.imageAt_point_eq
      hC'.triangle _ _ (by ext i; fin_cases i <;> rfl) h' hm')).trans
        (C'.imageAt_chainForget_point h' hm'))⟩

end TangleGeneral.Values

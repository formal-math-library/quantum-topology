/-
Valid pointings between labels lift to points over the pins.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.FibrePointings
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.LabelledLifts
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PinFibrePart
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.WitnessLifts

/-!
# Lifts of valid pointings

Over the labels of two points let a 1-morphism between their ends have a valid pointing. The
pinned 1-morphism with these labels is a pointed cell, and the pointing is that of a marked cell
lying exactly over it, which is then valid. So over a part of the marked space on the valid and
good cells each valid pointing is read from a point over the pins, and lifts to a 1-morphism.

## Main results

* `BraidedDualizability.RigidField.exists_pinFibre_valid`: the point over the pins.
* `BraidedDualizability.RigidField.exists_pinFibreOver_point`: the point over the part.
* `BraidedDualizability.RigidField.exists_alikePointings_pinFibreOver`: the lifts.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink CobordismProgram.Noncompact

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}
  {hA : IsSymmetricMonoidal A}

/-- A marked cell with the arrow of a valid pointing between its objects is valid. -/
theorem mem_validMarked_of_pointing
    (c : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)
    {qa qb : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌}
    (g : (⟨endMark P hP R qa⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨endMark P hP R qb⟩)
    (σ : markPoint qb ⟶ markPoint qa ≫ g) (hσ : IsValid P (markedComparison P.complete) R σ)
    (h₀ : repointedObject (underCell P hP R hA (K := arrShape) c) 0 = qa)
    (h₁ : repointedObject (underCell P hP R hA (K := arrShape) c) 1 = qb)
    (hg : g.edge = repointedPin (underCell P hP R hA (K := arrShape) c))
    (h : HoPoint.arrow σ =
      markClassAt P hP R hA (K := arrShape) c (0 : Fin 1) (0 : Fin 2) 1 (Fin.zero_le _)) :
    c ∈ validMarked P hP R hA := by
  subst h₀ h₁
  exact ⟨g, hg, σ, h, hσ⟩

/-- The marks of a pinned edge between the ends of two labels. -/
theorem marksOf_edge {qa qb : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌}
    (g : (⟨endMark P hP R qa⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨endMark P hP R qb⟩)
    (v : Fin 2) : marksOf g.edge v = endMark P hP R (![qa, qb] v) := by
  fin_cases v
  · exact (marksOf_levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) g.edge 0).symm.trans
      ((congrArg (markOf _) (levelMap_ends g.edge).1).trans g.start_eq)
  · exact (marksOf_levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) g.edge 0).symm.trans
      ((congrArg (markOf _) (levelMap_ends g.edge).2).trans g.end_eq)

/-- The points whose images along a map to the cells of a space lie in a class of 1-cells. -/
abbrev arrowsPreimage {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    {W : SimplicialObject (SimplicialObject SSet.{u + 1})} (s : W ⟶ (C.obj (1 : ℕ)).cells 1)
    (V : Set (((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)) : Set (levelPoint W 1) :=
  {w | ((s.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) w ∈ V}

/-- A 1-cell at the indices of the arrow is one of arrow shape. -/
abbrev arrShapeCell {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    (z : ((C.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌) :
    ((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌ := z

/-- Equal maps of equal spaces agree at 1-cells. -/
theorem app_arrShapeCell {X B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (2 + 2)}
    {Y C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (h : X = Y) (hB : B = C)
    {f : X ⟶ B} {f' : Y ⟶ C} (hf : HEq f f')
    {y : ((X.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌}
    {z : ((B.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌}
    (hy : ((f.app (1 : ℕ)).app (op (cellIndex 2 ⦋1⦌ ⦋0⦌))).app (op ⦋0⦌) y = z) :
    ((f'.app (1 : ℕ)).app (op arrShape)).app (op ⦋0⦌) (arrShapeCell (cellOfEq h y)) =
      arrShapeCell (cellOfEq hB z) := by
  subst h hB
  cases hf
  exact hy

/-- Cells of equal repointed spaces have the same pins and new objects. -/
theorem repointed_arrShapeCell {Q : SegalGamma ⥤ SSet.{u + 1}} {g g' : Q ⟶ A ⋙ objectSpace 3}
    (hg : g = g') (z : (((repointed A g).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌) :
    repointedPin (arrShapeCell (cellOfEq (congrArg (repointed A) hg) z)) = repointedPin z ∧
      repointedObject (arrShapeCell (cellOfEq (congrArg (repointed A) hg) z)) =
        repointedObject z := by
  subst hg
  exact ⟨rfl, rfl⟩

/-- A point with image in a class in an equal space is in its preimage. -/
theorem mem_arrowsPreimage_cellOfEq {X : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (2 + 2)}
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (h : X = Y)
    {W : SimplicialObject (SimplicialObject SSet.{u + 1})}
    {s' : W ⟶ (X.obj (1 : ℕ)).cells 1} {s : W ⟶ (Y.obj (1 : ℕ)).cells 1} (hs : HEq s s')
    {V : Set (((Y.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)} {w : levelPoint W 1}
    {c : ((X.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌}
    (hc : @Eq (((X.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌)
      (((s'.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) w) c)
    (hV : arrShapeCell (cellOfEq h c) ∈ V) : w ∈ arrowsPreimage s V := by
  subst h hc
  cases hs
  exact hV

section Generic

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {W : SimplicialObject (SimplicialObject SSet.{u + 1})} {s : W ⟶ (C.obj (1 : ℕ)).cells 1}
  {V : Set (((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)}
  {G : Set (((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌)}

/-- Over a part on classes, a point with second point in the class comes from the part. -/
theorem exists_fibreInclusion_eq {E Z : SimplicialObject (SimplicialObject SSet.{u + 1})}
    (θ : E ⟶ Z) (ψ : (C.obj (1 : ℕ)).cells 1 ⟶ Z)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {ι : D ⟶ C}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K))
    (hU : CellUnits C V G) (L : CellLaws C V G) (hC : IsSymmetricMonoidal C)
    (hr : ∀ m K z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
      z ∈ cellPart cellShapes (cellClasses C V G) m K)
    (e : W = hoPullbackRows θ ψ)
    {i : hoPullbackRows θ (Bridge.cellsMap 1 (ι.app (1 : ℕ)) ≫ ψ) ⟶ W}
    (hi : HEq i (fibreInclusion θ ψ (Bridge.cellsMap 1 (ι.app (1 : ℕ)))))
    (hs : HEq s (hoPullbackRows.snd θ ψ)) {w : levelPoint W 1} (hw : w ∈ arrowsPreimage s V) :
    ∃ w₀, mapPoint i w₀ = w := by
  subst e
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hs
  exact mem_range_fibreInclusion θ ψ _ (fun _ _ => hι _ _) w
    ((hr (1 : ℕ) (op arrShape) _).2 ((mem_cellPart_arrShape_iff_mem hU L hC).2 hw))

end Generic

variable (θ : labelledPins (endMark P hP R) ⟶
    ((repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))).obj (1 : ℕ)).cells 1)
  (hpin : ∀ (a : ℕ) (y : levelPoint (labelledPins (endMark P hP R)) a),
    repointedPin (mapPoint θ y) = mapPoint (labelsToMarks (endMark P hP R)) y)
  (hobj : ∀ (a : ℕ) (y : levelPoint (labelledPins (endMark P hP R)) a) (v : Fin (a + 1)),
    repointedObject (mapPoint θ y) v = labelsOf y v)

include hpin hobj

/-- A valid pointing is that of the marking of a point over the pins whose marked cell is valid. -/
theorem exists_pinFibre_valid {qa qb : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌}
    (g : (⟨endMark P hP R qa⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨endMark P hP R qb⟩)
    (σ : markPoint qb ⟶ markPoint qa ≫ g) (hσ : IsValid P (markedComparison P.complete) R σ) :
    ∃ w : levelPoint (pinFibre hA θ) 1,
      labelsOf (mapPoint (pinFibrePin hA θ) w) = ![qa, qb] ∧
      mapPoint (fibrePinned hA θ) w = g.edge ∧
      w ∈ arrowsPreimage (pinFibreSnd hA θ) (validMarked P hP R hA) ∧
      HoPoint.arrow σ = HoPoint.arrow
        ((witnessChainMarking (fibreRow hA θ) w).pointing 0 1 (Fin.zero_le _)) := by
  obtain ⟨y, hy, hl⟩ := exists_labelled (o := endMark P hP R) (a := op ⦋1⦌) (b := op ⦋0⦌)
    g.edge ![qa, qb] (marksOf_edge g)
  have hq : ∀ v : Fin 2, repointedObject (mapPoint θ y) v = ![qa, qb] v := fun v =>
    (hobj 1 y v).trans (congrFun hl v)
  have hz : g.edge = repointedPin (mapPoint θ y) := ((hpin 1 y).trans hy).symm
  obtain ⟨c, hc, harr⟩ := exists_cellMark_arrow_eq (fun m => (hA.1 m).1)
    (isCovering_pointedMarks P hP R hA) (p₀ := markPoint qa) (p₁ := markPoint qb) (f := g)
    (mapPoint θ y)
    (congrArg (fun q => pointEdge (((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) q)) (hq 0).symm)
    (congrArg (fun q => pointEdge (((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) q)) (hq 1).symm)
    hz σ
  obtain ⟨w, hw, hpart, hmark⟩ :=
    exists_fibreVertexMark_eq (isCovering_pointedMarks P hP R hA) y c hc
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · exact (congrArg labelsOf hw).trans hl
  · exact (congrArg (mapPoint _) hw).trans hy
  · let z : (((pointed P hP R).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌ :=
      arrShapeCell (cellOfEq (Y := pointed P hP R) rfl (mapPoint θ y))
    have hz' := repointed_arrShapeCell (g' := pointSpaceTarget P hP R) rfl (mapPoint θ y)
    have hv : ∀ c' : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌,
        underCell P hP R hA (K := arrShape) c' = z →
        HoPoint.arrow σ = markClassAt P hP R hA (K := arrShape) c' (0 : Fin 1) (0 : Fin 2) 1
          (Fin.zero_le _) → c' ∈ validMarked P hP R hA := fun c' e h =>
      mem_validMarked_of_pointing c' g σ hσ
        ((congrArg (fun t => repointedObject t 0) e).trans ((congrFun hz'.2 0).trans (hq 0)))
        ((congrArg (fun t => repointedObject t 1) e).trans ((congrFun hz'.2 1).trans (hq 1)))
        (hz.trans ((congrArg repointedPin e).trans hz'.1).symm) h
    refine mem_arrowsPreimage_cellOfEq (Y := markedSpace P hP R hA) rfl
      (s := pinFibreSnd hA θ) HEq.rfl hpart (hv _ ?_ ?_)
    · unfold underCell
      exact app_arrShapeCell (f' := markedSpaceι P hP R hA) rfl rfl HEq.rfl hc
    · unfold markClassAt
      exact harr
  · exact (hmark ▸ harr).trans (markArrow_eq_valueMarking _ _ _ _ _ _)

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {ι : D ⟶ markedSpace P hP R hA}
  (hM : IsSymmetricMonoidal (markedSpace P hP R hA))
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K))
  (hU : CellUnits (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA))
  (L : CellLaws (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA))
  (hr : ∀ m K z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
    z ∈ cellPart cellShapes
      (cellClasses (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA)) m K)

include hM hι hU L hr

/-- **Valid pointings lift to points over the part**, with given labels and pinned 1-morphism. -/
theorem exists_pinFibreOver_point {qa qb : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌}
    (g : (⟨endMark P hP R qa⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨endMark P hP R qb⟩)
    (σ : markPoint qb ⟶ markPoint qa ≫ g) (hσ : IsValid P (markedComparison P.complete) R σ) :
    ∃ w : levelPoint (pinFibreOver hA θ ι) 1,
      markAt (pinFibreOverMark hA θ ι) w 0 = qa ∧ markAt (pinFibreOverMark hA θ ι) w 1 = qb ∧
      mapPoint (pinFibreIncl hA θ ι ≫ fibrePinned hA θ) w = g.edge ∧
      HoPoint.arrow σ = HoPoint.arrow ((witnessChainMarking
        (fun a w => fibreRow hA θ a (mapPoint (pinFibreIncl hA θ ι) w)) w).pointing 0 1
          (Fin.zero_le _)) := by
  obtain ⟨w', hl, hg, hv, harr⟩ := exists_pinFibre_valid θ hpin hobj g σ hσ
  obtain ⟨w, rfl⟩ := exists_fibreInclusion_eq θ (spaceCellsMap P hP R hA) hι hU L hM hr
    (W := pinFibre hA θ) (s := pinFibreSnd hA θ) rfl (i := pinFibreIncl hA θ ι) HEq.rfl HEq.rfl hv
  have key : ∀ v : Fin 2, markAt (pinFibreOverMark hA θ ι) w v = ![qa, qb] v := fun v =>
    ((markOf_pinFibreIncl _).symm.trans
      (congrArg (markOf _) (levelMap_mapPoint (pinFibreIncl hA θ ι) _ w).symm)).trans
      ((markAt_pinFibre hA θ _ v).trans (congrFun hl v))
  exact ⟨w, key 0, key 1, hg, harr⟩

/-- **Lifts of valid pointings over the part.** -/
theorem exists_alikePointings_pinFibreOver {hW' : IsMarked (pinFibreOverMark hA θ ι)}
    {a b : MarkedBicat hW'}
    (g : (witnessMap hW' (pinFibreIncl hA θ ι ≫ fibrePinned hA θ)
        markOf_pinFibreIncl_fibrePinned).pseudofunctor.obj a ⟶
      (witnessMap hW' (pinFibreIncl hA θ ι ≫ fibrePinned hA θ)
        markOf_pinFibreIncl_fibrePinned).pseudofunctor.obj b)
    {τ : markPoint b.mark ⟶ markPoint a.mark ≫ g}
    (hτ : IsValid P (markedComparison P.complete) R τ) :
    ∃ (g' : a ⟶ b) (j : (witnessMap hW' (pinFibreIncl hA θ ι ≫ fibrePinned hA θ)
        markOf_pinFibreIncl_fibrePinned).pseudofunctor.map g' ≅ g),
      AlikePointings P (markedComparison P.complete) R
        (((isWitnessMarking_fibre hA θ hpin hobj).precomp _ markOf_pinFibreIncl).pointing
          (hΦ := markOf_pinFibreIncl_fibrePinned) g')
        (τ ≫ markPoint a.mark ◁ j.inv) :=
  ((isWitnessMarking_fibre hA θ hpin hobj).precomp _ markOf_pinFibreIncl).exists_alikePointings_lift
    (fun {_ _} g {τ} hτ => exists_pinFibreOver_point θ hpin hobj hM hι hU L hr g τ hτ) g hτ

end BraidedDualizability.RigidField

end

/-
Spaces of arrows mapped into changes of objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedAlong
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedArrows
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedEdges

/-!
# Spaces of arrows mapped into changes of objects

The arrows between the images of two new objects map to the first level of the change of
objects, naturally in the later directions. At one place this map is the labelled pinned edges of
the two new objects, sent to the cells of the change of objects.

## Main definitions and results

* `BraidedDualizability.FramedPart.repointedHom`: the map.
* `BraidedDualizability.FramedPart.labelledHom`: the labelled pinned edges of arrows.
* `BraidedDualizability.FramedPart.repointedHom_comp_cellsLevel`: the map at one place.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.Algebras BraidedDualizability.Reading CobordismProgram.Noncompact

noncomputable section

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} (g : Q ⟶ A ⋙ objectSpace (n + 1)) (j : J) (q : Fin 2 → (Q.obj j) _⦋0⦌)

/-- **The arrows between the images of two new objects, in the change of objects.** -/
def repointedHom : (A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1)) ⟶
    ((repointed A g).obj j).curry.obj (op ⦋1⦌) where
  app k := repointedArrow g j q k
  naturality k k' φ := by
    let L := (repointedLevels A g).obj j
    refine (repointedArrow_naturality g j q k φ).symm.trans
        (congrArg (repointedArrow g j q k ≫ ·) ?_)
    show (L.obj (op ⦋1⦌)).map φ = ((joinFirst (n + 1)).obj L).map
      ((consFunctor (n + 1)).map (Prod.mkHom (𝟙 ⦋1⦌) φ.unop)).op
    refine Eq.trans ?_ (joinFirst_map_cons L (𝟙 ⦋1⦌) φ.unop).symm
    exact ((congrArg (· ≫ _) (congrArg (fun t => t.app (op k.unop)) (L.map_id (op ⦋1⦌)))).trans
      (Category.id_comp _)).symm

/-- Two new objects, as labels of the vertices of an edge. -/
def labelsPoint : (onePlace n).op ⋙
      (Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}) ⟶
    (vertexRows (discreteSpace ((Q.obj j) _⦋0⦌))).obj (op ⦋1⦌) where
  app _ := SSet.const q
  naturality _ _ _ := by
    refine vertexPower.hom_ext fun v => ?_
    rfl

/-- Two degenerate images of new objects are the pair of their labels. -/
theorem objPoints_comp_endsBack_labels :
    Functor.whiskerLeft (onePlace n).op (lift ((A.obj j).objPoint (markedEnd g j (q 0)))
        ((A.obj j).objPoint (markedEnd g j (q 1)))) ≫ endsBack (A.obj j) =
      labelsPoint j q ≫ (labelLeg (objectMark g j)).app (op ⦋1⦌) := by
  refine (objPoints_comp_endsBack _ _ _).trans ?_
  refine (congrArg (marksPoint (A.obj j) (a := 1) · ≫ (markLeg ((A.obj j).cells 1)).app (op ⦋1⦌))
    (funext fun v : Fin 2 => ?_ : _ = objectMark g j ∘ q)).trans ?_
  · fin_cases v
    · exact levelObject_markedEnd g j (q 0)
    · exact levelObject_markedEnd g j (q 1)
  · refine NatTrans.ext (funext fun b => ?_)
    exact (congrArg (· ≫ ((markLeg ((A.obj j).cells 1)).app (op ⦋1⦌)).app b)
      (SSet.const_comp
        (q : (((vertexRows (discreteSpace ((Q.obj j) _⦋0⦌))).obj (op ⦋1⦌)).obj b) _⦋0⦌)
        (((labelRows (objectMark g j)).app (op ⦋1⦌)).app b)).symm).trans (Category.assoc _ _ _)

/-- **The arrows between the images of two new objects, as labelled pinned edges.** -/
def labelledHom : ((A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))).zeroSlice ⟶
    (labelledPins (objectMark g j)).obj (op ⦋1⦌) :=
  hoPullbackFunctor.map
    (f := Functor.whiskerLeft (onePlace n).op
      (lift ((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)))
    (g := Functor.whiskerLeft (onePlace n).op (lift ((A.obj j).objPoint (markedEnd g j (q 0)))
      ((A.obj j).objPoint (markedEnd g j (q 1)))))
    (f' := (vertexLeg ((A.obj j).cells 1)).app (op ⦋1⦌))
    (g' := (labelLeg (objectMark g j)).app (op ⦋1⦌))
    (cellsLevel (A.obj j) (op ⦋1⦌)) (labelsPoint j q) (endsBack (A.obj j))
    (ends_comp_endsBack _) (objPoints_comp_endsBack_labels g j q)

/-- Forgetting the labels gives the pinned edges of the arrows. -/
theorem labelledHom_comp_labelsToMarks :
    labelledHom g j q ≫ (labelsToMarks (objectMark g j)).app (op ⦋1⦌) =
      pinHom (A.obj j) (markedEnd g j (q 0)) (markedEnd g j (q 1)) := by
  refine NatTrans.ext (funext fun b => ?_)
  change (labelledHom g j q).app b ≫ ((labelsToMarks (objectMark g j)).app (op ⦋1⦌)).app b =
    (pinHom (A.obj j) _ _).app b
  dsimp only [labelledHom, pinHom, hoPullbackFunctor.map, labelsToMarks, hoPullbackRows.map]
  erw [hoPullback.map_comp]
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact Category.comp_id _
  · refine (SSet.const_comp _ _).trans (congrArg SSet.const (funext fun v : Fin 2 => ?_))
    fin_cases v
    · exact (levelObject_markedEnd g j (q 0)).symm
    · exact (levelObject_markedEnd g j (q 1)).symm
  · exact Category.comp_id _

/-- The tail of the identification of the two descriptions of the index of cells. -/
abbrev placeTailHom (b : SimplexCategoryᵒᵖ) : placeIndex n b ⟶ alongTail n (op ⦋1⦌) b :=
  Quiver.Hom.op (X := fun i : Fin (n + 1) => cellIndex n ⦋1⦌ b.unop i.succ)
    fun i => (cellPlaceInv (n := n) ⦋1⦌ b.unop) i.succ

/-- The levels of the cells of a joined space. -/
theorem cellsLevel_joinFirst (L : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1)))
    (b : SimplexCategoryᵒᵖ) :
    (cellsLevel ((joinFirst (n + 1)).obj L) (op ⦋1⦌)).app b =
      (L.obj (op ⦋1⦌)).map (placeTailHom b) :=
  (congrArg (· ≫ (L.obj (op ⦋1⦌)).map (placeTailHom b))
    (congrArg (fun t => t.app (placeIndex n b)) (L.map_id (op ⦋1⦌)))).trans (Category.id_comp _)

/-- Two composites of maps of homotopy fibre products agree when their components do. -/
theorem map_comp_map_eq {X Y Z X' Y' Z' X₂ Y₂ Z₂ X₃ Y₃ Z₃ : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂} {f₃ : X₃ ⟶ Z₃} {g₃ : Y₃ ⟶ Z₃}
    {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'} (h₁ : f ≫ γ = α ≫ f') (h₂ : g ≫ γ = β ≫ g')
    {α' : X' ⟶ X₃} {β' : Y' ⟶ Y₃} {γ' : Z' ⟶ Z₃} (h₁' : f' ≫ γ' = α' ≫ f₃)
    (h₂' : g' ≫ γ' = β' ≫ g₃) {a : X ⟶ X₂} {b : Y ⟶ Y₂} {c : Z ⟶ Z₂} (k₁ : f ≫ c = a ≫ f₂)
    (k₂ : g ≫ c = b ≫ g₂) {a' : X₂ ⟶ X₃} {b' : Y₂ ⟶ Y₃} {c' : Z₂ ⟶ Z₃}
    (k₁' : f₂ ≫ c' = a' ≫ f₃) (k₂' : g₂ ≫ c' = b' ≫ g₃) (ea : α ≫ α' = a ≫ a')
    (eb : β ≫ β' = b ≫ b') (ec : γ ≫ γ' = c ≫ c') :
    hoPullback.map α β γ h₁ h₂ ≫ hoPullback.map α' β' γ' h₁' h₂' =
      hoPullback.map a b c k₁ k₂ ≫ hoPullback.map a' b' c' k₁' k₂' := by
  rw [hoPullback.map_comp, hoPullback.map_comp]
  exact hoPullback.map_congr _ _ ea eb ec

/-- The map at one place, in split form. -/
theorem homSpace_map_comp_repointedArrow (b : SimplexCategoryᵒᵖ) :
    ((A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))).map (placeTailHom b) ≫
        repointedArrow g j q (alongTail n (op ⦋1⦌) b) =
      (labelledHom g j q).app b ≫ repointedAlongAt g j (op ⦋1⦌) b := by
  let X := A.obj j
  let φ : placeIndex n b ⟶ alongTail n (op ⦋1⦌) b := placeTailHom b
  have hl := ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).naturality φ).symm
  have hr := ((lift (X.objPoint (markedEnd g j (q 0)))
    (X.objPoint (markedEnd g j (q 1)))).naturality φ).symm
  have e₁ : (X.curry _⦋1⦌).map φ =
      (cellsLevel X (op ⦋1⦌)).app b ≫ alongCell j (A := A) (op ⦋1⦌) b := by
    refine Eq.trans ?_ (X.map_comp _ _)
    refine congrArg X.map (Quiver.Hom.unop_inj (funext fun i => ?_))
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  have e₀ : (X.curry _⦋0⦌).map φ =
      (cellsLevel X (op ⦋0⦌)).app b ≫ alongRow j (A := A) (op ⦋1⦌) b := by
    refine Eq.trans ?_ (X.map_comp _ _)
    refine congrArg X.map (Quiver.Hom.unop_inj (funext fun i => ?_))
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
    · refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  refine map_comp_map_eq hl hr _ _ (NatTrans.congr_app (ends_comp_endsBack X) b)
    (NatTrans.congr_app (objPoints_comp_endsBack_labels g j q) b)
    (vertexLeg_comp_alongRow j (op ⦋1⦌) b) (labelLeg_comp_alongRow g j (op ⦋1⦌) b) ?_ ?_ ?_
  · exact (Category.comp_id _).trans e₁
  · refine (Category.id_comp _).trans (vertexPower.hom_ext fun v => ?_)
    refine (vertexPower.lift_π (a := op ⦋1⦌) _ v).trans ?_
    refine Eq.trans ?_ ((congrArg (· ≫ vertexPower.π (op ⦋1⦌) _ v)
      (SSet.const_comp _ _)).trans (SSet.const_comp _ _)).symm
    exact congrArg SSet.const (discreteVertexMap_app_zero id (q v)).symm
  · refine vertexPower.hom_ext fun (v : Fin 2) => ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (vertexPower.lift_π (a := op ⦋1⦌) _ v)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (vertexPower.map_π (a := op ⦋1⦌) (alongRow j (op ⦋1⦌) b) v)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (vertexPower.lift_π (a := op ⦋1⦌) _ v))))).symm
    fin_cases v
    · exact (tensorHom_fst _ _).trans
          ((congrArg (fst _ _ ≫ ·) e₀).trans (Category.assoc _ _ _).symm)
    · exact (tensorHom_snd _ _).trans
          ((congrArg (snd _ _ ≫ ·) e₀).trans (Category.assoc _ _ _).symm)

/-- **At one place the arrows go to the cells of their labelled pinned edges.** -/
theorem repointedHom_comp_cellsLevel (b : SimplexCategoryᵒᵖ) :
    (repointedHom g j q).app (placeIndex n b) ≫
        (cellsLevel ((repointed A g).obj j) (op ⦋1⦌)).app b =
      (labelledHom g j q).app b ≫ repointedAlongAt g j (op ⦋1⦌) b :=
  (congrArg ((repointedHom g j q).app (placeIndex n b) ≫ ·)
    (cellsLevel_joinFirst ((repointedLevels A g).obj j) b)).trans
    ((repointedArrow_naturality g j q _ (placeTailHom b)).trans
      (homSpace_map_comp_repointedArrow g j q b))

end BraidedDualizability.FramedPart

end

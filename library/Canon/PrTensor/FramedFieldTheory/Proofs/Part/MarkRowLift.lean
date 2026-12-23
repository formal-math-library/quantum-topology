/-
Markings as points of a marked part.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkRows
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedNaturality

/-!
# The section of the map to the rows of markings

The new objects lie in a change of objects as objects over their images, with themselves as
marks, naturally. So the rows of markings map back to the first direction of the marked part, by
a section of the map keeping the marking, over the markings forgotten.

* `BraidedDualizability.FramedPart.objectsLift`: new objects as objects.
* `BraidedDualizability.FramedPart.markRowLift`: the section, with `markRowLift_markRowMap` and
  `markRowLift_ι`.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat Limits

noncomputable section

namespace BraidedDualizability.FramedPart

section Objects

variable {n : ℕ} {J : Type w} [Category.{v} J] (A : J ⥤ NUpleSimplicialSpace.{u} (n + 1))
  {Q : J ⥤ SSet.{u}} (g : Q ⟶ A ⋙ objectSpace n)

/-- The new objects satisfy the condition of the homotopy fibre product exactly. -/
theorem objects_condition (j : J) :
    g.app j ≫ vertexLegAt A j (op ⦋0⦌) (op (zeroIndex n)) =
      vertexPower.lift (op ⦋0⦌) (fun _ => 𝟙 (Q.obj j)) ≫
        (vertexPower.obj (op ⦋0⦌)).map (markAt A g j (op (zeroIndex n))) := by
  refine vertexPower.hom_ext fun v => ?_
  rw [Category.assoc, Category.assoc, vertexPower.map_π, ← Category.assoc (vertexPower.lift _ _),
    vertexPower.lift_π, Category.id_comp]
  show g.app j ≫ (((splitFirst n).obj (A.obj j)).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ v).op).app (op (zeroIndex n)) =
    g.app j ≫ (((splitFirst n).obj (A.obj j)).obj (op ⦋0⦌)).map (toZero (zeroIndex n)).op
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ v = 𝟙 _ from Subsingleton.elim _ _,
    show toZero (zeroIndex n) = 𝟙 _ from hom_zeroIndex_ext _ _]
  simp only [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app]

/-- The objects as points of the change of objects, with themselves as marks. -/
def objectsLift : Q ⟶ repointed A g ⋙ (evaluation _ _).obj (op (zeroIndex (n + 1))) where
  app j := hoPullback.lift (objects_condition A g j)
  naturality j j' e := by
    let φ : (((j, op ⦋0⦌), op (zeroIndex n)) :
        (J × SimplexCategoryᵒᵖ) × (Fin n → SimplexCategory)ᵒᵖ) ⟶
          ((j', op ⦋0⦌), op (zeroIndex n)) := Prod.mkHom (Prod.mkHom e (𝟙 _)) (𝟙 _)
    refine (hoPullback.comp_lift _ _).trans (Eq.trans ?_ (hoPullback.lift_map
      (objects_condition A g j) _ _ _ ((vertexLegs A).naturality φ).symm
        ((markLegs A g).naturality φ).symm).symm)
    refine hoPullback.lift_congr _ ?_ ?_
    · refine (g.naturality e).trans (congrArg (g.app j ≫ ·) ?_)
      show ((A ⋙ objectSpace n).map e) = ((((A ⋙ splitFirst n).map e).app (op ⦋0⦌)) ≫
        ((A ⋙ splitFirst n).obj j').map (𝟙 _)).app (op (zeroIndex n)) ≫
          (((A ⋙ splitFirst n).obj j').obj (op ⦋0⦌)).map (𝟙 _)
      simp
    · refine vertexPower.hom_ext fun v => ?_
      refine ((Category.assoc _ _ _).trans ((congrArg (Q.map e ≫ ·)
        (vertexPower.lift_π (fun _ => 𝟙 (Q.obj j')) v)).trans (Category.comp_id _))).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (uncurry_vertexPowers_map_π (Q ⋙ Functor.const _) e (𝟙 _) (𝟙 _) v)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (vertexPower.lift_π (fun _ => 𝟙 (Q.obj j)) _))))).symm
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The lifts lie over the images. -/
theorem objectsLift_ι (j : J) : (objectsLift A g).app j ≫
    ((repointedι A g).app j).app (op (zeroIndex (n + 1))) =
      g.app j ≫ (A.obj j).map (relabelFirst n (zeroIndex (n + 1))).op := by
  rw [repointedι_app_app]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (hoPullback.lift_fst (objects_condition A g j)))

/-- The lifts are marked by themselves. -/
theorem objectsLift_marks (j : J) : (objectsLift A g).app j ≫
    ((repointedMarks A g).app j).app (op (zeroIndex (n + 1))) =
      vertexPower.lift (op ⦋0⦌) fun _ => 𝟙 (Q.obj j) := by
  refine Eq.trans (congrArg ((objectsLift A g).app j ≫ ·) (?_ : _ = hoPullback.snd
    (vertexLegAt A j (op ⦋0⦌) (op (zeroIndex n)))
      ((vertexPower.obj (op ⦋0⦌)).map (markAt A g j (op (zeroIndex n))))))
    (hoPullback.lift_snd (objects_condition A g j))
  refine Eq.trans (b := (hoPullback.snd (vertexLegAt A j (op ⦋0⦌) (op (zeroIndex n)))
    ((vertexPower.obj (op ⦋0⦌)).map (markAt A g j (op (zeroIndex n)))) ≫ 𝟙 _) ≫ 𝟙 _) rfl ?_
  simp

end Objects

variable {n : ℕ} {J : Type w} [Category.{v} J] {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}}
  (B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)) (p : M ⟶ rowObjects B) (j : J)

/-- The structure maps of the first direction of levels joined. -/
theorem joinFirst_slice_map (V : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1)))
    {a b : SimplexCategoryᵒᵖ} (φ : a ⟶ b) :
    (((joinFirst (n + 1)).obj V).slice 0 (zeroIndex (n + 2))).map φ =
      (V.map φ).app (op (zeroIndex (n + 1))) := by
  let φ' := (sliceFunctor 0 (zeroIndex (n + 2))).map φ.unop
  let t : (op (zeroIndex (n + 1)) : (Fin (n + 1) → SimplexCategory)ᵒᵖ) ⟶ op (zeroIndex (n + 1)) :=
    Quiver.Hom.op (X := zeroIndex (n + 1)) (Y := zeroIndex (n + 1)) fun i => φ' i.succ
  refine Eq.trans (b := (V.map φ).app (op (zeroIndex (n + 1))) ≫ (V.obj b).map t) rfl ?_
  have e : t = 𝟙 _ := Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  rw [e, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The first direction of levels joined is their row. -/
def joinFirstRow (V : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1))) :
    V ⋙ (evaluation _ _).obj (op (zeroIndex (n + 1))) ⟶
      ((joinFirst (n + 1)).obj V).slice 0 (zeroIndex (n + 2)) where
  app a := 𝟙 ((V.obj a).obj (op (zeroIndex (n + 1))))
  naturality _ _ φ :=
    (Category.comp_id _).trans ((joinFirst_slice_map V φ).symm.trans (Category.id_comp _).symm)

/-- The new objects of the levels, as objects in the first direction. -/
def markLevelsLift : markRow M j ⟶
    (markedLevels B p).obj j ⋙ (evaluation _ _).obj (op (zeroIndex (n + 1))) where
  app a := (objectsLift (rows B) p).app (j, a)
  naturality _ _ φ := (objectsLift (rows B) p).naturality (Prod.mkHom (𝟙 j) φ)

/-- **The section of the map to the row of markings.** -/
def markRowLift : markRow M j ⟶ ((markedPart B p).obj j).slice 0 (zeroIndex (n + 2)) :=
  markLevelsLift B p j ≫ joinFirstRow ((markedLevels B p).obj j)

/-- The marking of a point in the first direction, on the levels. -/
theorem joinFirstRow_markRowApp (a : SimplexCategoryᵒᵖ) :
    (joinFirstRow ((markedLevels B p).obj j)).app a ≫ markRowApp B p j a =
      ((repointedMarks (rows B) p).app (j, a)).app (op (zeroIndex (n + 1))) ≫
        vertexPower.π (op ⦋0⦌) (M.obj (j, a)) 0 := by
  exact Category.id_comp _

/-- It is a section. -/
theorem markRowLift_markRowMap : markRowLift B p j ≫ markRowMap B p j = 𝟙 _ :=
  NatTrans.ext (funext fun a => (Category.assoc _ _ _).trans
    ((congrArg ((markLevelsLift B p j).app a ≫ ·) (joinFirstRow_markRowApp B p j a)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (objectsLift_marks (rows B) p (j, a))).trans
          (vertexPower.lift_π (fun _ => 𝟙 (M.obj (j, a))) 0)))))

/-- Forgetting the markings of a point in the first direction, on the levels. -/
theorem joinFirstRow_ι (a : SimplexCategoryᵒᵖ) :
    (joinFirstRow ((markedLevels B p).obj j)).app a ≫
        ((markedPartι B p).app j).app (rowIndex a) =
      ((repointedι (rows B) p).app (j, a)).app (op (zeroIndex (n + 1))) ≫
        (B.obj j).map (relabelFirst (n + 1) (rowIndex (n := n) a).unop).op := by
  refine (Category.id_comp _).trans ?_
  refine Eq.trans (b := (((repointedι (rows B) p).app (j, a)).app (op (zeroIndex (n + 1))) ≫ 𝟙 _) ≫
      (B.obj j).map (relabelFirst (n + 1) (rowIndex (n := n) a).unop).op) rfl ?_
  rw [Category.comp_id]

/-- The index of the levels `(a, 0, …, 0)`, relabelled. -/
abbrev levelRelabel (n : ℕ) (a : SimplexCategory) : (sliceFunctor 0 (zeroIndex (n + 2))).obj a ⟶
    (consFunctor (n + 1)).obj (a, (consFunctor n).obj (⦋0⦌, zeroIndex n)) :=
  relabelFirst (n + 1) ((sliceFunctor 0 (zeroIndex (n + 2))).obj a) ≫
    (consFunctor (n + 1)).map (Prod.mkHom (𝟙 a) (relabelFirst n (zeroIndex (n + 1))))

/-- Forgetting the markings gives back the simplices. -/
theorem markRowLift_ι (a : SimplexCategoryᵒᵖ) : (markRowLift B p j).app a ≫
    ((markedPartι B p).app j).app (rowIndex a) =
      p.app (j, a) ≫ (B.obj j).map (levelRelabel n a.unop).op := by
  refine (Category.assoc _ _ _).trans
    ((congrArg ((markLevelsLift B p j).app a ≫ ·) (joinFirstRow_ι B p j a)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (objectsLift_ι (rows B) p (j, a))).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (p.app (j, a) ≫ ·) ?_)
  refine Eq.trans (b := (B.obj j).map ((consFunctor (n + 1)).map
    (Prod.mkHom (𝟙 a.unop) (relabelFirst n (zeroIndex (n + 1))))).op ≫
      (B.obj j).map (relabelFirst (n + 1) (rowIndex (n := n) a).unop).op) rfl ?_
  exact ((B.obj j).map_comp _ _).symm

end BraidedDualizability.FramedPart

end

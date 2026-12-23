import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HoPoint
import Canon.Lemmas.StandardForms.AnySize.Counits
import Canon.StandardForms.AnySize.Proofs.OnFamiliesSupport

/-!
# Counits of adjunctions in the retracting pieces of a large target

For constructions with countable support the counits of adjunctions with fixed ends are a supported
predicate.  So the value of a disc at a cut of its circle gives such a counit in every subdiagram
onto which countable diagrams retract, if it does so in the whole diagram.

## Main results

* `StandardForms.AnySize.isSupportedPred_isCounitOver`
* `StandardForms.AnySize.IsCutCounit.of_incl`: counits at cuts of circles descend.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat CobordismLurie.AnyUniverse
open HigherCat.NUpleSimplicialSpace (objMap)
open IsTwoDualizableObject (IsAdjunctionCellOf)

noncomputable section

namespace StandardForms.AnySize

variable {D : Type} [SmallCategory D] {F : (D ⥤ SSet.{w}) ⥤ Type w}

section Over

variable {N : ℕ} {Φ : (D ⥤ SSet.{w}) ⥤ NUpleSimplicialSpace.{w} N} (hΦ : HasSupportedLevels Φ)
  {j : ℕ}
include hΦ

/-- **Being an adjunction with named unit and counit is supported.** -/
theorem isSupportedPred_isAdjunctionCellOf (ω : ∀ X, F.obj X → (cellsPoints Φ j 4).obj X)
    (η ε : ∀ X, F.obj X → (hoArrows (cellsRow Φ j 1)).obj X)
    (hω : IsNaturalFamily (cellsPoints Φ j 4) ω)
    (hη : IsNaturalFamily (hoArrows (cellsRow Φ j 1)) η)
    (hε : IsNaturalFamily (hoArrows (cellsRow Φ j 1)) ε) :
    IsSupportedPred fun X p =>
      IsAdjunctionCellOf ((cellsFunctor.{w} j).obj (Φ.obj X)) (ω X p) (η X p) (ε X p) := by
  have key : IsSupportedPred (F := FunctorToTypes.prod (cellsPoints Φ j 4)
      (FunctorToTypes.prod (hoArrows (cellsRow Φ j 1)) (hoArrows (cellsRow Φ j 1)))) fun X p =>
        IsAdjunctionCellOf ((cellsFunctor.{w} j).obj (Φ.obj X)) p.1 p.2.1 p.2.2 := by
    refine .exists_ (isCountablySupported_hoArrows_cellsRow hΦ j 2) _ (.exists_
      (isCountablySupported_hoArrows_cellsRow hΦ j 2) _ ?_)
    iterate 6 refine .exists_ (isCountablySupported_hoArrows_cellsRow hΦ j 1) _ ?_
    repeat' apply IsSupportedPred.and
    all_goals first
      | refine isSupportedPred_eq_points hΦ _ _ ?_ ?_
      | refine isSupportedPred_isComposite_cells hΦ _ _ _ ?_ ?_ ?_
      | refine isSupportedPred_isHorizontalComposite hΦ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
      | refine .exists_ (isCountablySupported_hoArrows_cellsRow hΦ j 1) _ (.and
          (isSupportedPred_isComposite_cells hΦ _ _ _ ?_ ?_ ?_)
          (isSupportedPred_isComposite_cells hΦ _ _ _ ?_ ?_ ?_))
    all_goals repeat' first
      | with_reducible refine isNaturalFamily_id ?_
      | with_reducible refine isNaturalFamily_δ _ ?_
      | with_reducible refine isNaturalFamily_src ?_
      | with_reducible refine isNaturalFamily_tgt ?_
      | with_reducible refine isNaturalFamily_edgeOf ?_ _ _
      | with_reducible refine isNaturalFamily_triangleOf ?_ _ _ _
      | exact fun _ _ _ _ => rfl
    · exact isNaturalFamily_map _ (isNaturalFamily_map _ (isNaturalFamily_map _ fun _ _ _ _ => rfl))
  exact key.comap (fun X p => (ω X p, η X p, ε X p)) fun f p =>
    Prod.ext (hω _ _ f p) (Prod.ext (hη _ _ f p) (hε _ _ f p))

end Over

section Levels

/-- The arrows of a level. -/
abbrev levelArrows (Q : (D ⥤ SSet.{w}) ⥤ SimplicialObject (SimplicialObject SSet.{w})) (a : ℕ) :
    (D ⥤ SSet.{w}) ⥤ Type w :=
  hoArrows (Q ⋙ (evaluation _ _).obj (op ⦋a⦌))

/-- The points of a level. -/
abbrev levelPoints (Q : (D ⥤ SSet.{w}) ⥤ SimplicialObject (SimplicialObject SSet.{w})) (a : ℕ) :
    (D ⥤ SSet.{w}) ⥤ Type w :=
  ((Q ⋙ (evaluation _ _).obj (op ⦋a⦌)) ⋙ (evaluation _ _).obj (op ⦋0⦌)) ⋙
    (evaluation _ _).obj (op ⦋0⦌)

variable {Q : (D ⥤ SSet.{w}) ⥤ SimplicialObject (SimplicialObject SSet.{w})}
  (hQ : ∀ a b, IsCountablySupportedSpace ((Q ⋙ (evaluation _ _).obj a) ⋙ (evaluation _ _).obj b))
include hQ

/-- Composites of natural families of arrows of a level are supported. -/
theorem isSupportedPred_isComposite_levels {a : ℕ} (u v w : ∀ X, F.obj X → (levelArrows Q a).obj X)
    (hu : IsNaturalFamily (levelArrows Q a) u) (hv : IsNaturalFamily (levelArrows Q a) v)
    (hw : IsNaturalFamily (levelArrows Q a) w) :
    IsSupportedPred fun X p => HoArrow.IsComposite (u X p) (v X p) (w X p) :=
  (isSupportedPred_isComposite (hQ (op ⦋a⦌))).comap (fun X p => (u X p, v X p, w X p))
    fun f p => Prod.ext (hu _ _ f p) (Prod.ext (hv _ _ f p) (hw _ _ f p))

variable {N : ℕ} {Φ : (D ⥤ SSet.{w}) ⥤ NUpleSimplicialSpace.{w} N} (hΦ : HasSupportedLevels Φ)
  {j : ℕ} (p : Φ ⋙ cellsFunctor j ⟶ Q)
include hΦ

/-- **Being a counit over a map is supported**, for a map from levels with countable support. -/
theorem isSupportedPred_isCounitOver :
    IsSupportedPred (F := FunctorToTypes.prod (levelPoints Q 2) (levelArrows Q 1)) fun X d =>
      IsCounitOver (p.app X) d.1 d.2 := by
  have hA : ∀ a, IsCountablySupported (levelArrows Q a) := fun a =>
    isCountablySupported_hoArrows (hQ (op ⦋a⦌))
  refine .and ?_ (.exists_ (isCountablySupported_cellsPoints hΦ j 4) _ ?_)
  · refine .eq (hQ (op ⦋1⦌) (op ⦋0⦌) (op ⦋0⦌)) _ _ (fun _ _ => rfl) fun f d => ?_
    exact edgeOf_map (Q.map f) d.1 2 2
  iterate 2 refine .exists_ (isCountablySupported_hoArrows_cellsRow hΦ j 1) _ ?_
  refine .exists_ (hA 2) _ (.exists_ (hA 1) _ ?_)
  refine .and (isSupportedPred_isAdjunctionCellOf hΦ _ _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    fun _ _ _ _ => rfl) (.and ((isSupportedPred_isIso (hQ (op ⦋2⦌))).comap _ fun _ _ => rfl)
      (.and ?_ (.and ?_ (.and ?_ ?_))))
  · refine .eq (hQ (op ⦋2⦌) (op ⦋0⦌) (op ⦋0⦌)) _ _ (fun _ _ => rfl) fun {X X'} f d => ?_
    refine (congrArg _ (triangleOf_map ((cellsFunctor j).map (Φ.map f)) d.1.1.1.1.2 0 1 2)).trans ?_
    exact congrArg (fun t => ((t.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (triangleOf ((cellsFunctor j).obj (Φ.obj X)) d.1.1.1.1.2 0 1 2)) (p.naturality f)
  · exact .eq (hQ (op ⦋2⦌) (op ⦋0⦌) (op ⦋0⦌)) _ _ (fun _ _ => rfl) fun _ _ => rfl
  · exact isSupportedPred_isComposite_levels hQ _ _ _
      (fun _ _ f d => HoArrow.map_map_op (Q.map f) (SimplexCategory.δ 1) d.1.2) (fun _ _ _ _ => rfl)
      fun _ _ _ _ => rfl
  · refine isSupportedPred_isComposite_levels hQ _ _ _ (fun X X' f d => ?_)
      (fun _ _ f d => HoArrow.map_map_op (Q.map f) (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl)
        d.1.2) fun _ _ _ _ => rfl
    refine (HoArrow.map_map _ _ _).trans (Eq.trans ?_ (HoArrow.map_map _ _ _).symm)
    exact congrArg (fun t => HoArrow.map (t.app (op ⦋1⦌)) d.1.1.2) (p.naturality f)

end Levels

section Copies

/-- The bisimplicial spaces of levels, functorially. -/
def pairLevelsFunctor :
    NUpleSimplicialSpace.{w} 2 ⥤ SimplicialObject (SimplicialObject SSet.{w}) where
  obj Y := pairLevels Y
  map f := pairLevelsMap f

variable (Φ : (D ⥤ SSet.{w}) ⥤ NUpleSimplicialSpace.{w} 2) (ι : Type w)

/-- Forgetting the labels in the full sub-(∞,2)-categories on all families, naturally. -/
def forgetFamilies :
    (Φ ⋙ onFamilies ι ⋙ ofLevels) ⋙ cellsFunctor 1 ⟶ Φ ⋙ familyCopies ι ⋙ pairLevelsFunctor where
  app X := (cellsOfLevels _).hom ≫ onObjects.forget _ (allFamilies (Φ.obj X))
  naturality X X' f := by
    have h := onObjects.map_forget ((familyCopies ι).map (Φ.map f)) (imageFamily (Φ.map f))
      (objMap_familyCopies (Φ.map f))
    refine Eq.trans ?_ ((congrArg ((cellsOfLevels _).hom ≫ ·) h).trans (Category.assoc _ _ _).symm)
    rfl

variable {Φ ι} {X : D ⥤ SSet.{w}}

/-- **Counits on one family among all**: they are those of the copy of the family. -/
theorem isCounitOver_forget_iff {X : D ⥤ SSet.{w}} (i₀ : ι) {x : ι → (Φ.obj X).Obj}
    {t : ((pairLevels (Φ.obj X) _⦋2⦌) _⦋0⦌) _⦋0⦌} {e : HoArrow (pairLevels (Φ.obj X) _⦋1⦌)} :
    IsCounitOver (onObjects.forget (Φ.obj X) x) t e ↔
      IsCounitOver ((forgetFamilies Φ ι).app X)
        ((((pairLevelsMap (copyAt x)).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) t)
        (e.map ((pairLevelsMap (copyAt x)).app (op ⦋1⦌))) := by
  refine ⟨fun h => h.map (toFamilies (Φ.obj X) x ≫ (cellsOfLevels _).inv) _ ?_, fun h => ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans ?_)
    exact onObjects.map_forget (copyAt x) (fun i => (i, x)) (objMap_copyAt x)
  · have e₀ : pairLevelsMap (copyAt x) ≫ pairLevelsMap (ofCopyAt x i₀) = 𝟙 (pairLevels (Φ.obj X)) :=
      (pairLevelsFunctor.map_comp _ _).symm.trans
        ((congrArg pairLevelsFunctor.map (copyAt_ofCopyAt x i₀)).trans (pairLevelsFunctor.map_id _))
    have h' := h.map (p' := onObjects.forget (Φ.obj X) x)
      ((cellsOfLevels _).hom ≫ ofFamilies (Φ.obj X) x i₀) (pairLevelsMap (ofCopyAt x i₀))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (onObjects.map_forget (ofCopyAt x i₀) _
        (objMap_ofCopyAt x i₀))).trans (Category.assoc _ _ _).symm))
    exact (congrArg₂ (IsCounitOver (onObjects.forget (Φ.obj X) x))
      (congrArg (fun f => ((f.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) t) e₀)
      ((HoArrow.map_map _ _ _).trans ((congrArg (fun f => e.map (f.app (op ⦋1⦌))) e₀).trans
        (HoPoint.map_id_arrow_eq e)))).mp h'

variable [Countable ι] (hΦ : HasSupportedLevels Φ)
include hΦ

omit [Countable ι] in
/-- The levels have countable support. -/
theorem isCountablySupportedSpace_pairLevels (a b : SimplexCategoryᵒᵖ) :
    IsCountablySupportedSpace
      (((Φ ⋙ pairLevelsFunctor) ⋙ (evaluation _ _).obj a) ⋙ (evaluation _ _).obj b) :=
  hΦ (op ((consFunctor 1).obj (a.unop, fun _ => b.unop)))

/-- **Counits of adjunctions with fixed ends are supported.** -/
theorem isSupportedPred_exists_isCounitOver (i₀ : ι)
    (t : ∀ X, F.obj X → (levelPoints (Φ ⋙ pairLevelsFunctor) 2).obj X)
    (e : ∀ X, F.obj X → (levelArrows (Φ ⋙ pairLevelsFunctor) 1).obj X)
    (ht : IsNaturalFamily (levelPoints (Φ ⋙ pairLevelsFunctor) 2) t)
    (he : IsNaturalFamily (levelArrows (Φ ⋙ pairLevelsFunctor) 1) e) :
    IsSupportedPred fun X d =>
      ∃ a : ι → (Φ.obj X).Obj, IsCounitOver (onObjects.forget (Φ.obj X) a) (t X d) (e X d) := by
  refine (congrArg IsSupportedPred (funext₂ fun X d => propext (exists_congr fun a =>
    isCounitOver_forget_iff i₀))).mpr ?_
  have h := isSupportedPred_isCounitOver
    (isCountablySupportedSpace_pairLevels (hasSupportedLevels_familyCopies (ι := ι) hΦ))
    (fun K => isCountablySupportedSpace_onFamilies hΦ (op (K.unop 0)) (op (K.unop 1)))
    (forgetFamilies Φ ι)
  refine .exists_ (isCountablySupported_families hΦ) _ (h.comap
    (F := FunctorToTypes.prod F (families Φ ι)) (fun X d =>
      ((((pairLevelsMap (copyAt d.2)).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (t X d.1),
        (e X d.1).map ((pairLevelsMap (copyAt d.2)).app (op ⦋1⦌)))) fun f d => Prod.ext ?_ ?_)
  · exact congrArg (((pairLevelsMap (copyAt ((families Φ ι).map f d.2))).app (op ⦋2⦌)).app
      (op ⦋0⦌) |>.app (op ⦋0⦌)) (ht _ _ f d.1)
  · refine (congrArg (HoArrow.map ((pairLevelsMap (copyAt ((families Φ ι).map f d.2))).app
      (op ⦋1⦌))) (he _ _ f d.1)).trans ?_
    exact (HoArrow.map_map _ _ _).trans (HoArrow.map_map ((pairLevelsMap (copyAt d.2)).app (op ⦋1⦌))
      ((pairLevelsMap ((familyCopies ι).map (Φ.map f))).app (op ⦋1⦌)) (e _ d.1)).symm

/-- **Being a counit at a cut is supported.** -/
theorem isSupportedPred_isCutCounit (i₀ : ι) :
    IsSupportedPred (F := FunctorToTypes.prod (levelArrows (Φ ⋙ pairLevelsFunctor) 1)
      (FunctorToTypes.prod (levelArrows (Φ ⋙ pairLevelsFunctor) 1)
        (FunctorToTypes.prod (levelArrows (Φ ⋙ pairLevelsFunctor) 1)
          (levelPoints (Φ ⋙ pairLevelsFunctor) 2)))) fun X d =>
      IsCutCounit ι (Φ.obj X) ⟨d.1, d.2.1, d.2.2.1, d.2.2.2⟩ := by
  have hL := isCountablySupportedSpace_pairLevels hΦ
  iterate 4 refine .exists_ (isCountablySupported_hoArrows (hL (op ⦋1⦌))) _ ?_
  refine .and ?_ (.and ?_ (.and ((isSupportedPred_isIso (hL (op ⦋1⦌))).comap _ fun _ _ => rfl)
    (.and ?_ (isSupportedPred_exists_isCounitOver hΦ i₀ _ _ (fun _ _ _ _ => rfl)
      fun _ _ _ _ => rfl))))
  all_goals
    refine isSupportedPred_isComposite_levels hL _ _ _ ?_ ?_ ?_ <;> exact fun _ _ _ _ => rfl

/-- **Counits at cuts descend** to subdiagrams onto which countable diagrams retract. -/
theorem IsCutCounit.of_incl (i₀ : ι) {X : D ⥤ SSet.{w}} {Y : SubDiagram X}
    (hY : RetractsCountable Y) {d : CutData (Φ.obj Y.diagram)}
    (h : IsCutCounit ι (Φ.obj X) (d.map (Φ.map Y.incl))) : IsCutCounit ι (Φ.obj Y.diagram) d := by
  have hL := isCountablySupportedSpace_pairLevels hΦ
  have hA := isCountablySupported_hoArrows (hL (op ⦋1⦌))
  exact (isSupportedPred_isCutCounit hΦ i₀).of_incl
    (hA.prod (hA.prod (hA.prod (hL (op ⦋2⦌) (op ⦋0⦌) (op ⦋0⦌))))) hY
    (d.glue, d.side, d.disc, d.halves) h

end Copies

end StandardForms.AnySize

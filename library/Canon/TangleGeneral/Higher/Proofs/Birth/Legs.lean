import Canon.TangleGeneral.Higher.Proofs.Birth.ChainAfter
import Canon.TangleGeneral.Higher.Proofs.Birth.InnerSqueeze
import Canon.TangleGeneral.Higher.Proofs.Birth.InnerStage
import Canon.TangleGeneral.Higher.Proofs.Birth.OldLegChain

/-!
# The old leg of the part at the births

The first stages of both legs trim the members, cut them down to the inner intervals of the last
time and squeeze them onto their folds.  The two last keep the tangles without new points, and
those with one, as horizontal points stay.  When a last deformation takes the squeezed tangles,
keeping those without new points, into these, the tangles without new points of the part include
in it by a weak equivalence.

## Main definitions

* `TangleGeneral.Higher.trimmedInnerMap`: the first map, onto trimmed tangles on inner intervals.

## Main results

* `TangleGeneral.Higher.unmarked_innerStage_iff`: the inner stage keeps the unmarked tangles.
* `TangleGeneral.Higher.unmarked_foldSqueezeStage_iff`, `hasCentre_foldSqueezeStage_iff`: so does
  the squeeze.
* `TangleGeneral.Higher.isWeakEquivalence_inf_unmarked_of_stages`: **the old leg.**
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G₀ : MarkCondition k (n + 1) V}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {Z : ((markedTangles π V).obj d).Subcomplex}
  (S : SimplexData (Z : SSet))

section Inner

variable (hinner : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (Z : SSet).obj L),
  innerCut (z.1 : LabelledSimplex (r := 0) (pathStart (markProj π V)) (fun i ↦ (d.unop i).len)
    L.unop.len) w ∈ Z.obj L)
  {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)

/-- **The inner stage keeps the tangles without new points** and makes no others so. -/
theorem unmarked_innerStage_iff :
    (newMarking π G₀).unmarked.Mem
        (S.toSimplex ((innerStage S hinner).deform w D)).1 ↔
      (newMarking π G₀).unmarked.Mem (S.toSimplex D).1 := by
  rw [toSimplex_innerStage]
  exact forall₂_congr fun y s ↦ not_congr (isPoint_innerCut_iff _ w G₀ y s)

end Inner

section Squeeze

variable (r : (Z : SSet) ⟶ (markedTangles π V).obj d)
  (hfold : ∀ {L} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hn : 0 < n)
  (hsq : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L)
    (C : FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))),
      squeezeFold (r.app L z : LabelledSimplex (r := 0) (pathStart (markProj π V))
        (fun i ↦ (d.unop i).len) L.unop.len) C.toProfile C.isFold C.isSmooth hn w ∈ Z.obj L)
  {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)

/-- **The squeeze has the new points of the first map.** -/
theorem isPoint_foldSqueezeStage_iff (y : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex L.unop.len) :
    (newMarking π G₀).IsPoint (S.toSimplex ((foldSqueezeStage S r hfold hn hsq).deform w D)).1
        y s ↔
      (newMarking π G₀).IsPoint (r.app L (S.toSimplex D)) y s := by
  obtain ⟨C⟩ := hfold (S.toSimplex D)
  rw [toSimplex_foldSqueezeStage S r hfold hn hsq w D C]
  exact isPoint_cutDown_iff _ _ _ _
    (fun _ _ ↦ C.isFold.mem_boxFamily_of_isPoint C.isSmooth hn w) y s

/-- **It has no new points exactly when the image under the first map has none.** -/
theorem unmarked_foldSqueezeStage_iff :
    (newMarking π G₀).unmarked.Mem
        (S.toSimplex ((foldSqueezeStage S r hfold hn hsq).deform w D)).1 ↔
      (newMarking π G₀).unmarked.Mem (r.app L (S.toSimplex D)) :=
  forall₂_congr fun y s ↦ not_congr (isPoint_foldSqueezeStage_iff S r hfold hn hsq w D y s)

/-- It has one in each member exactly when the image has. -/
theorem hasCentre_foldSqueezeStage_iff :
    (newMarking π G₀).HasCentre
        (S.toSimplex ((foldSqueezeStage S r hfold hn hsq).deform w D)).1 ↔
      (newMarking π G₀).HasCentre (r.app L (S.toSimplex D)) :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun y s ↦
    iff_congr (isPoint_foldSqueezeStage_iff S r hfold hn hsq w D y s) Iff.rfl

end Squeeze

variable (trim : S.Stage)

/-- **The first map**: the trimmed tangles cut down to the inner intervals. -/
def trimmedInnerMap : (Z : SSet) ⟶ (markedTangles π V).obj d :=
  trim.map 1 ≫ innerMap Z

/-- The first map is computed by any data. -/
theorem trimmedInnerMap_app {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    (trimmedInnerMap S trim).app L (S.toSimplex D) =
      innerCut ((S.toSimplex (trim.deform (fun _ ↦ 1) D)).1 : LabelledSimplex (r := 0)
        (pathStart (markProj π V)) (fun i ↦ (d.unop i).len) L.unop.len) fun _ ↦ 1 :=
  congrArg (fun z ↦ (innerMap Z).app L z) (trim.deformed_eq rfl fun _ ↦ 1)

/-- **The old leg of the part at the births**: trimming, the inner intervals, the squeeze, and a
deformation from the squeezed tangles, keeping those without new points, into these. -/
theorem isWeakEquivalence_inf_unmarked_of_stages
    (htrim₀ : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex (trim.deform (fun _ ↦ 0) D) = S.toSimplex D)
    (htrim : ∀ (L : SimplexCategoryᵒᵖ) (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      (newMarking π G₀).unmarked.Mem (S.toSimplex D).1 →
        (newMarking π G₀).unmarked.Mem (S.toSimplex (trim.deform w D)).1)
    (hinner : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
      innerCut (z.1 : LabelledSimplex (r := 0) (pathStart (markProj π V))
        (fun i ↦ (d.unop i).len) L.unop.len) w ∈ Z.obj L)
    (hfold : ∀ {L} (z : (Z : SSet).obj L),
      Nonempty (FoldStar (LabelledSimplex.toPBordSimplex ((trimmedInnerMap S trim).app L z))))
    (hn : 0 < n)
    (hsq : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L)
      (C : FoldStar (LabelledSimplex.toPBordSimplex ((trimmedInnerMap S trim).app L z))),
        squeezeFold ((trimmedInnerMap S trim).app L z : LabelledSimplex (r := 0)
          (pathStart (markProj π V)) (fun i ↦ (d.unop i).len) L.unop.len)
          C.toProfile C.isFold C.isSmooth hn w ∈ Z.obj L)
    (last : S.Stage)
    (hlast₀ : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex ((foldSqueezeStage S (trimmedInnerMap S trim) hfold hn hsq).deform
        (fun _ ↦ 1) D) = S.toSimplex (last.deform (fun _ ↦ 0) D))
    (hlast : ∀ (L : SimplexCategoryᵒᵖ) (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      (newMarking π G₀).unmarked.Mem (S.toSimplex D).1 →
        (newMarking π G₀).unmarked.Mem (S.toSimplex (last.deform w D)).1)
    (hend : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      (newMarking π G₀).unmarked.Mem (S.toSimplex (last.deform (fun _ ↦ 1) D)).1) :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (inf_le_left : Z ⊓ (newMarking π G₀).unmarked.set d ≤ Z)) := by
  refine SimplexData.isWeakEquivalence_homOfLE_inf (N := 3)
    ![trim, (innerStage S hinner).after trim,
      foldSqueezeStage S (trimmedInnerMap S trim) hfold hn hsq, last]
    (fun i L w D hD ↦ ?_) htrim₀ (fun i L D ↦ ?_) hend
  · fin_cases i
    · exact htrim L w D hD
    · exact (unmarked_innerStage_iff S hinner w _).2 (htrim L _ D hD)
    · refine (unmarked_foldSqueezeStage_iff S _ hfold hn hsq w D).2 ?_
      rw [trimmedInnerMap_app, ← toSimplex_innerStage S hinner]
      exact (unmarked_innerStage_iff S hinner _ _).2 (htrim L _ D hD)
    · exact hlast L w D hD
  · fin_cases i
    · exact ((innerStage S hinner).toSimplex_after_zero trim
        (fun _ E ↦ toSimplex_innerStage_zero S hinner E) D).symm
    · refine Subtype.ext ?_
      refine Eq.trans ?_ (toSimplex_foldSqueezeStage_zero S _ hfold hn hsq D).symm
      exact (toSimplex_innerStage S hinner _ _).trans (trimmedInnerMap_app S trim D).symm
    · exact hlast₀ L D

end TangleGeneral.Higher

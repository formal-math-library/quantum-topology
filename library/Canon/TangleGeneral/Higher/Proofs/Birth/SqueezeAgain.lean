import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossRoom
import Canon.TangleGeneral.Higher.Proofs.Birth.LegsBirth

/-!
# Squeezing again before a contraction

Near the ends of a squeezed span the axis leaves the window, so the members have no room to
contract there.  After a stage of a part within the part at the births which ends at tangles whose
members have the form, they are cut down to the inner intervals and squeezed once more onto their
profiles.  When the part holds each birth with the new points of one of its own, both deformations
stay in it, the last ends again at such tangles, and its boxes give the tangles before it room.

## Main definitions

* `TangleGeneral.Higher.IsBirthSubpart`: a part of the part at the births closed under equal new
  points.
* `TangleGeneral.Higher.innerAgainStage`: the inner intervals after a stage.
* `TangleGeneral.Higher.squeezeAgainMap`: the end of the stage on inner intervals.
* `TangleGeneral.Higher.squeezeAgainStage`: the squeeze from there.

## Main results

* `TangleGeneral.Higher.toSimplex_innerAgainStage_zero`,
  `toSimplex_squeezeAgainStage_zero`: they join end to end.
* `TangleGeneral.Higher.isAcrossRoom_squeezeAgainMap`: **the room.**
* `TangleGeneral.Higher.hasBirthForm_squeezeAgainStage`: the forms.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))} {p : Fin (n + 1)}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}

variable (π p Q B) in
/-- **A part of the part at the births closed under equal new points**: it holds each birth with
the new points of one of its own. -/
structure IsBirthSubpart (Z : ((markedTangles π (Mark k n)).obj d).Subcomplex) : Prop where
  le : Z ≤ birthPart π p Q B IsStarMember d
  mem_of_points : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ ⦃z z' : ((markedTangles π (Mark k n)).obj d).obj L⦄,
    z ∈ Z.obj L → z' ∈ (birthPart π p Q B IsStarMember d).obj L →
      (∀ (G : MarkCondition k (n + 1) (Mark k n)) y s,
        (newMarking π G).IsPoint z' y s ↔ (newMarking π G).IsPoint z y s) → z' ∈ Z.obj L

variable {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex}
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
  (hZ : IsBirthSubpart π p Q B Z)
  (S : SimplexData (Z : SSet)) (hn : 1 ≤ n) (last : S.Stage)
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len),
    HasBirthForm p Q (simplexMembers ((S.toSimplex (last.deform (fun _ ↦ 1) D)).1 :
      LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) L.unop.len) s))

include hB hZ hn in
/-- The inner intervals stay in the part. -/
theorem IsBirthSubpart.innerCut_mem {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (Z : SSet).obj L) :
    innerCut (z.1 : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len) w ∈ Z.obj L :=
  hZ.mem_of_points z.2 (innerCut_mem_birthPart hB hn w ⟨z.1, hZ.le _ z.2⟩)
    fun G y s ↦ isPoint_innerCut_iff _ w G y s

/-- **The inner intervals after the stage.** -/
def innerAgainStage : S.Stage :=
  (innerStage S fun w z ↦ hZ.innerCut_mem hB hn w z).after last

/-- They start at the end of the stage. -/
theorem toSimplex_innerAgainStage_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    S.toSimplex ((innerAgainStage hB hZ S hn last).deform (fun _ ↦ 0) D) =
      S.toSimplex (last.deform (fun _ ↦ 1) D) :=
  toSimplex_innerStage_zero S (fun w z ↦ hZ.innerCut_mem hB hn w z) _

/-- **The end of the stage on inner intervals.** -/
abbrev squeezeAgainMap : (Z : SSet) ⟶
    (markedTangles π (Mark k n)).obj d :=
  trimmedInnerMap S last

include hform in
/-- Its members have the form. -/
theorem hasBirthForm_squeezeAgainMap {L : SimplexCategoryᵒᵖ}
    (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len) :
    HasBirthForm p Q (simplexMembers ((squeezeAgainMap S last).app L z : LabelledSimplex
      (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) s) := by
  rw [← S.toSimplex_choose z, squeezeAgainMap, trimmedInnerMap_app]
  exact hasBirthForm_simplexMembers_cutDown _ _ _ _ s (hform _ s)

include hZ hn hform in
/-- Its families are about smooth star profiles. -/
theorem nonempty_foldStar_squeezeAgainMap {L : SimplexCategoryᵒᵖ}
    (z : (Z : SSet).obj L) :
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex ((squeezeAgainMap S last).app L z))) := by
  rw [← S.toSimplex_choose z, squeezeAgainMap, trimmedInnerMap_app]
  exact nonempty_foldStar_innerCut hn _ (hform _)
    (hZ.le _ (S.toSimplex (last.deform (fun _ ↦ 1) (S.choose z))).2).2

include hB hZ hform in
/-- Its squeezes are in the part. -/
theorem squeezeFold_squeezeAgainMap_mem {L : SimplexCategoryᵒᵖ}
    (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L)
    (C : FoldStar (LabelledSimplex.toPBordSimplex ((squeezeAgainMap S last).app L z))) :
    squeezeFold ((squeezeAgainMap S last).app L z : LabelledSimplex (r := 0)
        (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len)
      C.toProfile C.isFold C.isSmooth hn w ∈ Z.obj L := by
  refine hZ.mem_of_points ?_
    (squeezeFold_mem_birthPart hB _ (hasBirthForm_squeezeAgainMap S last hform z) hn C w)
    fun G y s ↦ isPoint_cutDown_iff _ _ _ _
      (fun _ _ ↦ C.isFold.mem_boxFamily_of_isPoint C.isSmooth hn w) y s
  rw [← S.toSimplex_choose z, squeezeAgainMap, trimmedInnerMap_app]
  exact hZ.innerCut_mem hB hn _ _

/-- **The squeeze again.** -/
def squeezeAgainStage : S.Stage :=
  foldSqueezeStage S (squeezeAgainMap S last) (nonempty_foldStar_squeezeAgainMap hZ S hn last hform)
    hn (squeezeFold_squeezeAgainMap_mem hB hZ S hn last hform)

/-- **Its values are the squeezed families.** -/
theorem toSimplex_squeezeAgainStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L)
    (C : FoldStar (LabelledSimplex.toPBordSimplex
      ((squeezeAgainMap S last).app L (S.toSimplex D)))) :
    (S.toSimplex ((squeezeAgainStage hB hZ S hn last hform).deform w D)).1 =
      squeezeFold ((squeezeAgainMap S last).app L (S.toSimplex D) : LabelledSimplex (r := 0)
          (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len)
        C.toProfile C.isFold C.isSmooth hn w :=
  toSimplex_foldSqueezeStage S _
    (nonempty_foldStar_squeezeAgainMap hZ S hn last hform) hn
    (squeezeFold_squeezeAgainMap_mem hB hZ S hn last hform) w D C

/-- It starts where the inner intervals end. -/
theorem toSimplex_squeezeAgainStage_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    S.toSimplex ((squeezeAgainStage hB hZ S hn last hform).deform (fun _ ↦ 0) D) =
      S.toSimplex ((innerAgainStage hB hZ S hn last).deform (fun _ ↦ 1) D) :=
  Subtype.ext ((toSimplex_foldSqueezeStage_zero S _
      (nonempty_foldStar_squeezeAgainMap hZ S hn last hform) hn
      (squeezeFold_squeezeAgainMap_mem hB hZ S hn last hform) D).trans
    ((trimmedInnerMap_app S last D).trans
      (toSimplex_innerStage S (fun w z ↦ hZ.innerCut_mem hB hn w z) _ _).symm))

include hn hform in
/-- **The squeezed boxes give room** to the families before the squeeze. -/
theorem isAcrossRoom_squeezeAgainMap {L : SimplexCategoryᵒᵖ}
    (z : (Z : SSet).obj L)
    (C : FoldStar (LabelledSimplex.toPBordSimplex ((squeezeAgainMap S last).app L z))) :
    IsAcrossRoom p (LabelledSimplex.toPBordSimplex ((squeezeAgainMap S last).app L z))
      (foldIntervals C.toProfile C.isSmooth fun _ ↦ 1) :=
  isAcrossRoom_squeezed hn
    (hasMemberCharts_of_hasBirthForm _ (hasBirthForm_squeezeAgainMap S last hform z)) C

/-- **Its members keep the form.** -/
theorem hasBirthForm_squeezeAgainStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) (s : ExtSimplex L.unop.len) :
    HasBirthForm p Q (simplexMembers
      ((S.toSimplex ((squeezeAgainStage hB hZ S hn last hform).deform w D)).1 : LabelledSimplex
        (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) s) := by
  obtain ⟨C⟩ := nonempty_foldStar_squeezeAgainMap hZ S hn last hform (S.toSimplex D)
  rw [toSimplex_squeezeAgainStage hB hZ S hn last hform w D C]
  exact hasBirthForm_simplexMembers_cutDown _ _ _ _ s
    (hasBirthForm_squeezeAgainMap S last hform _ s)

end TangleGeneral.Higher

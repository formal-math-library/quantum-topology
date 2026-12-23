import Canon.TangleGeneral.Higher.Proofs.Birth.AlongMem
import Canon.TangleGeneral.Higher.Proofs.Birth.AxisBound
import Canon.TangleGeneral.Higher.Proofs.Birth.LegAxisMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegAcross
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegRows

/-!
# The bound along the axis through the new leg

Squeezing again, halving, narrowing and contracting across the axis keep the bound along the axes
of the members at the end of a deformation.  So the families which the new leg contracts along
the axis have the bound, and their contracted images the form of a birth.

## Main results

* `TangleGeneral.Higher.hasAxisBound_squeezeAgainMap`: squeezing again keeps the bound.
* `TangleGeneral.Higher.hasAxisBound_birthHalveStage`: **the start of the new leg has it.**
* `TangleGeneral.Higher.hasAxisBound_birthAcrossStage`: narrowing and contracting across keep it.
* `TangleGeneral.Higher.hasBirthFormNear_alongImage_birthAcrossStage`: the form after them.
* `TangleGeneral.Higher.hasBirthFormNear_alongImage_of_hasAxisBound`: **with it the images of the
  contraction along the axis have the form.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}

section Again

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex} (S : SimplexData (Z : SSet))
  (last : S.Stage) {L : SimplexCategoryᵒᵖ} {b : ℝ}

/-- **Squeezing again keeps the bound.** -/
theorem hasAxisBound_squeezeAgainMap {z : (Z : SSet).obj L} {s : ExtSimplex L.unop.len}
    (hb : HasAxisBound p Q ((S.toSimplex (last.deform (fun _ ↦ 1) (S.choose z))).1 :
      LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) L.unop.len) s b) :
    HasAxisBound p Q ((squeezeAgainMap S last).app L z : LabelledSimplex (r := 0)
      (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) s b := by
  rw [← S.toSimplex_choose z, squeezeAgainMap, trimmedInnerMap_app]
  exact hb.cutDown _ _ _

variable {B : Sub (markedTangles π (Mark k n))} (hZ : IsBirthSubpart π p Q B Z) (hn : 1 ≤ n)
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len),
    HasBirthForm p Q (simplexMembers ((S.toSimplex (last.deform (fun _ ↦ 1) D)).1 :
      LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) L.unop.len) s))
  (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    HasAcrossCuts p (LabelledSimplex.toPBordSimplex ((squeezeAgainMap S last).app L z))
      (acrossScale w) (acrossAgainIntervals hZ S hn last hform z))
  (hmiss : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    MissesVertical p ((squeezeAgainMap S last).app L z : LabelledSimplex (r := 0)
      (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len)
      (acrossScale w) (acrossAgainIntervals hZ S hn last hform z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    acrossImage (squeezeAgainMap S last) hn (acrossAgainIntervals hZ S hn last hform)
      (isAcrossRoom_acrossAgainIntervals hZ S hn last hform) hcut hmiss w z ∈ Z.obj L)

/-- **So does contracting across the axis after it.** -/
theorem hasAxisBound_acrossAgainStage (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    {s : ExtSimplex L.unop.len}
    (hb : HasAxisBound p Q ((S.toSimplex (last.deform (fun _ ↦ 1) D)).1 :
      LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) L.unop.len) s b) :
    HasAxisBound p Q
      ((S.toSimplex ((acrossAgainStage hZ S hn last hform hcut hmiss hmem).deform w D)).1 :
        LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len)
          L.unop.len) s b := by
  rw [acrossAgainStage, toSimplex_acrossStage S (squeezeAgainMap S last) hn _
    (acrossAgainIntervals_map hZ S hn last hform)
    (isAcrossRoom_acrossAgainIntervals hZ S hn last hform) hcut hmiss hmem]
  refine HasAxisBound.acrossFamily hn _ _ _ _ _ (hasAxisBound_squeezeAgainMap S last ?_)
  have he : S.toSimplex (last.deform (fun _ ↦ 1) (S.choose (S.toSimplex D))) =
      S.toSimplex (last.deform (fun _ ↦ 1) D) := last.congr _ (S.toSimplex_choose _)
  rwa [he]

end Again

section Along

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d)
  (hn : 1 ≤ n)
  (J : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L →
    ∀ i, IntSimplex (d.unop i).len L.unop.len)
  (ζ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hζ : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L), ContDiff ℝ ∞ (ζ z))
  (hroom : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsAlongRoom p (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z))
  (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    AlongCuts p (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z) (alongScale w))
  {ι : Type*} {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {j : ℕ}

/-- **With the bound the images of the contraction along the axis have the form.** -/
theorem hasBirthFormNear_alongImage_of_hasAxisBound
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) {L : SimplexCategoryᵒᵖ}
    (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L) {b : ExtSimplex L.unop.len → ℝ}
    (hb : ∀ s, HasAxisBound p (IsPairClass A j) (r.app L z : LabelledSimplex (r := 0) (e := k)
      (n := n + 1) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) s (b s))
    (s : ExtSimplex L.unop.len) :
    HasBirthFormNear p (IsPairClass A j)
      (simplexMembers (alongImage r (markTwistAction k n) hn J ζ hζ hroom hcut w z) s) :=
  hasBirthFormNear_alongImage r hn J ζ hζ hroom hcut w z hπ (fun t ↦
    ((hb t).exists_chart_hasAxisValueAt (ζ z t.1) (alongScale w t.1)).imp fun _ h ↦
      h.imp fun _ h ↦ h.imp fun _ h ↦ h.imp fun _ h ↦ h.imp id fun hg Y hY _ ↦ hg Y hY) s

end Along

section Leg

variable {ι : Type*} [Finite ι] {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {j : ℕ}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n) (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g j)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (T : SimplexData (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)

/-- The members of the first map on the new middle have charts with the data. -/
theorem exists_memberChart_birthNewMap {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L.unop.len) :
    ∃ dom φ F sh, IsBirthChart (l := 0) p (memberOverPoint (reachedFamily (birthNewMap h hn hπ
        (isOpenCondition_isPairClass g j) hB (SimplexData.self _)) z).M s) dom φ F sh ∧
      HasMemberAxisData p (IsPairClass g j) (simplexMembers (reachedFamily (birthNewMap h hn hπ
        (isOpenCondition_isPairClass g j) hB (SimplexData.self _)) z) s) dom φ F :=
  exists_memberChart_of_hasBirthForm _
    (hasBirthForm_birthFirstMap hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _) hn _ s)

/-- The bound of the new leg. -/
def birthAxisBound : NaturalFunction (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet :=
  legAxisBound (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _) (descends_birthNewMap h hn hBP hπ _ hB _ hall)

/-- The margins of the magnification for the bound. -/
def birthAxisMargins : SmoothMargins (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet ℝ :=
  legAxisMargins (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _) (descends_birthNewMap h hn hBP hπ _ hB _ hall)
    (isOpenCondition_isPairClass g j) (exists_memberChart_birthNewMap h hn hπ hB)

variable (flat : SmoothMargins (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet ℝ)
  (hflat : ∀ ⦃L⦄ (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
      IsUpperSet {Λ | flat.Allows z s Λ})
  (hle : ∀ ⦃L⦄ (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s Λ,
      flat.Allows z s Λ → (birthAxisMargins h hn hπ hB hBP hall).Allows z s Λ)

include hle in
/-- **Shrunk, squeezed again and halved the members have the bound.** -/
theorem hasAxisBound_birthHalveStage {L : SimplexCategoryᵒᵖ} (D : T.Data L)
    (s : ExtSimplex L.unop.len) :
    HasAxisBound p (IsPairClass g j)
      ((T.toSimplex ((birthHalveStage h hn hπ hB hBP hall T flat hflat).deform
        (fun _ ↦ 1) D)).1 : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
          (fun i ↦ (d.unop i).len) L.unop.len) s
      ((birthAxisBound h hn hπ hB hBP hall).value (T.toSimplex D) s) := by
  rw [birthHalveStage, SimplexData.Stage.toSimplex_after _ _ _ _ rfl, toSimplex_halveStage]
  unfold halvedTangle trimTangle
  refine HasAxisBound.cutDown ?_ _ _ _
  obtain ⟨C⟩ := nonempty_foldStar_squeezeAgainMap (isBirthSubpart_inf_newPart h hBP) T hn
    (birthShrinkStage h hn hπ hB hBP hall T flat hflat)
    (hasBirthForm_birthShrinkStage h hn hπ hB hBP hall T flat hflat) (T.toSimplex D)
  rw [toSimplex_squeezeAgainStage hB (isBirthSubpart_inf_newPart h hBP) T hn _
    (hasBirthForm_birthShrinkStage h hn hπ hB hBP hall T flat hflat) _ D C]
  unfold squeezeFold
  refine HasAxisBound.cutDown ?_ _ _ _
  refine hasAxisBound_squeezeAgainMap T _ ?_
  rw [birthShrinkStage, toSimplex_shrinkStage
    (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _)
    (descends_birthNewMap h hn hBP hπ _ hB _ hall) flat hflat (markTwistAction k n) T
    (fun w z ↦ shrinkImage_birthNewMap_mem h hn hBP hall hπ hB (SimplexData.self _) flat hflat w z),
    T.toSimplex_choose]
  exact hasAxisBound_shrinkImage _ _ hn _ _ (exists_memberChart_birthNewMap h hn hπ hB) flat hflat
    hle _ s

variable (last : T.Stage)
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (D : T.Data L) (s : ExtSimplex L.unop.len),
    HasBirthForm p (IsPairClass g j) (simplexMembers ((T.toSimplex (last.deform (fun _ ↦ 1) D)).1 :
      LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) L.unop.len) s))
  (C : NarrowChoice (stageEnd T last) p)

omit [Finite ι] in
/-- Narrowing keeps it. -/
theorem hasAxisBound_birthNarrowStage {L : SimplexCategoryᵒᵖ} {b : ℝ} (D : T.Data L)
    {s : ExtSimplex L.unop.len}
    (hb : HasAxisBound p (IsPairClass g j) ((T.toSimplex (last.deform (fun _ ↦ 1) D)).1 :
      LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) L.unop.len) s b) :
    HasAxisBound p (IsPairClass g j)
      ((T.toSimplex ((birthNarrowStage h hn hB hBP last hform C).deform (fun _ ↦ 1) D)).1 :
        LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
          (fun i ↦ (d.unop i).len) L.unop.len) s b := by
  rw [birthNarrowStage, toSimplex_narrowAgainStage T last hB hn inf_le_left
    (fun hz ↦ (isBirthSubpart_inf_newPart h hBP).mem_of_points hz) hform C]
  unfold NarrowChoice.image IsNarrowing.narrowed
  have hb' : HasAxisBound p (IsPairClass g j) (reachedFamily (stageEnd T last) (T.toSimplex D))
      s b := by
    rw [reachedFamily, stageEnd_app]
    exact hb
  exact hb'.cutDown _ _ _

variable
  (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    HasAcrossCuts p (LabelledSimplex.toPBordSimplex
        ((squeezeAgainMap T (birthNarrowStage h hn hB hBP last hform C)).app L z))
      (acrossScale w)
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn
        (birthNarrowStage h hn hB hBP last hform C)
        (hasBirthForm_birthNarrowStage h hn hB hBP last hform C) z))
  (hmiss : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    MissesVertical p ((squeezeAgainMap T (birthNarrowStage h hn hB hBP last hform C)).app L z :
        LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
          (fun i ↦ (d.unop i).len) L.unop.len)
      (acrossScale w)
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn
        (birthNarrowStage h hn hB hBP last hform C)
        (hasBirthForm_birthNarrowStage h hn hB hBP last hform C) z))

omit [Finite ι] in
/-- **Narrowing and contracting across the axis keep the bound.** -/
theorem hasAxisBound_birthAcrossStage {b : NaturalFunction (birthPart π p (IsPairClass g j) B
      IsStarMember d ⊓ newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet}
    (hb : ∀ {L : SimplexCategoryᵒᵖ} (D : T.Data L) (s : ExtSimplex L.unop.len),
      HasAxisBound p (IsPairClass g j) ((T.toSimplex (last.deform (fun _ ↦ 1) D)).1 :
        LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
          (fun i ↦ (d.unop i).len) L.unop.len) s (b.value (T.toSimplex D) s))
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : T.Data L)
    (s : ExtSimplex L.unop.len) :
    HasAxisBound p (IsPairClass g j)
      ((T.toSimplex ((birthAcrossStage h hn hπ hB hBP hall last hform C hcut hmiss).deform
        w D)).1 : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
          (fun i ↦ (d.unop i).len) L.unop.len) s (b.value (T.toSimplex D) s) := by
  exact hasAxisBound_acrossAgainStage T (birthNarrowStage h hn hB hBP last hform C)
    (isBirthSubpart_inf_newPart h hBP) hn (hasBirthForm_birthNarrowStage h hn hB hBP last hform C)
    hcut hmiss
    (fun w z ↦ acrossImage_birthSubpart_mem h hn hπ hB hBP hall
      (birthNarrowStage h hn hB hBP last hform C)
      (hasBirthForm_birthNarrowStage h hn hB hBP last hform C) hcut hmiss w z) w D
    (hasAxisBound_birthNarrowStage h hn hB hBP T last hform C D (hb D s))

variable (J : ∀ {L : SimplexCategoryᵒᵖ},
    (birthPart π p (IsPairClass g j) B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
      SSet.Subcomplex _).toSSet.obj L → ∀ i, IntSimplex (d.unop i).len L.unop.len)
  (ζ : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hζ : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L), ContDiff ℝ ∞ (ζ z))
  (hroom : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    IsAlongRoom p (LabelledSimplex.toPBordSimplex
      ((squeezeAgainMap T (birthAcrossStage h hn hπ hB hBP hall last hform C hcut hmiss)).app L z))
      (J z) (ζ z))
  (halong : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
      (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    AlongCuts p (LabelledSimplex.toPBordSimplex
      ((squeezeAgainMap T (birthAcrossStage h hn hπ hB hBP hall last hform C hcut hmiss)).app L z))
      (J z) (ζ z) (alongScale w))

omit [Finite ι] in
/-- **After narrowing and contracting across, the images of the contraction along the axis have
the form.** -/
theorem hasBirthFormNear_alongImage_birthAcrossStage
    {b : NaturalFunction (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet}
    (hb : ∀ {L : SimplexCategoryᵒᵖ} (D : T.Data L) (s : ExtSimplex L.unop.len),
      HasAxisBound p (IsPairClass g j) ((T.toSimplex (last.deform (fun _ ↦ 1) D)).1 :
        LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
          (fun i ↦ (d.unop i).len) L.unop.len) s (b.value (T.toSimplex D) s))
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) (s : ExtSimplex L.unop.len) :
    HasBirthFormNear p (IsPairClass g j) (simplexMembers
      (alongImage (squeezeAgainMap T (birthAcrossStage h hn hπ hB hBP hall last hform C hcut hmiss))
        (markTwistAction k n) hn J ζ hζ hroom halong w z) s) :=
  hasBirthFormNear_alongImage_of_hasAxisBound _ hn J ζ hζ hroom halong hπ w z
    (fun t ↦ hasAxisBound_squeezeAgainMap T _
      (hasAxisBound_birthAcrossStage h hn hπ hB hBP hall T last hform C hcut hmiss hb
        (fun _ ↦ 1) (T.choose z) t)) s

end Leg

end TangleGeneral.Higher

import Canon.TangleGeneral.Higher.Proofs.Birth.FrameReadings
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightMem
import Canon.TangleGeneral.Higher.Proofs.Birth.TopFrameProducer

/-!
# The straight move at the top axis stays in the new part at the births

The moved marks at the points of the inflections read the planes as the data do, so the graphs of
the magnified top frames with these labels are in the new part at the births at all times, where
the one at the time zero is, the profiles are straight folds with the critical values in one gap,
and the second derivatives over the magnification are allowed for the data.  The vector at the end
of the axis has a coordinate along it.

## Main results

* `TangleGeneral.Higher.IsTopFrameData.exists_hasMemberAxisData`: the data along the axes.
* `TangleGeneral.Higher.IsTopFrameData.frameGraph_mem_inf_newPart`: **the straight move stays.**
* `TangleGeneral.Higher.IsTopFrameData.endAxis_ne_zero`: the coordinate at the end.
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open CobordismLow.Sites (IsStraightFold spanFold)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.IsTopFrameData

variable {k j : ℕ} {ι : Type} [Fintype ι] {ax : Fin (k + (j + 1))}
  {A : ι → Matrix (Fin (k + (j + 1))) (Fin (k + (j + 1))) ℝ} {p : Fin (j + 1 + 1)}
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (j + 1 + 1))}
  (hax : (ax : ℕ) + 1 = k + (j + 1)) {a₀ : ι} (hA : A a₀ = 1)

include hax hA in
/-- **The vector at the end of the axis has a coordinate along it.** -/
theorem endAxis_ne_zero {l : ℕ} {K : Fin (k + (j + 1 + 1)) → ℕ}
    {σ : LabelledSimplex (r := 0) (e := k) (n := j + 1 + 1)
      (pathStart (markProj π (Mark k (j + 1)))) K l}
    {b : ExtSimplex l → Mark k (j + 1)} {D : ExtSimplex l → BirthPoint k (j + 1)}
    {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {μ : ExtSimplex l → ℝ}
    (h : IsTopFrameData ax A p σ b D g μ) (u : Fin (l + 1) → ℝ) :
    let F := topInflectionFrame ax A σ.toPBordSimplex D g μ
    F.lift u (dualRow (F.rows u) (Fin.last (j + 1))) ax ≠ 0 := by
  intro F
  have e : F.lift u = F.lift (simplexPoint u).1 := by
    simp [F, topInflectionFrame, StraightFrame.magnify, topBirthFrame, StraightFrame.withChoices,
      simplexPoint_val]
  have e' : F.rows u = F.rows (simplexPoint u).1 := by
    simp [F, topInflectionFrame, StraightFrame.magnify, topBirthFrame, StraightFrame.withChoices,
      simplexPoint_val]
  have hpos := ((h.isStraightFrame.straightPath_mem 1 (simplexPoint u).1).1 a₀).2.1
  rw [straightPathAxis, pieceClock_one (by norm_num), sub_self, zero_smul, zero_add, one_smul,
    h.slope_lift hA (simplexPoint u) (Fin.last (j + 1)) ax (by simp) (by simp; omega)]
    at hpos
  rw [e, e']
  exact hpos.ne'

include hA in
/-- **The data along the axes of the graphs** with the moved marks at the points of the inflections,
where the second derivatives over the magnification are allowed for the data. -/
theorem exists_hasMemberAxisData {l : ℕ} {K : Fin (k + (j + 1 + 1)) → ℕ}
    {σ : LabelledSimplex (r := 0) (e := k) (n := j + 1 + 1)
      (pathStart (markProj π (Mark k (j + 1)))) K l}
    {b : C(ExtSimplex l, Mark k (j + 1))} {D : ExtSimplex l → BirthPoint k (j + 1)}
    {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {μ : ExtSimplex l → ℝ}
    (h : IsTopFrameData ax A p σ b D g μ) (hp : (p : ℕ) = j + 1)
    {kk : Fin (k + (j + 1 + 1)) → ℕ} {J : ∀ a, IntSimplex (kk a) l} {w : Fin (l + 1) → ℝ}
    (hJ : IsPlanePlaced (topInflectionFrame ax A σ.toPBordSimplex D g μ).centre
      (topInflectionFrame ax A σ.toPBordSimplex D g μ).plane
      ((topInflectionFrame ax A σ.toPBordSimplex D g μ).timedHeight ax w) J)
    (s : ExtSimplex l)
    (hbd :
      let F := topInflectionFrame ax A σ.toPBordSimplex D g μ
      ∀ Y, (F.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1, s) ∈ boxFamily J →
        ∀ c ∈ uIcc 0
          (deriv (deriv fun X ↦ F.profileAt (StraightFrame.moveTime w s.1) X s.1) Y),
          (s, c / μ s) ∈ (topBirthFrame ax D (topBirthSlopeAt ax D A) F.centre g).boundSet ax A
            (fun t ↦ (D t).covectorRead ax le_rfl) fun t ↦ (D t).mark.2.2) :
    let ν := frameGraph h.isStraightFrame hJ (markTwistAction k (j + 1))
      (moveSource b (fun _ ↦ 1) σ)
      (inflectionSource (Nat.le_add_left 1 j) h.hasMemberCharts h.exists_inflection)
      (inflectionSource_mem (Nat.le_add_left 1 j) h.hasMemberCharts h.exists_inflection)
      (h.isSource hax)
    ∃ dom φ G sh, IsBirthChart (l := 0) p (memberOverPoint ν.M s) dom φ G sh ∧
      HasMemberAxisData p (IsPairClass A p) (simplexMembers ν s) dom φ G := by
  intro ν
  rw [hp]
  set F := topBirthFrame ax D (topBirthSlopeAt ax D A)
    (topInflectionFrame ax A σ.toPBordSimplex D g μ).centre g with hFdef
  have hF : IsStraightFrame (topBirthSlopeAt ax D A) F :=
    h.isStraightFrame_birth h.isStraightFrame.contDiff_centre
  have hpl : ∀ x, F.plane s.1 x = (D s).plane *ᵥ x := fun x ↦
    topInflectionFrame_plane ax A σ.toPBordSimplex D g μ s x
  have hrd : F.read s.1 = orthoRead ((D s).product ax le_rfl) :=
    congrArg (fun t ↦ orthoRead ((D t).product ax le_rfl)) (simplexPoint_val s)
  refine hF.exists_hasMemberAxisData_frameGraph h.isStraightFrame hp (Nat.succ_pos j) hax a₀
    (fun a r ha hr x ↦ h.slope_lift hA s a r ha hr x) (h.magnification_pos s) rfl rfl rfl ?_ hJ
    _ _ _ (a := deriv (fun Y ↦ foldValue σ.toPBordSimplex (Y, s))
      (foldInflection σ.toPBordSimplex s))
    (fun v ↦ h.toIsInflectionData.source_lift (Nat.le_add_left 1 j) hax hpl v)
    (fun x x' hx hx' ↦ ?_) (fun c x hx ↦ ?_) ?_ hbd
  · rw [show topInflectionFrame ax A σ.toPBordSimplex D g μ = F.magnify (μ ∘ simplexPoint) from rfl,
      StraightFrame.formAt_magnify, Function.comp_apply, simplexPoint_val]
  · rw [hpl] at hx hx'
    rw [value_moveSource_one, hrd]
    exact h.toIsInflectionData.product_read (h.isTopAllowed s).posDef hx hx'
  · rw [hpl] at hx
    rw [value_moveSource_one, hrd]
    exact h.toIsInflectionData.covector_read (h.isTopAllowed s).posDef c hx
  · rw [value_moveSource_one, h.weight_eq]

variable {B : Sub (markedTangles π (Mark k (j + 1)))}
  {d : (Fin (k + (j + 1 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {P : ∀ {K : (Fin (k + (j + 1 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (j + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (j + 1) ((p : ℕ) + 1))).IsCentreCondition P}
  (hs : IsCentredStep (newMarking π (filtrationCondition k (j + 1) ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k (j + 1) ((p : ℕ) + 1)) hP))
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (j + 1))).obj d).obj L), B.Mem z → P z)
  {σ : LabelledSimplex (r := 0) (e := k) (n := j + 1 + 1)
    (pathStart (markProj π (Mark k (j + 1)))) (fun i ↦ (d.unop i).len) L.unop.len}
  {b : C(ExtSimplex L.unop.len, Mark k (j + 1))}
  {D : ExtSimplex L.unop.len → BirthPoint k (j + 1)}
  {g : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ} {μ : ExtSimplex L.unop.len → ℝ}
  (h : IsTopFrameData ax A p σ b D g μ)

include hBP hA in
/-- **The straight move stays in the new part at the births**, with the moved marks at the points of
the inflections. -/
theorem frameGraph_mem_inf_newPart
    (hle : memberwiseSub (HasBirthFormNear p (IsPairClass A p))
      (fun g _ h ↦ h.restrict g) ≤ B)
    (hall : B ≤ markedSub (filtrationCondition k (j + 1) ((p : ℕ) + 2)) π)
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (j + 1 + 1)) (hp : (p : ℕ) = j + 1)
    {w : Fin (L.unop.len + 1) → ℝ} {J : ∀ a, IntSimplex (d.unop a).len L.unop.len}
    (hJ : IsPlanePlaced (topInflectionFrame ax A σ.toPBordSimplex D g μ).centre
      (topInflectionFrame ax A σ.toPBordSimplex D g μ).plane
      ((topInflectionFrame ax A σ.toPBordSimplex D g μ).timedHeight ax w) J)
    (hJ₀ : IsPlanePlaced (topInflectionFrame ax A σ.toPBordSimplex D g μ).centre
      (topInflectionFrame ax A σ.toPBordSimplex D g μ).plane
      ((topInflectionFrame ax A σ.toPBordSimplex D g μ).timedHeight ax fun _ ↦ 0) J)
    (hzero : frameGraph h.isStraightFrame hJ₀ (markTwistAction k (j + 1))
        (moveSource b (fun _ ↦ 1) σ)
        (inflectionSource (Nat.le_add_left 1 j) h.hasMemberCharts h.exists_inflection)
        (inflectionSource_mem (Nat.le_add_left 1 j) h.hasMemberCharts h.exists_inflection)
        (h.isSource hax) ∈
      (birthPart π p (IsPairClass A p) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k (j + 1))).obj d).Subcomplex).obj L)
    {t t' : C(ExtSimplex L.unop.len, ℝ)} {g₁ g₂ : ExtSimplex L.unop.len → ℝ}
    (hμ : IsStraightFold (lastTwoIntervals J) (fun z ↦ g (z.1, z.2.1)) t t')
    (hν : IsStraightFold (lastTwoIntervals J)
      (fun z ↦ (topInflectionFrame ax A σ.toPBordSimplex D g μ).model (z.1, z.2.1)) t t')
    (hgap : ∀ u j, (lastTwoIntervals J).hi 1 j u ≤ g₁ u ∨ g₂ u ≤ (lastTwoIntervals J).lo 1 j u)
    (hwin : ∀ u, (lastTwoIntervals J).lo 1 0 u ≤ g₁ u ∧
      g₂ u ≤ (lastTwoIntervals J).hi 1 (Fin.last _) u)
    (hv : ∀ u : ExtSimplex L.unop.len, ∀ Y, deriv (fun x ↦ g (x, u.1)) Y = 0 →
      g (Y, u.1) ∈ Ioo (g₁ u) (g₂ u))
    (hv' : ∀ u : ExtSimplex L.unop.len, ∀ Y,
      deriv (fun x ↦ (topInflectionFrame ax A σ.toPBordSimplex D g μ).model (x, u.1)) Y = 0 →
      (topInflectionFrame ax A σ.toPBordSimplex D g μ).model (Y, u.1) ∈ Ioo (g₁ u) (g₂ u))
    (hin : ∀ u : ExtSimplex L.unop.len, ∀ Y ∈ spanFold (lastTwoIntervals J)
        (fun z ↦ (topInflectionFrame ax A σ.toPBordSimplex D g μ).profileAt
          (StraightFrame.moveTime w z.2.1) z.1 z.2.1) u,
      ((topInflectionFrame ax A σ.toPBordSimplex D g μ).axisPoint ax
        (StraightFrame.moveTime w u.1) Y u.1, u) ∈ boxFamily J)
    (hbd : ∀ u Y, ((topInflectionFrame ax A σ.toPBordSimplex D g μ).axisPoint ax
        (StraightFrame.moveTime w u.1) Y u.1, u) ∈ boxFamily J →
      ∀ c ∈ uIcc 0 (deriv (deriv fun X ↦ (topInflectionFrame ax A σ.toPBordSimplex D g μ).profileAt
          (StraightFrame.moveTime w u.1) X u.1) Y),
        (u, c / μ u) ∈ (topBirthFrame ax D (topBirthSlopeAt ax D A)
          (topInflectionFrame ax A σ.toPBordSimplex D g μ).centre g).boundSet ax A
            (fun s ↦ (D s).covectorRead ax le_rfl) fun s ↦ (D s).mark.2.2) :
    frameGraph h.isStraightFrame hJ (markTwistAction k (j + 1)) (moveSource b (fun _ ↦ 1) σ)
        (inflectionSource (Nat.le_add_left 1 j) h.hasMemberCharts h.exists_inflection)
        (inflectionSource_mem (Nat.le_add_left 1 j) h.hasMemberCharts h.exists_inflection)
        (h.isSource hax) ∈
      (birthPart π p (IsPairClass A p) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k (j + 1))).obj d).Subcomplex).obj L := by
  refine h.isStraightFrame.frameGraph_mem_inf_newPart hs hBP hle hall hπ (Nat.succ_pos j) hp hax a₀
    (fun u a r ha hr x ↦ h.slope_lift hA u a r ha hr x) hJ hJ₀ _ _ _ hzero hμ hν hgap hwin hv hv'
    (fun u ↦ ?_) hin fun u ↦ exists_hasMemberAxisData hax hA h hp hJ u (hbd u)
  obtain ⟨x₀, hx, hd⟩ := h.inflected u.1
  exact ⟨_, h.isStraightFrame.endSlope_neg rfl ⟨x₀, hd⟩⟩

end TangleGeneral.Higher.IsTopFrameData

import Canon.TangleGeneral.Higher.Proofs.Birth.FrameProducer
import Canon.TangleGeneral.Higher.Proofs.Birth.GraphAxisData
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightMem

/-!
# The graphs of frames at inflections along their axes

The moved marks at the points of the inflections read the lifts of the planes along the slopes of
the values as the data do, so the graphs of the magnified frames with these labels stay in the new
part at the births where second derivatives, over the magnification, are allowed for the data.
The vector at the end of the axis has a coordinate along it, as the slope of the unit matrix reads
it.

## Main results

* `TangleGeneral.Higher.IsInflectionData.source_lift`, `product_read`, `covector_read`: the
  readings of the marks at the inflections.
* `TangleGeneral.Higher.IsFrameData.exists_hasMemberAxisData`: the data along the axes.
* `TangleGeneral.Higher.IsFrameData.frameGraph_mem_inf_newPart`: **the part is kept.**
* `TangleGeneral.Higher.IsFrameData.endAxis_ne_zero`: the coordinate at the end.
-/

open Matrix Set HigherBord HigherTangle
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open CobordismLow.Sites (IsStraightFold spanFold)
open CategoryTheory Opposite
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

namespace IsInflectionData

variable {k n i l : ℕ} {ax : Fin (k + n)} {hi : i + 1 ≤ n} {p : Fin (n + 1)}
  {K : Fin (k + (n + 1)) → ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
  {b : ExtSimplex l → Mark k n} {D : ExtSimplex l → BirthPoint k n}
  {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {μ : ExtSimplex l → ℝ}
  (h : IsInflectionData ax p σ b D g μ) {s : ExtSimplex l}
include h

/-- **The planes of the labels at the inflections** are the lifts of those of the data along the
slope of the values. -/
theorem source_lift (hn : 1 ≤ n) (hax : (ax : ℕ) + 1 = k + n)
    {P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} (hP : ∀ y, P y = (D s).plane *ᵥ y)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) :
    (pathStart (markProj π (Mark k n)) (σ.label ⟨(euclid 0 _ ((0 : Fin 0 → ℝ),
        foldPoint σ.toPBordSimplex (foldInflection σ.toPBordSimplex s, s)), s),
          euclid_foldPoint_mem h.inflection_mem s⟩)).1 v = 0 ↔
      ∃ x, P x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax
        (deriv (fun Y ↦ foldValue σ.toPBordSimplex (Y, s)) (foldInflection σ.toPBordSimplex s))
          *ᵥ x) = v := by
  rw [show P = memberAxisPlane p (memberOverPoint σ.M s) (foldInflection σ.toPBordSimplex s) from
    ContinuousLinearMap.ext fun y ↦ (hP y).trans (h.plane_eq s y)]
  exact pathStart_foldPoint_eq_zero_iff hn h.hasMemberCharts hax
    (ζ := fun t ↦ foldInflection σ.toPBordSimplex t) h.inflection_mem s v

/-- **The marks read the lifts by the coordinates** of the data. -/
theorem product_read (hpos : ((D s).product ax hi).PosDef) {x x' : Fin (k + n) → ℝ}
    (hx : (D s).plane *ᵥ x = x) (hx' : (D s).plane *ᵥ x' = x') :
    let a := deriv (fun Y ↦ foldValue σ.toPBordSimplex (Y, s)) (foldInflection σ.toPBordSimplex s)
    weightedDot (b s).2.1 (slopeLift ax a *ᵥ x) (slopeLift ax a *ᵥ x') =
      orthoRead ((D s).product ax hi) x ⬝ᵥ orthoRead ((D s).product ax hi) x' := by
  intro a
  rw [h.product_eq s x x' hx hx', slopeLift_mulVec, slopeLift_mulVec]
  exact weightedDot_slopeVelocity hpos (planeMap_mulVec_of_plane hx)
    (planeMap_mulVec_of_plane hx')

/-- **So do their covectors.** -/
theorem covector_read (hpos : ((D s).product ax hi).PosDef) (c : Fin (n + 1))
    {x : Fin (k + n) → ℝ} (hx : (D s).plane *ᵥ x = x) :
    (b s).1 c ⬝ᵥ (slopeLift ax (deriv (fun Y ↦ foldValue σ.toPBordSimplex (Y, s))
        (foldInflection σ.toPBordSimplex s)) *ᵥ x) =
      (D s).covectorRead ax hi c ⬝ᵥ orthoRead ((D s).product ax hi) x := by
  rw [h.covector_eq s c x hx, slopeLift_mulVec]
  exact (covectorRead_dotProduct hpos c (planeMap_mulVec_of_plane hx)).symm

end IsInflectionData

namespace IsFrameData

variable {k n i l : ℕ} {ι : Type} [Fintype ι] {ax : Fin (k + n)} {hi : i + 1 ≤ n}
  {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {p : Fin (n + 1)}
  {K : Fin (k + (n + 1)) → ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
  {b : C(ExtSimplex l, Mark k n)} {D : ExtSimplex l → BirthPoint k n}
  {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {μ : ExtSimplex l → ℝ}
  (h : IsFrameData ax hi A p σ b D g μ) (hn : 1 ≤ n) (hax : (ax : ℕ) + 1 = k + n)
include h hn hax

/-- **The vector at the end of the axis has a coordinate along it.** -/
theorem endAxis_ne_zero {a₀ : ι} (hA : A a₀ = 1) (u : Fin (l + 1) → ℝ) :
    let F := inflectionFrame ax hi A σ.toPBordSimplex D g μ
    F.lift u (dualRow (F.rows u) (Fin.last i)) ax ≠ 0 := by
  intro F
  have e : F.lift u = F.lift (simplexPoint u).1 := by
    simp [F, inflectionFrame, StraightFrame.magnify, birthFrame, StraightFrame.withChoices,
      simplexPoint_val]
  have e' : F.rows u = F.rows (simplexPoint u).1 := by
    simp [F, inflectionFrame, StraightFrame.magnify, birthFrame, StraightFrame.withChoices,
      simplexPoint_val]
  have hpos := (((h.isStraightFrame hn).straightPath_mem 1 (simplexPoint u).1).1 a₀).2.1
  rw [straightPathAxis, pieceClock_one (by norm_num), sub_self, zero_smul, zero_add, one_smul,
    h.slope_lift hA (simplexPoint u) (Fin.last i) ax (by simp; omega)] at hpos
  rw [e, e']
  exact hpos.ne'

/-- **The data along the axes of the graphs** with the moved marks at the points of the inflections,
where the second derivatives over the magnification are allowed for the data. -/
theorem exists_hasMemberAxisData {a₀ : ι} (hA : A a₀ = 1) (hp : (p : ℕ) = i)
    {kk : Fin (k + (n + 1)) → ℕ}
    {J : ∀ a, IntSimplex (kk a) l} {w : Fin (l + 1) → ℝ}
    (hJ : IsPlanePlaced (inflectionFrame ax hi A σ.toPBordSimplex D g μ).centre
      (inflectionFrame ax hi A σ.toPBordSimplex D g μ).plane
      ((inflectionFrame ax hi A σ.toPBordSimplex D g μ).timedHeight ax w) J)
    (s : ExtSimplex l)
    (hbd :
      let F := inflectionFrame ax hi A σ.toPBordSimplex D g μ
      ∀ Y, (F.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1, s) ∈ boxFamily J →
        ∀ c ∈ uIcc 0
          (deriv (deriv fun X ↦ F.profileAt (StraightFrame.moveTime w s.1) X s.1) Y),
          (s, c / μ s) ∈ (birthFrame ax hi D (birthSlopeAt ax hi D A) F.centre g).boundSet ax A
            (fun t ↦ (D t).covectorRead ax hi) fun t ↦ (D t).mark.2.2) :
    let ν := frameGraph (h.isStraightFrame hn) hJ (markTwistAction k n)
      (moveSource b (fun _ ↦ 1) σ) (inflectionSource hn h.hasMemberCharts h.exists_inflection)
      (inflectionSource_mem hn h.hasMemberCharts h.exists_inflection) (h.isSource hn hax)
    ∃ dom φ G sh, IsBirthChart (l := 0) p (memberOverPoint ν.M s) dom φ G sh ∧
      HasMemberAxisData p (IsPairClass A i) (simplexMembers ν s) dom φ G := by
  intro ν
  set F := birthFrame ax hi D (birthSlopeAt ax hi D A)
    (inflectionFrame ax hi A σ.toPBordSimplex D g μ).centre g with hFdef
  have hF : IsStraightFrame (birthSlopeAt ax hi D A) F :=
    h.isStraightFrame_birth (h.isStraightFrame hn).contDiff_centre
  have hpl : ∀ x, F.plane s.1 x = (D s).plane *ᵥ x := fun x ↦
    inflectionFrame_plane ax hi A σ.toPBordSimplex D g μ s x
  have hrd : F.read s.1 = orthoRead ((D s).product ax hi) :=
    congrArg (fun t ↦ orthoRead ((D t).product ax hi)) (simplexPoint_val s)
  refine hF.exists_hasMemberAxisData_frameGraph (h.isStraightFrame hn) hp hn hax a₀
    (fun a r _ hr x ↦ h.slope_lift hA s a r hr x) (h.magnification_pos s) rfl rfl rfl ?_ hJ _ _ _
    (a := deriv (fun Y ↦ foldValue σ.toPBordSimplex (Y, s)) (foldInflection σ.toPBordSimplex s))
    (fun v ↦ h.toIsInflectionData.source_lift hn hax hpl v) (fun x x' hx hx' ↦ ?_)
    (fun c x hx ↦ ?_) ?_ hbd
  · rw [show inflectionFrame ax hi A σ.toPBordSimplex D g μ = F.magnify (μ ∘ simplexPoint) from rfl,
      StraightFrame.formAt_magnify, Function.comp_apply, simplexPoint_val]
  · rw [hpl] at hx hx'
    rw [value_moveSource_one, hrd]
    exact h.toIsInflectionData.product_read (h.isAllowed s).posDef hx hx'
  · rw [hpl] at hx
    rw [value_moveSource_one, hrd]
    exact h.toIsInflectionData.covector_read (h.isAllowed s).posDef c hx
  · rw [value_moveSource_one, h.weight_eq]

end IsFrameData

namespace IsFrameData

variable {k n i : ℕ} {ι : Type} [Fintype ι] {ax : Fin (k + n)} {hi : i + 1 ≤ n}
  {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {p : Fin (n + 1)}
  {K : Fin (k + (n + 1)) → ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {L : SimplexCategoryᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (hs : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K
    L.unop.len}
  {b : C(ExtSimplex L.unop.len, Mark k n)} {D : ExtSimplex L.unop.len → BirthPoint k n}
  {g : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ} {μ : ExtSimplex L.unop.len → ℝ}

include hBP in
/-- **The graphs at all times stay in the new part at the births** where the one at the time zero
is, the profiles at both ends are straight folds with critical values in one gap, the axis over
them is in the box and, where their straight lines take values between the last levels, second
derivatives over the magnification are allowed for the data. -/
theorem frameGraph_mem_inf_newPart (h : IsFrameData ax hi A p σ b D g μ) (hn : 1 ≤ n)
    (hax : (ax : ℕ) + 1 = k + n) {a₀ : ι} (hA : A a₀ = 1) (hp : (p : ℕ) = i)
    (hle : memberwiseSub (HasBirthFormNear p (IsPairClass A i)) (fun g _ h ↦ h.restrict g) ≤ B)
    (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    {J : ∀ a, IntSimplex (d.unop a).len L.unop.len} {w : Fin (L.unop.len + 1) → ℝ} :
    let F := inflectionFrame ax hi A σ.toPBordSimplex D g μ
    ∀ (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax w) J)
      (hJ₀ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J),
    frameGraph (h.isStraightFrame hn) hJ₀ (markTwistAction k n) (moveSource b (fun _ ↦ 1) σ)
        (inflectionSource hn h.hasMemberCharts h.exists_inflection)
        (inflectionSource_mem hn h.hasMemberCharts h.exists_inflection) (h.isSource hn hax) ∈
      (birthPart π p (IsPairClass A i) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L →
    ∀ {t t' : C(ExtSimplex L.unop.len, ℝ)} {g₁ g₂ : ExtSimplex L.unop.len → ℝ},
    IsStraightFold (lastTwoIntervals J) (fun z ↦ g (z.1, z.2.1)) t t' →
    IsStraightFold (lastTwoIntervals J) (fun z ↦ modelProfile g (z.1, z.2.1)) t t' →
    (∀ u j, (lastTwoIntervals J).hi 1 j u ≤ g₁ u ∨ g₂ u ≤ (lastTwoIntervals J).lo 1 j u) →
    (∀ u, (lastTwoIntervals J).lo 1 0 u ≤ g₁ u ∧
      g₂ u ≤ (lastTwoIntervals J).hi 1 (Fin.last _) u) →
    (∀ u : ExtSimplex L.unop.len, ∀ Y, deriv (fun x ↦ g (x, u.1)) Y = 0 →
      g (Y, u.1) ∈ Ioo (g₁ u) (g₂ u)) →
    (∀ u : ExtSimplex L.unop.len, ∀ Y, deriv (fun x ↦ modelProfile g (x, u.1)) Y = 0 →
      modelProfile g (Y, u.1) ∈ Ioo (g₁ u) (g₂ u)) →
    (∀ u : ExtSimplex L.unop.len, ∀ Y ∈ spanFold (lastTwoIntervals J)
        (fun z ↦ F.profileAt (StraightFrame.moveTime w z.2.1) z.1 z.2.1) u,
      (F.axisPoint ax (StraightFrame.moveTime w u.1) Y u.1, u) ∈ boxFamily J) →
    (∀ (u : ExtSimplex L.unop.len), ∀ t ∈ Icc (0 : ℝ) 1, ∀ Y,
      (1 - t) * g (Y, u.1) + t * modelProfile g (Y, u.1) ∈
          Ioo ((J (Fin.last (k + n))).a 0 u) ((J (Fin.last (k + n))).b (Fin.last _) u) →
      ∀ c ∈ uIcc 0 (deriv (deriv fun x ↦ (1 - t) * g (x, u.1) + t * modelProfile g (x, u.1)) Y),
        (u, c / μ u) ∈ (birthFrame ax hi D (birthSlopeAt ax hi D A) F.centre g).boundSet ax A
          (fun s ↦ (D s).covectorRead ax hi) fun s ↦ (D s).mark.2.2) →
    frameGraph (h.isStraightFrame hn) hJ (markTwistAction k n) (moveSource b (fun _ ↦ 1) σ)
        (inflectionSource hn h.hasMemberCharts h.exists_inflection)
        (inflectionSource_mem hn h.hasMemberCharts h.exists_inflection) (h.isSource hn hax) ∈
      (birthPart π p (IsPairClass A i) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L := by
  intro F hJ hJ₀ hzero t t' g₁ g₂ hμ hν hgap hwin hv hv' hin hbound
  refine (h.isStraightFrame hn).frameGraph_mem_inf_newPart hs hBP hle hall hπ hn hp hax a₀
    (fun u a r _ hr x ↦ h.slope_lift hA u a r hr x) hJ hJ₀ _ _ _ hzero hμ hν hgap hwin hv hv'
    (fun u ↦ ?_) hin fun u ↦ h.exists_hasMemberAxisData hn hax hA hp hJ u fun Y hY c hc ↦ ?_
  · refine ⟨F.endInflection u.1, ?_⟩
    obtain ⟨hneg, hcubic⟩ := h.endNumbers_spec hn u.1
    rw [funext hcubic, deriv_inflectionCubic]
    simpa [F] using hneg
  · have hlast := hY (Fin.last (k + n))
    simp only [StraightFrame.axisPoint] at hlast
    erw [Fin.snoc_last] at hlast
    exact hbound u _ (pieceClock_mem 2 _) Y hlast c hc

end IsFrameData

end TangleGeneral.Higher

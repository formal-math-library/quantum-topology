import Canon.TangleGeneral.Higher.Proofs.Birth.DescentKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.FrameWalls
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.OutReach
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WalledIn
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.ZoomBeyond

/-!
# The straight move over the walls of natural starts

Over the walls of a natural straight start, with the radius above the bound of the profile at the
end, the members of the straight move are between walls at all times.  So both profiles are
straight folds between the walls of the axis with critical values in one gap of the intervals of
the last time and the axis over their spans is in the box.  On the way out to the walls the graphs
stay in the new part at the births where their charts have the data.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.axisPoint_mem_of_walled`: **the axis between walls.**
* `TangleGeneral.Higher.StraightStarts.exists_isStraightFold_walls`: **the folds over the walls.**
* `TangleGeneral.Higher.StraightStarts.axisPoint_mem_walls`: **the axis over the walls.**
* `TangleGeneral.Higher.StraightStarts.frameGraph_wallsAt_mem`: **the way out keeps the part.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open CobordismLow.Sites (IsStraightFold spanFold)
open Canon.Bordism (IsSmoothAlongFibres)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i : ℕ}

/-- **Between walls with intervals on both sides the axis is in the box** over the span of the
profile. -/
theorem IsStraightFrame.axisPoint_mem_of_walled {l : ℕ} {ι : Type*} [Fintype ι]
    {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    {F : StraightFrame k n i l} (h : IsStraightFrame R F) {ax : Fin (k + n)}
    (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n) {a₀ : ι}
    (hR : ∀ (s : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
    (hRc : ∀ a b, Continuous fun s : ExtSimplex l ↦ R s.1 a₀ a b) {p : Fin (n + 1)}
    {K : Fin (k + (n + 1)) → ℕ} {J : ∀ a, IntSimplex (K a) l} {side : ∀ a, Fin (K a + 1) → Bool}
    (hends : ∀ a, side a 0 = false ∧ side a (Fin.last _) = true) {τ : unitInterval}
    {s : ExtSimplex l}
    {B : WallBudget}
    (hB : IsWalled p side B ((h.saddlePath hax hn hR hRc).member (s, τ) (fun a b ↦ (J a).a b s)
      fun a b ↦ (J a).b b s)) {Y : ℝ}
    (hY : Y ∈ spanFold (lastTwoIntervals J) (fun z ↦ F.profileAt τ z.1 z.2.1) s) :
    (F.axisPoint ax τ Y s.1, s) ∈ boxFamily J := by
  have hY₀ : (J (axisDir k n)).a 0 s < Y ∧ Y < (J (axisDir k n)).b (Fin.last _) s := hY 0
  intro a
  induction a using Fin.lastCases with
  | last =>
    show _ < F.axisPoint ax τ Y s.1 (Fin.last (k + n)) ∧
      F.axisPoint ax τ Y s.1 (Fin.last (k + n)) < _
    rw [show F.axisPoint ax τ Y s.1 (Fin.last (k + n)) = F.profileAt τ Y s.1 by
      simp [StraightFrame.axisPoint]]
    exact hY 1
  | cast r =>
    by_cases hr : (r : ℕ) + 1 = k + n
    · obtain rfl : r = ax := Fin.ext (by omega)
      have hz := (h.lift_axis_pos hax hn hR (τ : ℝ) s).ne'
      show _ < F.axisPoint r τ Y s.1 r.castSucc ∧ F.axisPoint r τ Y s.1 r.castSucc < _
      rw [show F.axisPoint r τ Y s.1 r.castSucc = Y by simp [StraightFrame.axisPoint, hz],
        ← show axisDir k n = r.castSucc from Fin.ext (by simp [axisDir]; omega)]
      exact hY₀
    · have : (r : ℕ) < k + n := r.isLt
      obtain ⟨s₀, s₁⟩ := hB.axis_span ax hax
      have e : axisDir k n = ax.castSucc := Fin.ext (by simp [axisDir]; omega)
      have hb := hB.base_mem (fun a b ↦ (J a).lt b s) ((J _).a_mono 0 _ (Fin.zero_le _) s) hends
        (X := Y) ⟨s₀.trans (e ▸ hY₀.1.le), le_trans (e ▸ hY₀.2.le) s₁⟩ (r := r) (by omega)
      show _ < F.axisPoint ax τ Y s.1 r.castSucc ∧ F.axisPoint ax τ Y s.1 r.castSucc < _
      rwa [show F.axisPoint ax τ Y s.1 r.castSucc = ((h.saddlePath hax hn hR hRc).member (s, τ)
          (fun a b ↦ (J a).a b s) fun a b ↦ (J a).b b s).base Y r by
        simp only [BoxMember.base, SaddlePath.member, IsStraightFrame.saddlePath,
          ContinuousMap.coe_mk, StraightFrame.unitSpeed, StraightFrame.axisPoint,
          Fin.snoc_castSucc, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring]

namespace StraightStarts

section Walls

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {X : SSet.{0}} {ι : Type} [Fintype ι]
  {a₀ : ι} {R : ∀ {L}, (SimplexData.self X).Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (T : StraightStarts (SimplexData.self X) d a₀ R) (g f : NaturalFunction X) {ax : Fin (k + n)}
  (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n) {p : Fin (n + 1)} (hp : (p : ℕ) = i)
  {K : Fin (k + (n + 1)) → ℕ}
  {σ : ∀ {L}, X.obj L → PBordSimplex 0 (n + 1) (k + (n + 1)) K L.unop.len}
  {ζ : ∀ {L}, X.obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ}
  (hT : ∀ {L} (z : X.obj L), IsStraightStart p ax (σ z) (T.intervals z) (ζ z) (T.frame z))
include hT

/-- The walls have intervals on both sides. -/
theorem walls_ends {L : SimplexCategoryᵒᵖ} (z : X.obj L) (a : Fin (k + (n + 1))) :
    (T.walls g f hax hn hp z).side a 0 = false ∧
      (T.walls g f hax hn hp z).side a (Fin.last _) = true := by
  obtain ⟨hdown, hc, -, hs, hl⟩ := (hT z).spec (T.isStraightFrame z) hax hn (T.reads z) hp
  let s := ExtSimplex.vertex (l := L.unop.len) 0
  rcases eq_or_ne a (Fin.last (k + n)) with rfl | ha
  · obtain ⟨t₁, t₂, hμ⟩ := (hT z).fold
    have hw := mem_of_deriv_nonpos_straightFold hμ (hdown s).1
      (fun _ ↦ critical_mem_window_straightFold hμ (hdown s).1 (hc s ▸ (hT z).centre_mem s)
        (hdown s).2) (hdown s).2
    refine Avoids.sideOf_ends hl (hs.continuous _) (s := s) ?_
    rw [StraightFrame.startPoint, Fin.snoc_last]
    exact hw.2.2.1
  · exact Avoids.sideOf_ends (hs.avoids a ha) (hs.continuous a) (hs.mem a ha s)

variable (hg : ∀ {L} (z : X.obj L) s, (T.frame z).endReach (T.intervals z) s ≤ g.value z s)
include hg

/-- **Over the walls the members are between walls at all times.** -/
theorem exists_isWalled_walls {L : SimplexCategoryᵒᵖ} (z : X.obj L) (s : ExtSimplex L.unop.len)
    (τ : unitInterval) :
    let W := T.wallsAt g f hax hn hp (fun _ ↦ 1) z
    let M := ((T.isStraightFrame z).saddlePath hax hn (T.reads z) (T.continuous z)).member (s, τ)
      (fun a b ↦ (W a).a b s) fun a b ↦ (W a).b b s
    ∃ B, IsWalled p (T.walls g f hax hn hp z).side B M ∧
      IsWalledFold (T.walls g f hax hn hp z).side M := by
  intro W M
  obtain ⟨hdown, hc, -, hs, hl⟩ := (hT z).spec (T.isStraightFrame z) hax hn (T.reads z) hp
  obtain ⟨t₁, t₂, hμ⟩ := (hT z).fold
  obtain ⟨hN, hC, hfar⟩ := T.number_spec g hax hn hp f z
  have hspan : ∀ s : ExtSimplex L.unop.len, (T.frame z).centre s.1 ax ∈
      Ioo ((T.intervals z (axisDir k n)).a 0 s) ((T.intervals z (axisDir k n)).b (Fin.last _) s) :=
    fun s ↦ by rw [hc]; exact (hT z).centre_mem s
  choose g₁ g₂ hwin hgap hcrit using fun s ↦
    (T.frame z).exists_gap_startPoint hμ hdown hspan hl (hs.continuous _) s
  have hb := (T.frame z).beyond_walls hax hn hμ hdown hspan hC (hT z).model_eq
    fun s ↦ (hg z s).trans ((T.radius_spec g z).2 s).2.le
  obtain ⟨B, hB, -, -⟩ := (hfar s).1.isWalled_outPlaces hN (T.radius_spec g z).1
    (fun t ↦ (hfar t).2.1) (fun t ↦ (hfar t).2.2.1) hC
    ((T.isStraightFrame z).isSaddle_saddlePath hax hn (T.reads z) hp (T.continuous z)) τ
  exact ⟨B, hB, (T.isStraightFrame z).isWalledFold_out hax hn (T.reads z) (T.continuous z) hN
    (T.radius_spec g z).1 (fun t ↦ (hfar t).2.1) (fun t ↦ (hfar t).2.2.1) (g₁ := g₁) (g₂ := g₂)
    hgap hwin hcrit
    (fun s Y hY ↦ by
      rw [(hT z).model_eq] at hY ⊢
      exact modelProfile_critical_mem (hdown s).1 (hcrit s) hY)
    (fun s ↦ (hb s).1) (fun s ↦ (hb s).2) s τ⟩

/-- **The axis over the walls is in the box** at all times. -/
theorem axisPoint_mem_walls {L : SimplexCategoryᵒᵖ} (z : X.obj L)
    (w : Fin (L.unop.len + 1) → ℝ) (s : ExtSimplex L.unop.len) :
    let F := T.frame z
    let W := T.wallsAt g f hax hn hp (fun _ ↦ 1) z
    ∀ Y ∈ spanFold (lastTwoIntervals W)
        (fun q ↦ F.profileAt (StraightFrame.moveTime w q.2.1) q.1 q.2.1) s,
      (F.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1, s) ∈ boxFamily W := by
  intro F W Y hY
  obtain ⟨B, hB, -⟩ := T.exists_isWalled_walls g f hax hn hp hT hg z s
    ⟨StraightFrame.moveTime w s.1, by
      obtain ⟨e₁, e₂⟩ := acrossScale_mem w s.1
      exact ⟨sub_nonneg.2 e₂, sub_le_self _ e₁⟩⟩
  exact (T.isStraightFrame z).axisPoint_mem_of_walled hax hn (T.reads z) (T.continuous z)
    (T.walls_ends g f hax hn hp hT z) hB hY

/-- **Both profiles are straight folds over the walls** between their first times, with critical
values in one gap of the intervals of the last time. -/
theorem exists_isStraightFold_walls {L : SimplexCategoryᵒᵖ} (z : X.obj L) :
    let F := T.frame z
    let D := lastTwoIntervals (T.wallsAt g f hax hn hp (fun _ ↦ 1) z)
    ∃ (t t' : C(ExtSimplex L.unop.len, ℝ)) (g₁ g₂ : ExtSimplex L.unop.len → ℝ),
      IsStraightFold D (fun q ↦ F.profile (q.1, q.2.1)) t t' ∧
      IsStraightFold D (fun q ↦ F.model (q.1, q.2.1)) t t' ∧
      (∀ s j, D.hi 1 j s ≤ g₁ s ∨ g₂ s ≤ D.lo 1 j s) ∧
      (∀ s, D.lo 1 0 s ≤ g₁ s ∧ g₂ s ≤ D.hi 1 (Fin.last _) s) ∧
      (∀ s : ExtSimplex L.unop.len, ∀ Y, deriv (fun x ↦ F.profile (x, s.1)) Y = 0 →
        F.profile (Y, s.1) ∈ Ioo (g₁ s) (g₂ s)) ∧
      ∀ s : ExtSimplex L.unop.len, ∀ Y, deriv (fun x ↦ F.model (x, s.1)) Y = 0 →
        F.model (Y, s.1) ∈ Ioo (g₁ s) (g₂ s) := by
  intro F D
  obtain ⟨hdown, hc, -, hs, hl⟩ := (hT z).spec (T.isStraightFrame z) hax hn (T.reads z) hp
  obtain ⟨t₁, t₂, hμ⟩ := (hT z).fold
  obtain ⟨hN, hC, hfar⟩ := T.number_spec g hax hn hp f z
  have hspan : ∀ s : ExtSimplex L.unop.len, (T.frame z).centre s.1 ax ∈
      Ioo ((T.intervals z (axisDir k n)).a 0 s) ((T.intervals z (axisDir k n)).b (Fin.last _) s) :=
    fun s ↦ by rw [hc]; exact (hT z).centre_mem s
  choose g₁ g₂ hwin hgap hcrit using fun s ↦
    (T.frame z).exists_gap_startPoint hμ hdown hspan hl (hs.continuous _) s
  have hb := (T.frame z).beyond_walls hax hn hμ hdown hspan hC (hT z).model_eq
    fun s ↦ (hg z s).trans ((T.radius_spec g z).2 s).2.le
  have hmodel : ∀ (s : ExtSimplex L.unop.len) Y, deriv (fun x ↦ F.model (x, s.1)) Y = 0 →
      F.model (Y, s.1) ∈ Ioo (g₁ s) (g₂ s) := fun s Y hY ↦ by
    rw [(hT z).model_eq] at hY ⊢
    exact modelProfile_critical_mem (hdown s).1 (hcrit s) hY
  let M := (T.radius g).value ((SimplexData.self X).toSimplex z)
  have hne : axisDir k n ≠ Fin.last (k + n) := axisDir_ne_last hn
  have hfirst : ∀ j s, D.lo 0 j s = (if (T.walls g f hax hn hp z).side _ j then M s
        else -(M s + 1)) ∧
      D.hi 0 j s = (if (T.walls g f hax hn hp z).side _ j then M s + 1 else -M s) := fun j s ↦ by
    have h' : ¬((ax : ℕ) < k ∨ (ax : ℕ) + p + 1 < k + n) := by omega
    have hrad : ∀ N, outRadius p N M (axisDir k n) s = M s := fun N ↦ by
      rw [show axisDir k n = ax.castSucc from Fin.ext (by simp [axisDir]; omega)]
      simp [outRadius, outPiece, h', hax]
    obtain ⟨ea, eb⟩ := outIntervals_one_apply (p := p) (c := F.startPoint ax) (J := T.intervals z)
      hN (T.radius_spec g z).1 (fun t ↦ (hfar t).2.1) (fun t ↦ (hfar t).2.2.1) hne j s
    rw [hrad] at ea eb
    exact ⟨ea, eb⟩
  have hlast : ∀ j s, D.lo 1 j s = (T.intervals z (Fin.last (k + n))).a j s ∧
      D.hi 1 j s = (T.intervals z (Fin.last (k + n))).b j s := fun j s ↦ by
    change (T.wallsAt g f hax hn hp (fun _ ↦ 1) z (Fin.last (k + n))).a j s = _ ∧
      (T.wallsAt g f hax hn hp (fun _ ↦ 1) z (Fin.last (k + n))).b j s = _
    simp [StraightStarts.wallsAt, outIntervals]
  have hin : ∀ s, D.lo 0 0 s < -M s ∧ -M s < M s ∧ M s < D.hi 0 (Fin.last _) s := fun s ↦ by
    obtain ⟨e₀, e₁⟩ := T.walls_ends g f hax hn hp hT z (axisDir k n)
    rw [(hfirst 0 s).1, (hfirst (Fin.last _) s).2]
    erw [e₀, e₁]
    have := ((T.radius_spec g z).2 s).1
    have := (boxReach_spec (T.intervals z) (axisDir k n) s).1
    exact ⟨by simp, by linarith, by simp⟩
  have hside : ∀ s j, D.hi 0 j s ≤ -M s ∨ M s ≤ D.lo 0 j s := fun s j ↦ by
    rw [(hfirst j s).1, (hfirst j s).2]
    rcases Bool.eq_false_or_eq_true ((T.walls g f hax hn hp z).side (lastTwoDir k n 0) j) with e | e
      <;> simp [e]
  have hgap' : ∀ s j, D.hi 1 j s ≤ g₁ s ∨ g₂ s ≤ D.lo 1 j s := fun s j ↦ by
    rw [(hlast j s).1, (hlast j s).2]
    cases e : sideOf (F.startPoint ax (Fin.last (k + n))) (T.intervals z (Fin.last (k + n))) j
    · exact Or.inl ((hgap s j).2 e)
    · exact Or.inr ((hgap s j).1 e)
  have hwin' : ∀ s, D.lo 1 0 s ≤ g₁ s ∧ g₂ s ≤ D.hi 1 (Fin.last _) s := fun s ↦ by
    rw [(hlast 0 s).1, (hlast (Fin.last _) s).2]
    exact hwin s
  have hF := T.isStraightFrame z
  refine ⟨-M, M, g₁, g₂, ?_, ?_, hgap', hwin', hcrit, hmodel⟩
  · exact isStraightFold_of_inflected (IsSmoothAlongFibres.of_contDiff_param hF.contDiff_profile
      continuous_subtype_val univ) (fun s ↦ ⟨_, (hdown s).1⟩) hin hside
      (fun s ↦ (hlast 0 s).1 ▸ (hb s).1.1) (fun s ↦ (hlast (Fin.last _) s).2 ▸ (hb s).2.1) hgap'
      hwin' hcrit
  · exact isStraightFold_of_inflected (IsSmoothAlongFibres.of_contDiff_param hF.contDiff_model
      continuous_subtype_val univ)
      (fun s ↦ (hF.inflected s.1).imp fun _ h ↦ h.2.1) hin hside
      (fun s ↦ (hlast 0 s).1 ▸ (hb s).1.2) (fun s ↦ (hlast (Fin.last _) s).2 ▸ (hb s).2.2) hgap'
      hwin' hmodel

end Walls

section Out

variable {Y : Type} [TopologicalSpace Y] {π : C(Y, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {X : SSet.{0}} {ι : Type} [Fintype ι] {a₀ : ι}
  {R : ∀ {L}, (SimplexData.self X).Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (T : StraightStarts (SimplexData.self X) d a₀ R) (g f : NaturalFunction X) {ax : Fin (k + n)}
  (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n) {p : Fin (n + 1)} (hp : (p : ℕ) = i)
  {Q : CobordismGeneral.CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hle : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  {K : Fin (k + (n + 1)) → ℕ}
  {σ : ∀ {L}, X.obj L → PBordSimplex 0 (n + 1) (k + (n + 1)) K L.unop.len}
  {ζ : ∀ {L}, X.obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ}
  (hT : ∀ {L} (z : X.obj L), IsStraightStart p ax (σ z) (T.intervals z) (ζ z) (T.frame z))

include hπ hle hBP hall hT in
/-- **The way out to the walls keeps the new part at the births**, where the graph over the start
intervals is in it and the charts of the graphs on the way have the data. -/
theorem frameGraph_wallsAt_mem {L : SimplexCategoryᵒᵖ} (z : X.obj L)
    {F : StraightFrame k n i L.unop.len} (e : F = T.frame z) (hF : IsStraightFrame (R z) F)
    {α : TwistAction k (n + 1) (Mark k n)} {kk' : Fin (k + (n + 1)) → ℕ}
    {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk'
      L.unop.len}
    (o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ t, o t ∈ fibre ρ.M t)
    (hU : ∀ t : ExtSimplex L.unop.len, IsSourcePlane (F.plane t.1) ax
      (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o t, t), ho t⟩)))
    (hJ₀ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0) (T.intervals z))
    (hmem₀ : frameGraph hF hJ₀ α ρ o ho hU ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L)
    (w : Fin (L.unop.len + 1) → ℝ)
    (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0)
      (T.wallsAt g f hax hn hp w z))
    (hdata : ∀ t, ∃ dom φ G sh, IsBirthChart (l := 0) p
        (memberOverPoint (frameGraph hF hJ α ρ o ho hU).M t) dom φ G sh ∧
      HasMemberAxisData p Q (simplexMembers (frameGraph hF hJ α ρ o ho hU) t) dom φ G) :
    frameGraph hF hJ α ρ o ho hU ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L := by
  subst e
  have hF' := T.isStraightFrame z
  obtain ⟨hdown, hc, hin, hs, -⟩ := (hT z).spec hF' hax hn (T.reads z) hp
  obtain ⟨t₁, t₂, hμ⟩ := (hT z).fold
  obtain ⟨hN, hC, hfar⟩ := T.number_spec g hax hn hp f z
  have hv := hF'.critical_mem_window_start hax hn (T.reads z) hp (hT z).alongEnd (hT z).centre_mem
    hμ hdown
  have hmid := (hF'.isSurrounded_startPoint hax hn (T.reads z) hp (hT z).alongEnd (hT z).centre_mem
    (hT z).margins hμ hdown hin).2.2
  obtain ⟨hfold, hspan⟩ := hC.isStraightFold_outIntervals hN (T.radius_spec g z).1
    (fun s ↦ (hfar s).2.1) (fun s ↦ (hfar s).2.2.1) w hs hμ hmid hn (fun s ↦ ⟨_, (hdown s).1⟩) hv
  have hτ : ∀ t : ExtSimplex L.unop.len, StraightFrame.moveTime (fun _ ↦ (0 : ℝ)) t.1 = 0 :=
    fun t ↦ by simp [StraightFrame.moveTime, acrossScale_zero]
  have hg : (fun q : ℝ × ExtSimplex L.unop.len ↦ (T.frame z).profileAt
      (StraightFrame.moveTime (fun _ ↦ 0) q.2.1) q.1 q.2.1) =
      fun q ↦ (T.frame z).profile (q.1, q.2.1) := funext fun q ↦ by
    simp [hτ, StraightFrame.profileAt, pieceClock_zero]
  have hB : B.Mem (K := d) (l := L) (frameGraph hF hJ α ρ o ho hU) := hle _ fun t ↦ by
    obtain ⟨dom, φ, G, sh, hb, hd⟩ := hdata t
    exact hasBirthFormNear_of_memberChart hπ hb hd
  have hbirth := hF.frameGraph_mem_birthPart_of_exists hπ hn hp hax a₀ (T.reads z) hJ o ho hU hB
    (by rw [hg]; exact hfold.isStarFold) (fun t Y hY ↦ by
      rw [hg] at hY
      change Y ∈ spanFold (lastTwoIntervals (outIntervals p _ _ w)) _ t at hY
      rw [hspan] at hY
      rw [hτ]
      exact mem_boxFamily_outIntervals hN _ _ _ w hC hs (hin t Y hY)) hdata
  exact ⟨hbirth, hF.mem_newPart_frameGraph_out h hBP hn hp hax a₀ (T.reads z) hall o ho hU hN
    (T.radius_spec g z).1 (fun s ↦ (hfar s).2.1) (fun s ↦ (hfar s).2.2.1) hC hs hμ hmid hv hin w
    hmem₀.1 hmem₀.2 hbirth⟩

end Out

end StraightStarts

end TangleGeneral.Higher

end

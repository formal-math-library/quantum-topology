import Canon.TangleGeneral.DimensionOne.Proofs.Halves.OuterCurves
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Placed
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Verticals

/-!
# The stages on the outer part of the shape

Before the straightening, in selected standard intervals of the long cell, the marked stages of
turns with signs at the times of an edge are on the outer part of the shape the vertical strands
of its configurations: three at the middle time at the start, one at either outer time, moving to
the origin along the edge, and one at the end, with zero marks.

## Main definitions

* `TangleGeneral.DimensionOne.outerSelection`: the selection of a simplex of the outer part.
* `TangleGeneral.DimensionOne.strandsAt`: the coefficients and colours of the strands.

## Main results

* `TangleGeneral.DimensionOne.marked_eq_outerCurves`: they are the outer curves.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle
open SSet.stdSimplex (asOrderHom)
open TangleGeneral.Generation (MarkedSimplex regularCurves signedTurnsVal edgeTime edgeTime_const
  boxVector forgetSign)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l : ℕ}

/-- The coefficients and colours of the strands over a time of the long cell at a parameter. -/
def strandsAt {L : SimplexCategory} (x : Fin 3) (b : C(ExtSimplex L.len, Bool)) (φ : L ⟶ ⦋1⦌)
    (s : ExtSimplex L.len) : Set (ℝ × Bool) :=
  if x = 1 then range fun j ↦ (middleCoefficient j, middleColour b j s)
  else {(sideCoefficient x b φ s, b s)}

/-- Selected standard intervals depend on the selected indices alone. -/
theorem standardIntervals_reindex_congr {a b n : ℕ} (g : Fin (n + 1) →o Fin (a + 1))
    (g' : Fin (n + 1) →o Fin (b + 1)) (h : ∀ x, (g x : ℕ) = g' x) :
    (standardIntervals a l).reindex g = (standardIntervals b l).reindex g' :=
  IntSimplex.ext (funext fun j ↦ funext fun s ↦ by simp [standardIntervals, IntSimplex.reindex, h])
    (funext fun j ↦ funext fun s ↦ by simp [standardIntervals, IntSimplex.reindex, h])

/-- The points of the configurations are those of the strands. -/
theorem mem_outerPoints_M {L : SimplexCategory} (u : Directions k L.len) (x : Fin 3)
    (b : C(ExtSimplex L.len, Bool)) (φ : L ⟶ ⦋1⦌) (y : Total 0 (k + 0) L.len) :
    y ∈ (outerPoints u x b φ).M ↔
      ∃ p ∈ strandsAt x b φ y.2.2, y.2.1 = p.1 • u.curve.toFun y.2.2 := by
  unfold outerPoints strandsAt
  split_ifs
  · rw [mem_cellPoints_M, exists_range_iff]
    rfl
  · rw [mem_cellPoints_M]
    simp only [mem_singleton_iff, exists_eq_left]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(), h⟩⟩

/-- Their labels are the colours of the strands. -/
theorem outerPoints_label {L : SimplexCategory} (u : Directions k L.len) (x : Fin 3)
    (b : C(ExtSimplex L.len, Bool)) (φ : L ⟶ ⦋1⦌) (q : Labels.points (outerPoints u x b φ).M)
    {p : ℝ × Bool} (hp : p ∈ strandsAt x b φ q.1.2)
    (e : (fun i ↦ q.1.1 (Sum.inr i)) = p.1 • u.curve.toFun q.1.2) :
    (outerPoints u x b φ).label q = p.2 := by
  suffices key : ∀ σ, outerPoints u x b φ = σ → ∀ hq : q.1.1 ∈ fibre σ.M q.1.2,
      σ.label ⟨q.1, hq⟩ = p.2 from key _ rfl q.2
  intro σ eσ hq
  unfold strandsAt at hp
  by_cases hx : x = 1
  · obtain rfl : σ = cellPoints (middlePoints u) (middleColour b) :=
      eσ.symm.trans (by rw [outerPoints, if_pos hx])
    rw [if_pos hx] at hp
    obtain ⟨j, rfl⟩ := hp
    exact cellPoints_label (middlePoints u) (middleColour b) ⟨q.1, hq⟩ e
  · obtain rfl : σ = cellPoints (sidePoints u x b φ) fun _ ↦ b :=
      eσ.symm.trans (by rw [outerPoints, if_neg hx])
    rw [if_neg hx, mem_singleton_iff] at hp
    subst hp
    exact cellPoints_label (j := ()) (sidePoints u x b φ) (fun _ ↦ b) ⟨q.1, hq⟩ e

/-- The coefficients are at most one half. -/
theorem abs_fst_le_of_mem_strandsAt {L : SimplexCategory} {x : Fin 3}
    {b : C(ExtSimplex L.len, Bool)} {φ : L ⟶ ⦋1⦌} {s : ExtSimplex L.len} {p : ℝ × Bool}
    (hp : p ∈ strandsAt x b φ s) : abs p.1 ≤ 1 / 2 := by
  rw [strandsAt] at hp
  split_ifs at hp
  · obtain ⟨j, rfl⟩ := hp
    fin_cases j <;> norm_num [middleCoefficient]
  · obtain rfl := hp
    have h₀ : 0 ≤ edgeTime L φ s.1 := Real.smoothTransition.nonneg _
    have h₁ : edgeTime L φ s.1 ≤ 1 := Real.smoothTransition.le_one _
    have h₂ : abs (((x : ℕ) : ℝ) - 1) ≤ 1 := by fin_cases x <;> norm_num
    have h₃ : abs (firstSign b / 2) = 1 / 2 := by
      unfold firstSign signOf
      split_ifs <;> norm_num
    rw [sideCoefficient, abs_mul, abs_mul, h₃, abs_of_nonneg (sub_nonneg.2 h₁)]
    nlinarith [abs_nonneg (((x : ℕ) : ℝ) - 1)]

/-- An edge at its start has the time zero. -/
theorem edgeTime_of_atStart {L : SimplexCategoryᵒᵖ} {w : (Δ[1] : SSet.{0}).obj L}
    (h : AtStart w) (s : ExtSimplex L.unop.len) :
    edgeTime L.unop (SSet.stdSimplex.objEquiv w) s.1 = 0 := by
  rw [show (SSet.stdSimplex.objEquiv w : L.unop ⟶ ⦋1⦌) = SimplexCategory.const L.unop ⦋1⦌ 0 from
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)), edgeTime_const]
  simp

/-- An edge at its end has the time one. -/
theorem edgeTime_of_atEnd {L : SimplexCategoryᵒᵖ} {w : (Δ[1] : SSet.{0}).obj L}
    (h : AtEnd w) (s : ExtSimplex L.unop.len) :
    edgeTime L.unop (SSet.stdSimplex.objEquiv w) s.1 = 1 := by
  rw [show (SSet.stdSimplex.objEquiv w : L.unop ⟶ ⦋1⦌) = SimplexCategory.const L.unop ⦋1⦌ 1 from
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)), edgeTime_const]
  simp

variable {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (z : (((birthShapeOuter k).toDiagram ⋙ tensorRight (signedTurns k)).obj K).obj L)

/-- The selection of a simplex of the outer part. -/
abbrev outerSelection (i : Fin (k + 1)) :
    Fin ((K.unop i).len + 1) →o Fin ((longCell k i).len + 1) :=
  ((ULift.down (α := K.unop ⟶ longCell k) z.1.1.1) i).toOrderHom

variable (D : StageData k L.unop.len)

/-- In a direction of the space a box near the axis selects both ends. -/
theorem outerSelection_ends {q : (Fin (k + 1) → ℝ) × ExtSimplex L.unop.len}
    (hq : q ∈ boxFamily fun i ↦ (longIntervals k L.unop.len i).reindex (outerSelection z i))
    (i : Fin k) (hi : |q.1 i.castSucc| < 1) :
    (outerSelection z i.castSucc 0 : ℕ) = 0 ∧
      (outerSelection z i.castSucc (Fin.last _) : ℕ) = 1 := by
  obtain ⟨h₁, h₂⟩ := hq i.castSucc
  change 4 * ((outerSelection z i.castSucc 0 : ℕ) : ℝ) - 3 < q.1 i.castSucc at h₁
  change q.1 i.castSucc < 4 * ((outerSelection z i.castSucc (Fin.last _) : ℕ) : ℝ) - 1 at h₂
  obtain ⟨h₃, h₄⟩ := abs_lt.1 hi
  have h₅ := (outerSelection z i.castSucc 0).isLt
  have h₆ := (outerSelection z i.castSucc (Fin.last _)).isLt
  have h₇ := len_longCell_castSucc k i
  constructor <;> by_contra hne
  · rw [show (outerSelection z i.castSucc 0 : ℕ) = 1 by omega] at h₁
    norm_num at h₁
    linarith
  · rw [show (outerSelection z i.castSucc (Fin.last _) : ℕ) = 0 by omega] at h₂
    norm_num at h₂
    linarith

/-- In the box near the axis the simplex is at the end, or its time is selected once. -/
theorem outer_cases {q : (Fin (k + 1) → ℝ) × ExtSimplex L.unop.len}
    (hq : q ∈ boxFamily fun i ↦ (longIntervals k L.unop.len i).reindex (outerSelection z i))
    (hh : ∀ i : Fin k, |q.1 i.castSucc| < 1) :
    (timeSelect (ULift.down z.1.1.1) 0 ≠ 1 ∧
        edgeTime L.unop (SSet.stdSimplex.objEquiv z.1.1.2) q.2.1 = 1) ∨
      (4 * ((timeSelect (ULift.down z.1.1.1) 0 : ℕ) : ℝ) - 3 < q.1 (Fin.last k) ∧
        q.1 (Fin.last k) < 4 * ((timeSelect (ULift.down z.1.1.1) 0 : ℕ) : ℝ) - 1 ∧
          (timeSelect (ULift.down z.1.1.1) 0 = 1 →
            edgeTime L.unop (SSet.stdSimplex.objEquiv z.1.1.2) q.2.1 = 0)) := by
  have hsurj : ∀ i : Fin k, Function.Surjective (outerSelection z i.castSucc) := fun i y ↦ by
    obtain ⟨h₀, h₁⟩ := outerSelection_ends z hq i (hh i)
    have h₄ := len_longCell_castSucc k i
    have h₅ := y.isLt
    rcases (show (y : ℕ) = 0 ∨ (y : ℕ) = 1 by omega) with e | e
    · exact ⟨0, Fin.ext (h₀.trans e.symm)⟩
    · exact ⟨Fin.last _, Fin.ext (h₁.trans e.symm)⟩
  have hwin : outerSelection z (Fin.last k) 0 = outerSelection z (Fin.last k) (Fin.last _) →
      4 * ((timeSelect (ULift.down z.1.1.1) 0 : ℕ) : ℝ) - 3 < q.1 (Fin.last k) ∧
        q.1 (Fin.last k) < 4 * ((timeSelect (ULift.down z.1.1.1) 0 : ℕ) : ℝ) - 1 := fun e ↦ by
    obtain ⟨h₁, h₂⟩ := hq (Fin.last k)
    change _ < q.1 (Fin.last k) at h₁
    change q.1 (Fin.last k) < 4 * ((outerSelection z (Fin.last k) (Fin.last _) : ℕ) : ℝ) - 1 at h₂
    rw [← e] at h₂
    exact ⟨h₁, h₂⟩
  rcases z.1.2 with ⟨hstart, h | h⟩ | ⟨hav, h | ⟨i, hi⟩⟩
  · exact (h.elim fun i hi ↦ hi (hsurj i)).elim
  · exact Or.inr ⟨(hwin (h _ _)).1, (hwin (h _ _)).2, fun _ ↦ edgeTime_of_atStart hstart _⟩
  · exact Or.inl ⟨fun e ↦ hav 0 (congrArg Fin.val e :), edgeTime_of_atEnd h _⟩
  · change outerSelection z i 0 ≠ 0 ∨ outerSelection z i (Fin.last _) ≠ Fin.last _ at hi
    cases i using Fin.lastCases with
    | cast i =>
      obtain ⟨h₀, h₁⟩ := outerSelection_ends z hq i (hh i)
      have h₄ := len_longCell_castSucc k i
      simp only [Fin.ne_iff_vne, Fin.val_zero, Fin.val_last] at hi
      omega
    | last =>
      have h₁ := (outerSelection z (Fin.last k)).monotone (Fin.zero_le (Fin.last _))
      have h₂ : (outerSelection z (Fin.last k) 0 : ℕ) ≠ 1 := hav 0
      have h₃ : (outerSelection z (Fin.last k) (Fin.last _) : ℕ) ≠ 1 := hav _
      have h₄ := (outerSelection z (Fin.last k) (Fin.last _)).isLt
      have h₅ := len_longCell_last k
      simp only [Fin.le_def, Fin.ne_iff_vne, Fin.val_zero, Fin.val_last] at h₁ hi
      exact Or.inr ⟨(hwin (Fin.ext (by omega))).1, (hwin (Fin.ext (by omega))).2,
        fun e ↦ absurd (congrArg Fin.val e :) h₂⟩

/-- Before the straightening the stage is that at the straightening zero. -/
theorem StageData.stage_of_straight_le {D : StageData k l} {s : ExtSimplex l}
    (hW : D.straight s.1 ≤ 0) : D.stage s.1 = stageAt ⟨D.time s.1, D.time_mem s.1⟩ 0 := by
  simp [StageData.stage, stageAt, stageMix, stageCentre, stageFactor, stageFade, stageTilt,
    stageSpan, Real.smoothTransition.zero_of_nonpos (show 2 * D.straight s.1 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show 2 * D.straight s.1 - 1 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]

/-- Before the straightening the stages stay within one of the axis. -/
theorem StageData.abs_path_lt_one {D : StageData k l} {s : ExtSimplex l}
    (hW : D.straight s.1 ≤ 0) (τ : ℝ) (i : Fin k) : abs (D.path (τ, s.1) i.castSucc) < 1 := by
  refine ((D.abs_path_castSucc_le τ s i).trans ((D.stage s.1).abs_across_le τ)).trans_lt ?_
  rw [D.stage_of_straight_le hW, (stageAt_straight_zero _).1, (stageAt_straight_zero _).2.1]
  linarith [(stageAt ⟨D.time s.1, D.time_mem s.1⟩ 0).isParams.mem.1]

/-- Before the straightening the stages turn over about two. -/
theorem StageData.offset_of_straight_le {D : StageData k l} {s : ExtSimplex l}
    (hW : D.straight s.1 ≤ 0) : D.offset s.1 = 2 := by
  simp [StageData.offset,
    Real.smoothTransition.zero_of_nonpos (show 2 * D.straight s.1 - 1 ≤ 0 by linarith)]

/-- Before the straightening there is no line and no fading, and the span is what the time
leaves. -/
theorem StageData.span_of_straight_le {D : StageData k l} {s : ExtSimplex l}
    (hW : D.straight s.1 ≤ 0) :
    (D.stage s.1).tilt = 0 ∧ (D.stage s.1).fade = 1 ∧ (D.stage s.1).span = 1 - D.time s.1 := by
  rw [D.stage_of_straight_le hW]
  exact stageAt_straight_zero _

/-- The signed climb on the side of the sign is the slope of the stage. -/
theorem StageData.signOf_mul_climb {D : StageData k l} {s : ExtSimplex l} {e : Bool}
    (he : D.sign = signOf e) (τ : ℝ) :
    signOf e * D.climb (τ, s) =
      zigSlope (D.stage s.1).mix (D.stage s.1).centre (D.stage s.1).factor τ := by
  rw [StageData.climb, ← mul_assoc, he, signOf_mul_self, one_mul]

/-- **At the end the stage is vertical at the origin.** -/
theorem StageData.isVerticalAt_of_time_eq_one {D : StageData k l} {s : ExtSimplex l}
    (hW : D.straight s.1 ≤ 0) (ht : D.time s.1 = 1) {e : Bool} (he : D.sign = signOf e) (τ : ℝ) :
    D.IsVerticalAt τ s 0 e := by
  have hst := D.stage_of_straight_le hW
  obtain ⟨-, -, hspan⟩ := D.span_of_straight_le hW
  have hfac := (centre_stageAt_zero ⟨D.time s.1, D.time_mem s.1⟩).1
  rw [← hst] at hfac
  have hm : (D.stage s.1).mix = 1 ∧ (D.stage s.1).centre = -(1 / 16) := by
    rw [hst]
    simp [stageAt, stageMix, stageCentre, ht,
      Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num),
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 by norm_num),
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - 1 by norm_num)]
  refine ⟨?_, ?_, ?_, fun h ↦ absurd (hm.1 ▸ h) (lt_irrefl _), Or.inl rfl⟩
  · rw [ZigStage.across, hspan, ht]
    ring
  · rw [((D.stage s.1).hasDerivAt_across τ).deriv, hspan, ht]
    ring
  · rw [D.signOf_mul_climb he, ZigStage.threshold, zigSlope, hm.1, hm.2, hfac]
    nlinarith

/-- **At the start the stage is vertical, in one of three branches, where its height is within
one.** -/
theorem StageData.exists_isVerticalAt_branch {D : StageData k l} {s : ExtSimplex l}
    (hW : D.straight s.1 ≤ 0) (ht : D.time s.1 = 0) {b : C(ExtSimplex l, Bool)}
    (hb : D.sign = signOf (b s)) {τ : ℝ} (h : |(D.stage s.1).height τ| ≤ 1) :
    ∃ j, D.IsVerticalAt τ s (middleCoefficient j) (middleColour b j s) := by
  have hm : (D.stage s.1).mix = 0 := by
    rw [D.stage_of_straight_le hW]
    simp [stageAt, stageMix, ht]
  have hspan : (D.stage s.1).span = 1 := by
    rw [(D.span_of_straight_le hW).2.2, ht, sub_zero]
  rw [show (D.stage s.1).height τ = zigHeight τ by simp [ZigStage.height, zigMix, hm]] at h
  obtain ⟨j, hj, hd, hs⟩ := exists_zigHeight_branch h
  have hc : signOf (middleColour b j s) * D.climb (τ, s) =
      signOf (decide (j ≠ 1)) * zigHeightSlope τ := by
    rw [StageData.climb, zigSlope, hm, hb, middleColour]
    by_cases hj₁ : j = 1 <;> cases e : b s <;> simp [hj₁, e, signOf]
  refine ⟨j, ?_, ?_, ?_, fun _ ↦ ?_, ?_⟩
  · rw [ZigStage.across, hm, hspan]
    simp [hj, middleCoefficient]
  · rw [((D.stage s.1).hasDerivAt_across τ).deriv, hm, hspan, hd]
    ring
  · rw [hc, ZigStage.threshold, hm, hspan]
    linarith
  · rw [hc, hspan]
    linarith
  · rw [hspan]
    fin_cases j <;> simp [middleCoefficient]

/-- **Where the height is beyond three in absolute value the stage is vertical**, at half the span
on the side of the height. -/
theorem StageData.isVerticalAt_of_three_lt {D : StageData k l} {s : ExtSimplex l}
    (hW : D.straight s.1 ≤ 0) {e : Bool} (he : D.sign = signOf e) {τ c : ℝ} (hc : |c| = 1)
    (h : 3 < c * (D.sign * (D.stage s.1).height τ)) :
    D.IsVerticalAt τ s (c * (D.sign / 2) * (1 - D.time s.1)) e := by
  obtain ⟨htilt, hfade, hspan⟩ := D.span_of_straight_le hW
  obtain ⟨hfac, hcen⟩ := centre_stageAt_zero ⟨D.time s.1, D.time_mem s.1⟩
  rw [← D.stage_of_straight_le hW] at hfac hcen
  have hu : |c * D.sign| = 1 := by rw [abs_mul, hc, D.abs_sign, one_mul]
  rw [← mul_assoc] at h
  have hτ : 2 ≤ |τ| := by
    by_contra hn
    have := abs_zigMix_lt (D.stage s.1).isParams.mem hcen (not_le.1 hn).le
    rw [← hfac] at this
    have := (le_abs_self _).trans_eq (abs_mul (c * D.sign) ((D.stage s.1).height τ))
    rw [hu, one_mul, ZigStage.height] at this
    rw [ZigStage.height] at h
    linarith
  obtain ⟨hpos, hslope⟩ := (D.stage s.1).outer_branch hτ
  refine ⟨?_, (D.stage s.1).deriv_across_eq_zero htilt hτ, ?_, fun _ ↦ ?_, Or.inr ?_⟩
  · rw [show c * (D.sign / 2) * (1 - D.time s.1) = c * D.sign * ((1 - D.time s.1) / 2) by ring]
    have hv : (D.stage s.1).span * ((1 - (D.stage s.1).mix) +
        (D.stage s.1).mix * (D.stage s.1).fade) / 2 = (1 - D.time s.1) / 2 := by
      rw [hfade, hspan]; ring
    rcases le_abs'.1 hτ with hτ' | hτ'
    · have := ((D.stage s.1).across_eq_of_two_le htilt (τ := -τ) (by linarith)).2
      rw [neg_neg, hv] at this
      rcases eq_or_eq_neg_of_abs_eq hu with hu' | hu' <;> rw [hu'] at h ⊢
      · nlinarith
      · rw [this, neg_one_mul]
    · have := ((D.stage s.1).across_eq_of_two_le htilt hτ').1
      rw [hv] at this
      rcases eq_or_eq_neg_of_abs_eq hu with hu' | hu' <;> rw [hu'] at h ⊢
      · rw [this, one_mul]
      · nlinarith
  · rw [D.signOf_mul_climb he]
    linarith [(D.stage s.1).threshold_le, (D.stage s.1).isParams.mem.1,
      (D.stage s.1).isParams.mem.2]
  · rw [D.signOf_mul_climb he]
    linarith [(D.stage s.1).span_mem.2]
  · rw [hspan, abs_mul, abs_mul, hc, abs_of_nonneg (sub_nonneg.2 (D.time_mem s.1).2), abs_div,
      D.abs_sign, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    ring

variable (hW : ∀ s : ExtSimplex L.unop.len, D.straight s.1 ≤ 0)
  (hturn : D.turns = signedTurnsVal z.2)
  (htime : ∀ s : ExtSimplex L.unop.len,
    D.time s.1 = edgeTime L.unop (SSet.stdSimplex.objEquiv z.1.1.2) s.1)
include hW hturn htime

/-- **In the box every point of the stage is on a strand, vertically.** -/
theorem exists_strand_of_mem {τ : ℝ} {s : ExtSimplex L.unop.len}
    (h : (D.path (τ, s.1), s) ∈
      boxFamily fun i ↦ (longIntervals k L.unop.len i).reindex (outerSelection z i)) :
    ∃ p ∈ strandsAt (timeSelect (ULift.down z.1.1.1) 0)
        (ContinuousMap.snd.comp (signedTurnsVal z.2)) (SSet.stdSimplex.objEquiv z.1.1.2) s,
      D.IsVerticalAt τ s p.1 p.2 := by
  have hσ : D.sign = signOf ((signedTurnsVal z.2 s).2) := hturn ▸ D.sign_eq s
  have hσ₀ : D.sign = firstSign (ContinuousMap.snd.comp (signedTurnsVal z.2)) := hturn ▸ rfl
  have hlast : D.path (τ, s.1) (Fin.last k) = D.sign * (D.stage s.1).height τ + 2 := by
    rw [D.path_last, D.offset_of_straight_le (hW s)]
    rfl
  rcases outer_cases z h (D.abs_path_lt_one (hW s) τ) with ⟨hx, ht⟩ | ⟨h₁, h₂, ht⟩
  · -- at the end: a vertical line at the origin
    refine ⟨(0, (signedTurnsVal z.2 s).2), ?_,
      D.isVerticalAt_of_time_eq_one (hW s) ((htime s).trans ht) hσ τ⟩
    rw [strandsAt, if_neg hx, mem_singleton_iff]
    refine Prod.ext ?_ rfl
    change (0 : ℝ) = sideCoefficient _ _ _ s
    rw [sideCoefficient, show edgeTime _ _ _ = 1 from ht]
    ring
  by_cases hx : timeSelect (ULift.down z.1.1.1) 0 = 1
  · -- at the middle time of the start: the three branches
    rw [hx] at h₁ h₂
    norm_num [hlast] at h₁ h₂
    obtain ⟨j, hj⟩ := D.exists_isVerticalAt_branch (hW s) ((htime s).trans (ht hx))
      (b := ContinuousMap.snd.comp (signedTurnsVal z.2)) hσ (τ := τ) (by
        rw [show |(D.stage s.1).height τ| = |D.sign * (D.stage s.1).height τ| by
          rw [abs_mul, D.abs_sign, one_mul], abs_le]
        constructor <;> linarith)
    refine ⟨(_, _), ?_, hj⟩
    rw [strandsAt, if_pos hx]
    exact ⟨j, rfl⟩
  -- at an outer time
  refine ⟨(_, (signedTurnsVal z.2 s).2), ?_, D.isVerticalAt_of_three_lt (hW s) hσ
    (c := ((timeSelect (ULift.down z.1.1.1) 0 : ℕ) : ℝ) - 1) ?_ ?_⟩
  · rw [strandsAt, if_neg hx, mem_singleton_iff, sideCoefficient, ← htime, hσ₀]
    rfl
  all_goals
    have := (timeSelect (ULift.down z.1.1.1) 0).isLt
    have hne : (timeSelect (ULift.down z.1.1.1) 0 : ℕ) ≠ 1 := fun e ↦ hx (Fin.ext e)
    rcases (show (timeSelect (ULift.down z.1.1.1) 0 : ℕ) = 0 ∨
      (timeSelect (ULift.down z.1.1.1) 0 : ℕ) = 2 by omega) with e | e <;>
      rw [e] at h₁ h₂ ⊢ <;> norm_num [hlast] at h₁ h₂ ⊢ <;> linarith

/-- **Every point over a strand in the box is on the stage.** -/
theorem exists_path_of_strand {q : (Fin (k + 1) → ℝ) × ExtSimplex L.unop.len}
    (hq : q ∈ boxFamily fun i ↦ (longIntervals k L.unop.len i).reindex (outerSelection z i))
    {p : ℝ × Bool} (hp : p ∈ strandsAt (timeSelect (ULift.down z.1.1.1) 0)
      (ContinuousMap.snd.comp (signedTurnsVal z.2)) (SSet.stdSimplex.objEquiv z.1.1.2) q.2)
    (he : ∀ i : Fin k, q.1 i.castSucc = p.1 * D.dir q.2.1 i) :
    ∃ τ, q.1 = D.path (τ, q.2.1) := by
  have hσ₂ : D.sign * D.sign = 1 := D.sign_mul_sign
  have hlast : ∀ τ, (D.stage q.2.1).height τ = D.sign * (q.1 (Fin.last k) - 2) →
      D.path (τ, q.2.1) (Fin.last k) = q.1 (Fin.last k) := fun τ e ↦ by
    rw [D.path_last, D.offset_of_straight_le (hW _), StageData.heightAt, e, ← mul_assoc, hσ₂]
    ring
  have hh : ∀ i : Fin k, |q.1 i.castSucc| < 1 := fun i ↦ by
    rw [he, abs_mul]
    exact (mul_le_mul (abs_fst_le_of_mem_strandsAt hp) (D.abs_dir_le q.2 i) (abs_nonneg _)
      (by norm_num)).trans_lt (by norm_num)
  by_cases hx : timeSelect (ULift.down z.1.1.1) 0 = 1
  · rcases outer_cases z hq hh with ⟨hx', -⟩ | ⟨h₁, h₂, ht⟩
    · exact absurd hx hx'
    have ht₀ : D.time q.2.1 = 0 := (htime q.2).trans (ht hx)
    rw [hx] at h₁ h₂
    norm_num at h₁ h₂
    rw [strandsAt, if_pos hx] at hp
    obtain ⟨j, rfl⟩ := hp
    have hm : (D.stage q.2.1).mix = 0 ∧ (D.stage q.2.1).span = 1 := by
      rw [D.stage_of_straight_le (hW _)]
      simp [stageAt, stageMix, stageSpan, ht₀]
    obtain ⟨τ, hτ, hX⟩ := exists_branch_of_zigHeight (j := j)
      (show abs (D.sign * (q.1 (Fin.last k) - 2)) ≤ 1 by
        rw [abs_mul, D.abs_sign, one_mul, abs_le]; constructor <;> linarith)
    refine ⟨τ, funext fun i ↦ ?_⟩
    cases i using Fin.lastCases with
    | cast i =>
      rw [he, D.path_castSucc, StageData.acrossAt, ZigStage.across, hm.1, hm.2, hX]
      simp [middleCoefficient]
    | last =>
      exact (hlast τ (by rw [ZigStage.height, zigMix, hm.1, hτ]; ring)).symm
  obtain ⟨τ, hτ⟩ := (D.stage q.2.1).exists_height_eq (D.sign * (q.1 (Fin.last k) - 2))
  have hmem : (D.path (τ, q.2.1), q.2) ∈
      boxFamily fun i ↦ (longIntervals k L.unop.len i).reindex (outerSelection z i) := fun i ↦ by
    cases i using Fin.lastCases with
    | cast i =>
      obtain ⟨e₀, e₁⟩ := outerSelection_ends z hq i (hh i)
      obtain ⟨hp₁, hp₂⟩ := abs_lt.1 (D.abs_path_lt_one (hW q.2) τ i)
      change 4 * ((outerSelection z i.castSucc 0 : ℕ) : ℝ) - 3 < D.path (τ, q.2.1) i.castSucc ∧
        D.path (τ, q.2.1) i.castSucc < 4 * ((outerSelection z i.castSucc (Fin.last _) : ℕ) : ℝ) - 1
      rw [e₀, e₁]
      norm_num
      constructor <;> linarith
    | last =>
      change _ < D.path _ (Fin.last k) ∧ D.path _ (Fin.last k) < _
      rw [hlast τ hτ]
      exact hq (Fin.last k)
  obtain ⟨p', hp', hv⟩ := exists_strand_of_mem z D hW hturn htime hmem
  refine ⟨τ, funext fun i ↦ ?_⟩
  cases i using Fin.lastCases with
  | cast i =>
    rw [strandsAt, if_neg hx, mem_singleton_iff] at hp hp'
    rw [he, D.path_castSucc, show D.acrossAt (τ, q.2.1) = p'.1 from hv.across_eq, hp, hp']
  | last => exact (hlast τ hτ).symm

/-- **On the outer part of the shape the stages are the outer curves.** -/
theorem marked_eq_outerCurves
    (hI : (D.curve fun i ↦ (longIntervals k L.unop.len i).reindex
      (outerSelection z i)).IsPlaced) :
    D.marked hI = (((outerCurves k).app K).app L z).1 := by
  have hdir : ∀ s : ExtSimplex L.unop.len,
      (turnDirections ((forgetSign 0 k).app L z.2)).curve.toFun s = D.dir s.1 := fun s ↦
    funext fun i ↦ ((D.dir_val s i).trans (by rw [hturn]; rfl)).symm
  have hdrop : ∀ (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (i : Fin k),
      ContinuousLinearMap.adjoint (Slices.inclTime 0 (k + 0)).toContinuousLinearMap v (Sum.inr i) =
        v (Sum.inr i.castSucc) := fun v i ↦ by
    rw [Slices.adjoint_inclTime]; rfl
  refine eq_outerCurves z (funext fun i ↦ ?_) (fun x ↦ ?_) (fun s v hv hw t ↦ ?_) fun q ↦ ?_
  · cases i using Fin.lastCases with
    | cast i =>
      exact (standardIntervals_reindex_congr (outerSelection z i.castSucc)
          (spaceSelect (ULift.down z.1.1.1) i) fun _ ↦ rfl).trans
        (IntSimplex.snocFamily_castSucc (K := fun i ↦ (K.unop i).len) (fun i : Fin (k + 0) ↦
          (standardIntervals 1 L.unop.len).reindex (spaceSelect (ULift.down z.1.1.1) i))
          ((standardIntervals 2 L.unop.len).reindex (timeSelect (ULift.down z.1.1.1))) i).symm
    | last =>
      exact (standardIntervals_reindex_congr (outerSelection z (Fin.last k))
          (timeSelect (ULift.down z.1.1.1)) fun _ ↦ rfl).trans
        (IntSimplex.snocFamily_last (K := fun i ↦ (K.unop i).len) _ _).symm
  · rw [mem_outerPoints_M]
    constructor
    · rintro ⟨hb, τ, -, (hx : x.2.1 = D.path (τ, x.2.2.1))⟩
      obtain ⟨p, hp, hv⟩ := exists_strand_of_mem z D hW hturn htime (τ := τ) (s := x.2.2)
        (by rw [← hx]; exact hb)
      refine ⟨⟨p, hp, funext fun i ↦ ?_⟩, hb⟩
      change x.2.1 i.castSucc = p.1 * _
      rw [hdir, hx, D.path_castSucc, show D.acrossAt (τ, x.2.2.1) = p.1 from hv.across_eq]
      rfl
    · rintro ⟨⟨p, hp, hx⟩, hb⟩
      obtain ⟨τ, hτ⟩ := exists_path_of_strand z D hW hturn htime (q := x.2) hb hp fun i ↦ by
        have := congrFun hx i
        rw [hdir] at this
        exact this
      exact ⟨hb, τ, trivial, hτ⟩
  · obtain ⟨-, (he : (fun i ↦ v (Sum.inr i)) =
        D.path ((D.curve _).coord (fun i ↦ v (Sum.inr i), s), s.1))⟩ := (D.curve _).coord_spec
      (x := (fun i ↦ v (Sum.inl i), fun i ↦ v (Sum.inr i), s)) hv
    obtain ⟨p, hp, hvert⟩ := exists_strand_of_mem z D hW hturn htime
      (τ := (D.curve _).coord (fun i ↦ v (Sum.inr i), s)) (s := s) (by rw [← he]; exact hv.1)
    refine (hvert.normalPlane_line t ((D.curve fun i ↦ (longIntervals k L.unop.len i).reindex
      (outerSelection z i)).boxVector_line_ne_zero (q := (v, s)) hv t)).trans
        (Generation.Curve.normalPlane_congr ?_)
    rw [hturn, outerPoints_label _ _ _ _ ⟨(_, s), hw⟩ hp (funext fun i ↦ ?_)]
    change ContinuousLinearMap.adjoint (Slices.inclTime 0 (k + 0)).toContinuousLinearMap v
      (Sum.inr i) = p.1 * _
    rw [hdrop, hdir, ← hvert.across_eq]
    exact (congrFun he i.castSucc).trans (D.path_castSucc _ _ _)
  · obtain ⟨⟨v, s⟩, hv⟩ := q
    obtain ⟨-, (he : (fun i ↦ v (Sum.inr i)) =
        D.path ((D.curve _).coord (fun i ↦ v (Sum.inr i), s), s.1))⟩ := (D.curve _).coord_spec
      (x := (fun i ↦ v (Sum.inl i), fun i ↦ v (Sum.inr i), s)) hv
    obtain ⟨p, -, hvert⟩ := exists_strand_of_mem z D hW hturn htime
      (τ := (D.curve _).coord (fun i ↦ v (Sum.inr i), s)) (s := s) (by rw [← he]; exact hv.1)
    change D.markFactor (fun i ↦ v (Sum.inr i), s) • _ = (0 : Fin (k + 1) → ℝ)
    rw [show (fun i ↦ v (Sum.inr i)) = _ from he, hvert.markFactor_eq_zero (hW s), zero_smul]

end TangleGeneral.DimensionOne

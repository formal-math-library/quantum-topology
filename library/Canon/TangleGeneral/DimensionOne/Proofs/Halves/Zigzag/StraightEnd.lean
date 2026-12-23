import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Member

/-!
# The straightened end of the stages

At straightening one the stages run through the points of the standard births, with the velocities
of these and with other turning vectors.  A blend leads from the vectors of the stages to the turn
sheared by the slope: first the sheared turn is mixed in at the clock of the stages, then the
reach of the clock is let go.  Throughout the marked families keep their points and marks.

## Main definitions

* `TangleGeneral.DimensionOne.PlanarTurning.blendLine`: the blended turning vectors.
* `TangleGeneral.DimensionOne.StageData.straightBlend`: the marked families of the blend.

## Main results

* `TangleGeneral.DimensionOne.StageData.straightBlend_of_nonpos`: it starts at the stages.
* `TangleGeneral.DimensionOne.StageData.straightBlend_of_one_le`: it ends at the standard births.
-/

open Real Set TangleGeneral.Generation HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l m : ℕ}

namespace PlanarTurning

variable (P : PlanarTurning l) (M : Member k l)

/-- The time in a turn which starts after a part of the reach of a clock. -/
def partClock (r c : ℝ) (t : unitInterval) : unitInterval :=
  projIcc 0 1 zero_le_one (((t : ℝ) - r * |c|) / (1 - r * |c|))

/-- The weight of the sheared turn in a blend. -/
def blendWeight (β : ℝ) : ℝ :=
  projIcc (0 : ℝ) 1 zero_le_one (2 * β)

/-- The part of the reach left in a blend. -/
def blendReach (β : ℝ) : ℝ :=
  1 - projIcc (0 : ℝ) 1 zero_le_one (2 * β - 1)

/-- The weights of a blend lie in the unit interval. -/
theorem blendWeight_mem (β : ℝ) : blendWeight β ∈ Icc (0 : ℝ) 1 :=
  (projIcc (0 : ℝ) 1 zero_le_one _).2

/-- The parts left lie in the unit interval. -/
theorem blendReach_mem (β : ℝ) : blendReach β ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := (projIcc (0 : ℝ) 1 zero_le_one (2 * β - 1)).2
  unfold blendReach
  constructor <;> linarith

/-- The turn sheared by the vertical velocity, started after a part of the reach. -/
def shearedTurn (r : ℝ) (q : ℝ × ExtSimplex l × unitInterval) : Fin (k + 1) → ℝ :=
  M.turn (q.2.1, partClock r (P.clock (q.1, q.2.1)) q.2.2) +
    ((1 - (q.2.2 : ℝ)) * P.climb (q.1, q.2.1) *
      M.along (M.turn (q.2.1, partClock r (P.clock (q.1, q.2.1)) q.2.2), q.2.1.1)) •
        Pi.single (Fin.last k) 1

/-- **The blended turning vectors**: up to one half the sheared turn is mixed in at the clock,
after it the reach is let go. -/
def blendLine (β : ℝ) (q : ℝ × ExtSimplex l × unitInterval) : Fin (k + 1) → ℝ :=
  (1 - blendWeight β) • P.line M q + blendWeight β • P.shearedTurn M (blendReach β) q

/-- **The blend starts at the turning vectors.** -/
theorem blendLine_of_nonpos {β : ℝ} (hβ : β ≤ 0) (q : ℝ × ExtSimplex l × unitInterval) :
    P.blendLine M β q = P.line M q := by
  simp [blendLine, blendWeight, projIcc_of_le_left zero_le_one (show 2 * β ≤ 0 by linarith)]

/-- **The blend ends at the turn sheared by the slope.** -/
theorem blendLine_of_one_le {β : ℝ} (hβ : 1 ≤ β) (q : ℝ × ExtSimplex l × unitInterval)
    (hc : P.climb (q.1, q.2.1) = M.slope (q.1, q.2.1.1)) :
    P.blendLine M β q = M.curve.line q := by
  have hb : blendWeight β = 1 := by
    simp [blendWeight, projIcc_of_right_le zero_le_one (show 1 ≤ 2 * β by linarith)]
  have hr : blendReach β = 0 := by
    simp [blendReach, projIcc_of_right_le zero_le_one (show 1 ≤ 2 * β - 1 by linarith)]
  have ht : partClock 0 (P.clock (q.1, q.2.1)) q.2.2 = q.2.2 := by
    simp [partClock]
  rw [blendLine, hb, hr, sub_self, zero_smul, one_smul, zero_add, shearedTurn, ht, hc]
  rfl

/-- A sheared turn does not vanish, nor does a positive multiple of the turn plus a shear. -/
theorem shear_ne_zero (p : ExtSimplex l × unitInterval) {C : ℝ} (hC : 0 < C) (S : ℝ) :
    C • M.turn p + (S * M.along (M.turn p, p.1.1)) • Pi.single (Fin.last k) (1 : ℝ) ≠ 0 := by
  intro e
  have h0 : ∀ i : Fin k, M.turn p i.castSucc = 0 := fun i ↦ by
    simpa [Fin.castSucc_ne_last, hC.ne'] using congrFun e i.castSucc
  refine M.turn_ne_zero p ?_
  simpa [M.along_val, dotProduct, h0, hC.ne'] using e

/-- **The blended vectors do not vanish**, where the horizontal velocity is positive. -/
theorem blendLine_ne_zero (β : ℝ) (q : ℝ × ExtSimplex l × unitInterval)
    (ha : 0 < P.across (q.1, q.2.1)) : P.blendLine M β q ≠ 0 := by
  rcases le_total (1 / 2) β with hβ | hβ
  · have hb : blendWeight β = 1 := by
      simp [blendWeight, projIcc_of_right_le zero_le_one (show 1 ≤ 2 * β by linarith)]
    rw [blendLine, hb, sub_self, zero_smul, zero_add, one_smul, shearedTurn,
      ← one_smul ℝ (M.turn (q.2.1, partClock _ _ q.2.2))]
    simpa only [one_smul] using shear_ne_zero M (q.2.1, partClock (blendReach β) _ q.2.2) one_pos _
  · have hr : blendReach β = 1 := by
      simp [blendReach, projIcc_of_le_left zero_le_one (show 2 * β - 1 ≤ 0 by linarith)]
    have hT : partClock 1 (P.clock (q.1, q.2.1)) q.2.2 =
        turnAtClock (P.clock (q.1, q.2.1)) q.2.2 := by simp [partClock, turnAtClock]
    obtain ⟨hb₀, hb₁⟩ := blendWeight_mem β
    set b := blendWeight β with hb
    set C := (1 - (q.2.2 : ℝ)) * P.scale (q.1, q.2.1) + q.2.2 with hCdef
    have hC : 0 < C := P.lineScale_pos _ _
    have hCb : 0 < (1 - b) * C + b := by
      rcases hb₁.eq_or_lt with h | h
      · rw [h]; norm_num
      · nlinarith [mul_pos (sub_pos.2 h) hC]
    rcases le_or_gt |P.clock (q.1, q.2.1)| q.2.2 with h | h
    · obtain ⟨h₁, h₂⟩ := P.weights_of_le h
      have e : P.blendLine M β q =
          ((1 - b) * C + b) • M.turn (q.2.1, turnAtClock (P.clock (q.1, q.2.1)) q.2.2) +
            ((b * ((1 - (q.2.2 : ℝ)) * P.climb (q.1, q.2.1))) * M.along
              (M.turn (q.2.1, turnAtClock (P.clock (q.1, q.2.1)) q.2.2), q.2.1.1)) •
                Pi.single (Fin.last k) (1 : ℝ) := by
        simp only [blendLine, shearedTurn, line, direction, hr, hT, h₁, h₂, ← hb, ← hCdef,
          zero_smul, add_zero]
        module
      rw [e]
      exact shear_ne_zero M (q.2.1, _) hCb _
    · intro e
      set w := max 0 (1 - (q.2.2 : ℝ) / max (1 / 8) |P.clock (q.1, q.2.1)|) with hw
      have hw₀ : 0 ≤ w := le_max_left _ _
      have hw₁ : w ≤ 1 := max_le zero_le_one (sub_le_self _ (div_nonneg q.2.2.2.1 (by positivity)))
      set a := P.across (q.1, q.2.1) / P.scale (q.1, q.2.1) with hadef
      have hpos : 0 < 1 + w * (a - 1) := by
        have : 0 < a := div_pos ha (P.scale_pos _)
        nlinarith [mul_nonneg hw₀ this.le]
      have hco : 0 < (1 - b) * (C * (1 + w * (a - 1))) + b := by
        rcases hb₁.eq_or_lt with h | h
        · rw [h]; norm_num
        · nlinarith [mul_pos (sub_pos.2 h) (mul_pos hC hpos)]
      refine M.dotProduct_dir_ne_zero q.2.1 (dotProduct_self_eq_zero.2 (funext fun i ↦ ?_))
      have e' := congrFun e i.castSucc
      simp only [blendLine, shearedTurn, line, direction, hr, hT,
        turnAtClock_of_le (P.clock_mem _) h.le, M.turn_zero, acrossWeight, ← hb, ← hCdef, ← hw,
        ← hadef, DimensionOne.startVector, Pi.add_apply, Pi.smul_apply, Fin.snoc_castSucc,
        Pi.single_eq_of_ne (Fin.castSucc_ne_last i), smul_eq_mul, mul_zero, add_zero,
        Pi.zero_apply] at e'
      exact (mul_eq_zero.1 (show ((1 - b) * (C * (1 + w * (a - 1))) + b) * M.dir q.2.1.1 i = 0 by
        rw [← e']; ring)).resolve_left hco.ne'

/-- **The blended vectors are continuous.** -/
theorem continuous_blendLine {β : ExtSimplex l → ℝ} (hβ : Continuous β) :
    Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ P.blendLine M (β q.2.1) q := by
  have hp : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ (q.1, q.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have ht : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ (q.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hs : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ β q.2.1 :=
    hβ.comp (continuous_fst.comp continuous_snd)
  have hb : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ blendWeight (β q.2.1) :=
    continuous_subtype_val.comp (continuous_projIcc.comp (continuous_const.mul hs))
  have hr : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ blendReach (β q.2.1) :=
    continuous_const.sub (continuous_subtype_val.comp
      (continuous_projIcc.comp ((continuous_const.mul hs).sub continuous_const)))
  have hρ := hr.mul (P.continuous_clock.comp hp).abs
  have hT : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦
      M.turn (q.2.1, partClock (blendReach (β q.2.1)) (P.clock (q.1, q.2.1)) q.2.2) :=
    M.continuous_turn.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_projIcc.comp ((ht.sub hρ).div (continuous_const.sub hρ) fun q ↦ by
        have h₁ := blendReach_mem (β q.2.1)
        have h₂ : |P.clock (q.1, q.2.1)| ≤ 1 / 2 := P.clock_mem _
        show (1 : ℝ) - blendReach (β q.2.1) * |P.clock (q.1, q.2.1)| ≠ 0
        nlinarith [abs_nonneg (P.clock (q.1, q.2.1)), h₁.1, h₁.2])))
  have hclimb : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ P.climb (q.1, q.2.1) :=
    ((P.continuous_scale.mul (P.continuous_weight.mul P.continuous_clock)).congr
      fun q ↦ (P.climb_eq q).symm).comp hp
  exact ((continuous_const.sub hb).smul (P.continuous_line M)).add (hb.smul (hT.add
    ((((continuous_const.sub ht).mul hclimb).mul (M.continuous_along.comp (hT.prodMk
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))).smul continuous_const)))

/-- **They start at the velocity**, when the horizontal velocity is one. -/
theorem blendLine_zero (β τ : ℝ) (s : ExtSimplex l) (ha : P.across (τ, s) = 1) :
    P.blendLine M β (τ, s, 0) =
      Fin.snoc (α := fun _ ↦ ℝ) (M.dir s.1) (P.climb (τ, s)) := by
  have h0 : partClock (blendReach β) (P.clock (τ, s)) 0 = 0 :=
    projIcc_of_le_left zero_le_one (div_nonpos_of_nonpos_of_nonneg
      (by simpa using mul_nonneg (blendReach_mem β).1 (abs_nonneg _))
      (by nlinarith [P.clock_mem (τ, s), (blendReach_mem β).1, (blendReach_mem β).2,
        abs_nonneg (P.clock (τ, s))]))
  funext i
  simp only [blendLine, shearedTurn, P.line_zero, ha, one_smul, h0, M.turn_zero, M.along_val,
    Icc.coe_zero, sub_zero, one_mul, Fin.snoc_castSucc, div_self (M.dotProduct_dir_ne_zero s),
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  cases i using Fin.lastCases <;> simp [Fin.castSucc_ne_last] <;> ring

/-- **They end at the upward vector.** -/
theorem blendLine_one (β τ : ℝ) (s : ExtSimplex l) :
    P.blendLine M β (τ, s, 1) = Pi.single (Fin.last k) 1 := by
  have h1 : partClock (blendReach β) (P.clock (τ, s)) 1 = 1 :=
    projIcc_of_right_le zero_le_one (by
      rw [Icc.coe_one, div_self (by nlinarith [P.clock_mem (τ, s), (blendReach_mem β).1,
        (blendReach_mem β).2, abs_nonneg (P.clock (τ, s))])])
  rw [blendLine, P.line_one, shearedTurn, h1, M.turn_one]
  simp [← add_smul]

end PlanarTurning

namespace StageData

variable (D : StageData k l) {kk : Fin (k + 1) → ℕ} {I : ∀ i, IntSimplex (kk i) l}
  (hW : ∀ s : ExtSimplex l, D.straight s.1 = 1)

include hW in
/-- Straightened, the horizontal velocity is one. -/
theorem across_turning_of_straight (q : ℝ × ExtSimplex l) : D.turning.across q = 1 := by
  show deriv (D.stage q.2.1).across q.1 = 1
  rw [stage, hW, show (stageAt ⟨D.time q.2.1, D.time_mem q.2.1⟩ 1).across = id from
    funext fun τ ↦ (height_stageAt_one _ τ).2, deriv_id]

include hW in
/-- Straightened, the vertical velocity is the slope of the births. -/
theorem climb_of_straight (q : ℝ × ExtSimplex l) :
    D.turning.climb q = D.member.slope (q.1, q.2.1) := by
  have h : smoothTransition (2 * (1 : ℝ)) = 1 := smoothTransition.one_of_one_le (by norm_num)
  have h' : smoothTransition (2 * (1 : ℝ) - 1) = 1 := smoothTransition.one_of_one_le (by norm_num)
  show D.climb q = _
  rw [BirthPath.Data.slope_member, climb, stage, hW]
  simp only [stageAt, stageMix, stageCentre, stageFactor, zigSlope, h, h']
  ring

include hW in
/-- **Straightened, the points are those of the standard births.** -/
theorem path_of_straight (τ : ℝ) (s : ExtSimplex l) :
    D.path (τ, s.1) = D.member.curve.path (τ, s.1) := by
  funext i
  cases i using Fin.lastCases with
  | cast i =>
    rw [Member.curve_path_castSucc]
    simp only [path, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, acrossAt, stage, hW,
      (height_stageAt_one _ τ).2]
    rfl
  | last =>
    rw [Member.curve_path_last]
    simp only [path, Fin.snoc_last, heightAt, stage, offset, hW, (height_stageAt_one _ τ).1,
      smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * 1 - 1 by norm_num)]
    show D.sign * _ + _ = D.sign * _
    ring

variable (β : C(ExtSimplex l, ℝ))

variable (I) in
/-- The curves of the stages with blended turning vectors. -/
def blendCurve : OpenCurve I :=
  { D.curve I with
    line := fun q ↦ D.turning.blendLine D.member (β q.2.1) q
    continuousOn_line := (D.turning.continuous_blendLine D.member β.continuous).continuousOn
    line_ne_zero := fun q _ ↦ D.turning.blendLine_ne_zero D.member _ q
      (by rw [D.across_turning_of_straight hW]; exact one_pos)
    line_zero := fun v s _ ↦ by
      rw [D.turning.blendLine_zero D.member _ v s (D.across_turning_of_straight hW _)]
      show _ = fderiv ℝ D.path (v, s.1) (1, 0)
      rw [D.fderiv_path, show deriv (D.stage s.1).across v = 1 from
        D.across_turning_of_straight hW (v, s), one_smul]
      rfl
    line_one := fun v s _ ↦ D.turning.blendLine_one D.member _ v s }

/-- The blend is placed where the stages are. -/
theorem isPlaced_blendCurve (hI : (D.curve I).IsPlaced) : (D.blendCurve I hW β).IsPlaced :=
  ⟨hI.avoid, hI.transverse⟩

/-- **The marked families of the blend.** -/
def straightBlend (hI : (D.curve I).IsPlaced) : MarkedSimplex kk l where
  toTangSimplex := (D.blendCurve I hW β).tangle (D.isPlaced_blendCurve hW β hI)
  mark := ⟨fun q ↦ D.markAtPoint (fun i ↦ q.1.1 (Sum.inr i), q.1.2), by
    have h : Continuous D.markAtPoint := D.continuous_markFactor.smul
      ((D.contDiff_dir.continuous.comp
        (continuous_subtype_val.comp continuous_snd)).finSnoc continuous_const)
    exact h.comp ((continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ _).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val))⟩

/-- **Selecting intervals of the blend.** -/
theorem straightBlend_reindex {kk' : Fin (k + 1) → ℕ}
    (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1)) (hI : (D.curve I).IsPlaced)
    (hI' : (D.curve fun i ↦ (I i).reindex (g i)).IsPlaced) :
    (D.straightBlend hW β hI).reindex g = D.straightBlend hW β hI' :=
  MarkedSimplex.ext_mark ((D.blendCurve I hW β).tangle_reindex g (D.isPlaced_blendCurve hW β hI))
    fun _ _ _ ↦ rfl

/-- **The blend starts at the stages.** -/
theorem straightBlend_of_nonpos (hβ : ∀ s, β s ≤ 0) (hI : (D.curve I).IsPlaced) :
    D.straightBlend hW β hI = D.marked hI :=
  MarkedSimplex.ext_mark ((D.blendCurve I hW β).tangle_congr _ (D.curve I) hI rfl fun x _ t ↦
    congrArg (fun v ↦ ℝ ∙ v) (D.turning.blendLine_of_nonpos D.member (hβ x.2.2)
      (_, x.2.2, t))) fun _ _ _ ↦ rfl

/-- **The blend ends at the standard births.** -/
theorem straightBlend_of_one_le (hβ : ∀ s, 1 ≤ β s) (hI : (D.curve I).IsPlaced)
    (hI' : D.member.curve.IsPlaced I) :
    D.straightBlend hW β hI = D.toData.marked hI' := by
  have hM : (D.blendCurve I hW β).carrier = D.member.curve.carrier I := by
    ext x
    rw [Curve.mem_carrier_iff]
    refine and_congr Iff.rfl (exists_congr fun v ↦ ?_)
    show (v, x.2.2.1) ∈ univ ∧ x.2.1 = D.path (v, x.2.2.1) ↔ _
    rw [and_iff_right (mem_univ _), D.path_of_straight hW]
  refine MarkedSimplex.ext_mark (TangSimplex.ext_framing (PBordSimplex.ext rfl hM)
    fun s v hv hv' t ↦ ?_) fun q _ _ ↦ ?_
  · refine Curve.normalPlane_congr
      (hv := (D.blendCurve I hW β).boxVector_line_ne_zero (q := (v, s)) hv t)
      (hw := D.member.curve.boxVector_line_ne_zero _) (congrArg boxVector ?_)
    obtain ⟨-, τ, hτ⟩ := D.member.curve.mem_carrier_iff.1 hv'
    replace hτ : (fun i ↦ v (Sum.inr i)) = D.member.curve.path (τ, s.1) := hτ
    show D.turning.blendLine D.member (β s) ((D.blendCurve I hW β).coord
      (fun i ↦ v (Sum.inr i), s), s, t) = D.member.curve.line (D.member.curve.coord _, s, t)
    rw [hτ, D.member.curve.coord_path, ← D.path_of_straight hW, show (D.blendCurve I hW β).coord
      (D.path (τ, s.1), s) = τ from (D.blendCurve I hW β).coord_path (v := τ) trivial]
    exact D.turning.blendLine_of_one_le D.member (hβ s) (τ, s, t) (D.climb_of_straight hW (τ, s))
  · show D.markAtPoint (_, q.2) = D.sign • _
    simp only [markAtPoint, markFactor, hW,
      smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * 1 by norm_num)]
    ring_nf

/-- The blend has the points of the stages. -/
theorem hasPoints_straightBlend_iff (hI : (D.curve I).IsPlaced) (P : PointCondition k) :
    (D.straightBlend hW β hI).HasPoints P ↔ (D.marked hI).HasPoints P := by
  have hM : (D.straightBlend hW β hI).M = (D.marked hI).M :=
    show (D.blendCurve I hW β).carrier = (D.curve I).carrier from rfl
  have hm : ∀ x hx hx', (D.straightBlend hW β hI).markAt (x := x) hx =
      (D.marked hI).markAt (x := x) hx' := fun x _ _ ↦ by
    unfold MarkedSimplex.markAt straightBlend marked
    rfl
  refine ⟨fun h x hx hh ↦ ?_, fun h x hx hh ↦ ?_⟩
  · have e := h x (hM ▸ hx) (hM ▸ hh)
    rw [hm x (hM ▸ hx) hx, hM] at e
    exact e
  · have e := h x (hM ▸ hx) (hM ▸ hh)
    rw [← hm x hx (hM ▸ hx), ← hM] at e
    exact e

variable (D' : StageData k m) (f : Fin (m + 1) → Fin (l + 1))
  (hW' : ∀ s : ExtSimplex m, D'.straight s.1 = 1) (β' : C(ExtSimplex m, ℝ))

/-- **The blends commute with maps of vertices.** -/
theorem straightBlend_spatial (hI : (D.curve I).IsPlaced)
    (hI' : (D'.curve fun i ↦ (I i).spatial f).IsPlaced)
    (hB : ∀ s, D'.turns s = D.turns (ExtSimplex.map f s))
    (hT : ∀ s : ExtSimplex m, D'.time s.1 = D.time (ExtSimplex.map f s).1)
    (hβ : ∀ s, β' s = β (ExtSimplex.map f s)) :
    D'.straightBlend hW' β' hI' = (D.straightBlend hW β hI).spatial f := by
  have e := D.marked_spatial D' f hI hI' hB hT fun s ↦ (hW' s).trans (hW _).symm
  have hdir : ∀ s : ExtSimplex m, D'.dir s.1 = D.dir (ExtSimplex.map f s).1 := fun s ↦
    funext fun i ↦ by rw [D'.dir_val, D.dir_val, hB]
  have hsign : D'.sign = D.sign := by
    rw [D'.sign_eq (ExtSimplex.vertex 0), hB, ← D.sign_eq]
  have hstage : ∀ s : ExtSimplex m, D'.stage s.1 = D.stage (ExtSimplex.map f s).1 := fun s ↦ by
    simp only [stage, hT, hW, hW']
  have hturn : ∀ (s : ExtSimplex m) t, D'.member.turn (s, t) =
      D.member.turn (ExtSimplex.map f s, t) := fun s t ↦
    funext fun i ↦ congrArg (fun p : Turn 0 k × Bool ↦
      ((p.1.1 t : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i))) (hB s)
  refine MarkedSimplex.ext_mark (TangSimplex.ext_framing (PBordSimplex.ext rfl
    (congrArg (fun σ ↦ σ.M) e)) fun s v hv hv' t ↦ ?_) fun q h h' ↦ ?_
  · refine Curve.normalPlane_congr
      (hv := (D'.blendCurve _ hW' β').boxVector_line_ne_zero (q := (v, s)) hv t)
      (hw := (D.blendCurve I hW β).boxVector_line_ne_zero (q := (v, ExtSimplex.map f s)) hv' t)
      (congrArg boxVector ?_)
    obtain ⟨-, he⟩ := (D'.blendCurve (fun i ↦ (I i).spatial f) hW' β').coord_spec
      (x := (fun i ↦ v (Sum.inl i), fun i ↦ v (Sum.inr i), s)) hv
    set τ := (D'.blendCurve (fun i ↦ (I i).spatial f) hW' β').coord (fun i ↦ v (Sum.inr i), s)
    have hc : (D.blendCurve I hW β).coord (fun i ↦ v (Sum.inr i), ExtSimplex.map f s) = τ := by
      rw [show (fun i ↦ v (Sum.inr i)) = D.path (τ, (ExtSimplex.map f s).1) from by
        refine he.trans ?_
        show D'.path (τ, s.1) = _
        simp only [path, acrossAt, heightAt, offset, hdir, hsign, hstage, hW, hW']]
      exact (D.blendCurve I hW β).coord_path (s := ExtSimplex.map f s) trivial
    show D'.turning.blendLine D'.member (β' s) (τ, s, t) =
      D.turning.blendLine D.member (β (ExtSimplex.map f s)) (_, ExtSimplex.map f s, t)
    rw [hc, hβ]
    simp only [PlanarTurning.blendLine, PlanarTurning.shearedTurn, PlanarTurning.line,
      PlanarTurning.direction, turning, clockArg, thresholdAt, climb,
      DimensionOne.startVector, hstage, hsign, hturn, Member.along_val,
      show D'.member.dir s.1 = D.member.dir (ExtSimplex.map f s).1 from hdir s]
  · show D'.markAtPoint (_, q.2) = D.markAtPoint (_, ExtSimplex.map f q.2)
    simp only [markAtPoint, markFactor, hW, hW', hT, hsign, hdir, hstage, Member.along_val,
      show D'.member.dir q.2.1 = D.member.dir (ExtSimplex.map f q.2).1 from hdir q.2]
    rfl

end StageData

end TangleGeneral.DimensionOne

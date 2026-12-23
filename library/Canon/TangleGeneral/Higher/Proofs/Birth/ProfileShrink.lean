import Canon.Lemmas.TangleGeneral.SpanTilt
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightStar

/-!
# Shrinking the span of a profile

A profile with a maximum and a minimum moves straight to a cubic with the same value at its
inflection, which takes all values at most `D` away from it nearer than `S` and has both critical
values within `δ` of it.  Third derivatives stay positive, the descending part stays between the
critical values of the start and each level that was taken only rising is taken only rising.  So
the span over which the levels are taken shrinks to any width without a shear of the rows, and
the second derivative stays between zero and a multiple of the one at the start.

## Main definitions

* `TangleGeneral.Higher.steepCubic x₀ v S D δ`: the end of the move.
* `TangleGeneral.Higher.shrunkProfile g S D δ`: the profiles on the way.
* `TangleGeneral.Higher.IsShrinkRoom g P Q S D δ`: the hypotheses.

## Main results

* `TangleGeneral.Higher.steepCubic_reach`: the cubic takes the values near `v` near `x₀`.
* `TangleGeneral.Higher.IsShrinkRoom.deriv_pos_of_level`: levels which only rose still only rise.
* `TangleGeneral.Higher.IsShrinkRoom.second_mem_uIcc`: the range of the second derivative.
* `TangleGeneral.Higher.IsShrinkRoom.abs_rise_le`: a bound on the move.
-/

open Set
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

section Blend

variable {μ ν : ℝ → ℝ} {x₀ t X lo hi : ℝ}

/-- **Where a straight line of profiles descends** its values lie in each closed interval which
holds the values of both where they descend. -/
theorem IsInflectedProfile.blend_mem_of_deriv_nonpos (h : IsInflectedProfile μ x₀)
    (h' : IsInflectedProfile ν x₀) (hc : deriv μ x₀ ≤ 0) (hc' : deriv ν x₀ ≤ 0)
    (hμ : ∀ Y, deriv μ Y = 0 → μ Y ∈ Icc lo hi) (hν : ∀ Y, deriv ν Y = 0 → ν Y ∈ Icc lo hi)
    (ht : t ∈ Icc (0 : ℝ) 1) (hd : deriv (fun X ↦ (1 - t) * μ X + t * ν X) X ≤ 0) :
    (1 - t) * μ X + t * ν X ∈ Icc lo hi := by
  have key : ∀ ε > 0, (1 - t) * μ X + t * ν X ∈ Ioo (lo - ε) (hi + ε) := fun ε hε ↦
    (h.blend h' ht).mem_of_deriv_nonpos
      (fun Y hY ↦ h.blend_critical_mem h' hc hc'
        (fun Z hZ ↦ Icc_subset_Ioo (by linarith) (by linarith) (hμ Z hZ))
        (fun Z hZ ↦ Icc_subset_Ioo (by linarith) (by linarith) (hν Z hZ)) ht hY) hd
  exact ⟨le_of_forall_pos_le_add fun ε hε ↦ by linarith [(key ε hε).1],
    le_of_forall_pos_le_add fun ε hε ↦ (key ε hε).2.le⟩

end Blend

section Cubic

variable {x₀ v S D δ X : ℝ}

/-- The distance of the critical points of the cubic from its inflection. -/
def steepRadius (S D δ : ℝ) : ℝ :=
  S / 2 * (δ / (D + δ))

/-- **The cubic with value `v` at `x₀` which has crossed the values `v ± D` within `S` and whose
critical values are within `δ` of `v`.** -/
def steepCubic (x₀ v S D δ X : ℝ) : ℝ :=
  v + 12 * D / S ^ 3 * ((X - x₀) ^ 3 / 3 - steepRadius S D δ ^ 2 * (X - x₀))

/-- Its slope. -/
theorem hasDerivAt_steepCubic (x₀ v S D δ X : ℝ) : HasDerivAt (steepCubic x₀ v S D δ)
    (12 * D / S ^ 3 * ((X - x₀) ^ 2 - steepRadius S D δ ^ 2)) X := by
  refine ((((((hasDerivAt_id X).sub_const x₀).pow 3).div_const 3).sub
    (((hasDerivAt_id X).sub_const x₀).const_mul (steepRadius S D δ ^ 2))).const_mul
      (12 * D / S ^ 3) |>.const_add v).congr_deriv ?_
  simp

/-- Its second derivative. -/
theorem deriv_deriv_steepCubic (x₀ v S D δ X : ℝ) :
    deriv (deriv (steepCubic x₀ v S D δ)) X = 24 * D / S ^ 3 * (X - x₀) := by
  rw [funext fun Y ↦ (hasDerivAt_steepCubic x₀ v S D δ Y).deriv]
  refine ((((((hasDerivAt_id X).sub_const x₀).pow 2)).sub_const
    (steepRadius S D δ ^ 2)).const_mul (12 * D / S ^ 3)).deriv.trans ?_
  simp
  ring

/-- Its third derivative. -/
theorem iteratedDeriv_three_steepCubic (x₀ v S D δ X : ℝ) :
    iteratedDeriv 3 (steepCubic x₀ v S D δ) X = 24 * D / S ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    funext (deriv_deriv_steepCubic x₀ v S D δ)]
  simp

variable (hS : 0 < S) (hD : 0 < D) (hδ : 0 < δ)
include hS hD

/-- It has the inflection `x₀`. -/
theorem isInflectedProfile_steepCubic : IsInflectedProfile (steepCubic x₀ v S D δ) x₀ := by
  refine ⟨by unfold steepCubic; fun_prop, fun X ↦ ?_, ?_⟩
  · rw [iteratedDeriv_three_steepCubic]
    positivity
  · rw [deriv_deriv_steepCubic, sub_self, mul_zero]

include hδ

/-- The critical points are less than half the width away. -/
theorem steepRadius_mem : steepRadius S D δ ∈ Ioc 0 (S / 2) :=
  ⟨by unfold steepRadius; positivity,
    mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))⟩

/-- It descends at the inflection. -/
theorem deriv_steepCubic_self : deriv (steepCubic x₀ v S D δ) x₀ < 0 := by
  have h := (steepRadius_mem hS hD hδ).1
  rw [(hasDerivAt_steepCubic x₀ v S D δ x₀).deriv, sub_self]
  exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith)

/-- Its critical values are within `δ` of `v`. -/
theorem steepCubic_critical_mem (hX : deriv (steepCubic x₀ v S D δ) X = 0) :
    steepCubic x₀ v S D δ X ∈ Icc (v - δ) (v + δ) := by
  set r := δ / (D + δ) with hr
  have hr₀ : 0 ≤ r := by positivity
  have hr₁ : r ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hre : D * r ^ 3 ≤ δ :=
    calc D * r ^ 3 ≤ D * r := by
          gcongr
          calc r ^ 3 = r * r ^ 2 := by ring
            _ ≤ r * 1 := by gcongr; exact pow_le_one₀ hr₀ hr₁
            _ = r := mul_one r
      _ ≤ δ := by rw [hr, mul_div, div_le_iff₀ (by positivity)]; nlinarith
  rw [(hasDerivAt_steepCubic x₀ v S D δ X).deriv,
    mul_eq_zero_iff_left (by positivity), sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg] at hX
  have hrad : steepRadius S D δ = S / 2 * r := rfl
  constructor <;> rcases hX with hX | hX <;>
    simp only [steepCubic, hX, hrad] <;> field_simp <;>
      nlinarith [mul_nonneg hD.le (pow_nonneg hr₀ 3)]

/-- Off the width `S` it is `D` away from `v` and rises. -/
theorem steepCubic_outside (hX : S ≤ |X - x₀|) :
    ((X ≤ x₀ ∧ steepCubic x₀ v S D δ X ≤ v - D) ∨
      (x₀ ≤ X ∧ v + D ≤ steepCubic x₀ v S D δ X)) ∧
      0 < deriv (steepCubic x₀ v S D δ) X := by
  obtain ⟨hr₀, hr⟩ := steepRadius_mem hS hD hδ
  set y := |X - x₀| with hy
  have key : S ^ 3 / 12 ≤ y ^ 3 / 3 - steepRadius S D δ ^ 2 * y := by
    have : steepRadius S D δ ^ 2 ≤ S ^ 2 / 4 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 this) (abs_nonneg (X - x₀)),
      mul_nonneg (sub_nonneg.2 hX) (sq_nonneg y), mul_nonneg (sub_nonneg.2 hX) (sq_nonneg S),
      mul_nonneg (sub_nonneg.2 hX) (mul_nonneg (abs_nonneg (X - x₀)) hS.le)]
  have hD' : D ≤ 12 * D / S ^ 3 * (y ^ 3 / 3 - steepRadius S D δ ^ 2 * y) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left key (by positivity))
    field_simp
  refine ⟨?_, ?_⟩
  · rcases abs_choice (X - x₀) with e | e <;> rw [hy, e] at hD'
    · exact Or.inr ⟨by linarith [abs_nonneg (X - x₀)], by simp only [steepCubic]; linarith⟩
    · refine Or.inl ⟨by linarith [abs_nonneg (X - x₀)], ?_⟩
      simp only [steepCubic]
      nlinarith
  · rw [(hasDerivAt_steepCubic x₀ v S D δ X).deriv, ← sq_abs (X - x₀), ← hy]
    exact mul_pos (by positivity) (by nlinarith)

/-- **Its values less than `D` from `v` are taken within `S`.** -/
theorem steepCubic_reach (hX : steepCubic x₀ v S D δ X ∈ Ioo (v - D) (v + D)) :
    |X - x₀| < S := by
  by_contra! hle
  rcases (steepCubic_outside hS hD hδ hle).1 with ⟨-, h⟩ | ⟨-, h⟩
  exacts [h.not_gt hX.1, h.not_gt hX.2]

/-- A bound on a span. -/
theorem abs_steepCubic_sub_le {L : ℝ} (hX : |X - x₀| ≤ L) :
    |steepCubic x₀ v S D δ X - v| ≤ 12 * D / S ^ 3 * (L ^ 3 / 3 + S ^ 2 / 4 * L) := by
  obtain ⟨hr₀, hr⟩ := steepRadius_mem hS hD hδ
  rw [steepCubic, add_sub_cancel_left, abs_mul, abs_of_nonneg (a := 12 * D / S ^ 3) (by positivity)]
  gcongr
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    gcongr
  · rw [abs_mul, abs_pow, abs_of_pos hr₀]
    calc steepRadius S D δ ^ 2 * |X - x₀| ≤ (S / 2) ^ 2 * L := by gcongr
      _ = S ^ 2 / 4 * L := by ring

end Cubic

section Family

variable {E : Type*} {g : ℝ × E → ℝ} {P Q S D δ : E → ℝ}

/-- The cubic of a parameter. -/
def shrinkEnd (g : ℝ × E → ℝ) (S D δ : E → ℝ) (w : E) (X : ℝ) : ℝ :=
  steepCubic (spanInflection g w) (g (spanInflection g w, w)) (S w) (D w) (δ w) X

/-- **The profiles on the straight line to the cubics**, with the time as last parameter. -/
def shrunkProfile (g : ℝ × E → ℝ) (S D δ : E → ℝ) (z : ℝ × E × ℝ) : ℝ :=
  (1 - z.2.2) * g (z.1, z.2.1) + z.2.2 * shrinkEnd g S D δ z.2.1 z.1

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family rising at both ends of a span and descending inside, with a width inside the span and
a gap not above the distances of the critical values from the value at the inflection. -/
structure IsShrinkRoom (g : ℝ × E → ℝ) (P Q S D δ : E → ℝ) : Prop
    extends IsRisingSpan g P Q where
  /-- It descends somewhere in the span. -/
  descends : ∀ w, ∃ X ∈ Icc (P w) (Q w), deriv (fun Y ↦ g (Y, w)) X < 0
  /-- The width moves smoothly. -/
  contDiff_width : ContDiff ℝ ∞ S
  /-- The reach moves smoothly. -/
  contDiff_reach : ContDiff ℝ ∞ D
  /-- The gap moves smoothly. -/
  contDiff_gap : ContDiff ℝ ∞ δ
  /-- The width is positive. -/
  width_pos : ∀ w, 0 < S w
  /-- The reach is positive. -/
  reach_pos : ∀ w, 0 < D w
  /-- The gap is positive. -/
  gap_pos : ∀ w, 0 < δ w
  /-- The width stays in the span. -/
  width_le : ∀ w, P w ≤ spanInflection g w - S w ∧ spanInflection g w + S w ≤ Q w
  /-- The gap is not above the distances of the critical values. -/
  gap_le : ∀ w X, deriv (fun Y ↦ g (Y, w)) X = 0 →
    δ w ≤ |g (X, w) - g (spanInflection g w, w)|

namespace IsShrinkRoom

variable (h : IsShrinkRoom g P Q S D δ)
include h

/-- The second derivative changes its sign in the span. -/
theorem second_neg_pos (w : E) : iteratedDeriv 2 (fun X ↦ g (X, w)) (P w) < 0 ∧
    0 < iteratedDeriv 2 (fun X ↦ g (X, w)) (Q w) := by
  obtain ⟨X, hX, hd⟩ := h.descends w
  exact ⟨not_le.1 fun e ↦ ((h.deriv_le_of_ge e hX.1).trans hd.le).not_gt (h.rise_left w),
    not_le.1 fun e ↦ ((h.deriv_le_of_le e hX.2).trans hd.le).not_gt (h.rise_right w)⟩

/-- The profile has the inflection. -/
theorem isInflectedProfile (w : E) :
    IsInflectedProfile (fun X ↦ g (X, w)) (spanInflection g w) :=
  ⟨(h.contDiff_slice w).of_le (WithTop.coe_le_coe.2 le_top), fun X ↦ h.third X w, by
    simpa [iteratedDeriv_eq_iterate] using (h.spanInflection_spec (h.second_neg_pos w)).2⟩

/-- So has the end. -/
theorem isInflectedProfile_shrinkEnd (w : E) :
    IsInflectedProfile (shrinkEnd g S D δ w) (spanInflection g w) :=
  isInflectedProfile_steepCubic (h.width_pos w) (h.reach_pos w)

/-- Both descend there. -/
theorem deriv_inflection_neg (w : E) :
    deriv (fun X ↦ g (X, w)) (spanInflection g w) < 0 ∧
      deriv (shrinkEnd g S D δ w) (spanInflection g w) < 0 := by
  obtain ⟨X, -, hd⟩ := h.descends w
  exact ⟨((h.isInflectedProfile w).deriv_le X).trans_lt hd,
    deriv_steepCubic_self (h.width_pos w) (h.reach_pos w) (h.gap_pos w)⟩

/-- The profiles on the way have positive third derivative and the same inflection. -/
theorem isInflectedProfile_shrunkProfile (w : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsInflectedProfile (fun X ↦ shrunkProfile g S D δ (X, w, t)) (spanInflection g w) :=
  (h.isInflectedProfile w).blend (h.isInflectedProfile_shrinkEnd w) ht

/-- Their slopes. -/
theorem deriv_shrunkProfile (w : E) (t X : ℝ) :
    deriv (fun Y ↦ shrunkProfile g S D δ (Y, w, t)) X =
      (1 - t) * deriv (fun Y ↦ g (Y, w)) X + t * deriv (shrinkEnd g S D δ w) X :=
  congrFun ((h.isInflectedProfile w).deriv_blend (h.isInflectedProfile_shrinkEnd w) t) X

/-- At each time they descend at the inflection. -/
theorem deriv_shrunkProfile_inflection_neg (w : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (fun Y ↦ shrunkProfile g S D δ (Y, w, t)) (spanInflection g w) < 0 := by
  rw [h.deriv_shrunkProfile]
  exact (convex_Iio (0 : ℝ)) (h.deriv_inflection_neg w).1 (h.deriv_inflection_neg w).2
    (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- **Where they descend** their values are between two critical values of the start in the
span. -/
theorem exists_criticalValues {w : E} {t X : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hd : deriv (fun Y ↦ shrunkProfile g S D δ (Y, w, t)) X ≤ 0) :
    ∃ c₁ c₂, P w < c₁ ∧ c₁ < c₂ ∧ c₂ < Q w ∧ deriv (fun Y ↦ g (Y, w)) c₁ = 0 ∧
      deriv (fun Y ↦ g (Y, w)) c₂ = 0 ∧
      shrunkProfile g S D δ (X, w, t) ∈ Icc (g (c₂, w)) (g (c₁, w)) := by
  obtain ⟨⟨hPx, hxQ⟩, -⟩ := h.spanInflection_spec (h.second_neg_pos w)
  have hμ := h.isInflectedProfile w
  have hc := (h.deriv_inflection_neg w).1
  have hcont : Continuous (deriv fun Y ↦ g (Y, w)) := hμ.contDiff_deriv.continuous
  obtain ⟨a, ha, hda⟩ := intermediate_value_Ioo' hPx.le hcont.continuousOn ⟨hc, h.rise_left w⟩
  obtain ⟨b, hb, hdb⟩ := intermediate_value_Ioo hxQ.le hcont.continuousOn ⟨hc, h.rise_right w⟩
  have hlo : g (b, w) ≤ g (spanInflection g w, w) := hμ.le_of_critical hb.1.le hdb le_rfl
  have hhi : g (spanInflection g w, w) ≤ g (a, w) := hμ.ge_of_critical ha.2.le hda le_rfl
  refine ⟨a, b, ha.1, ha.2.trans hb.1, hb.2, hda, hdb,
    hμ.blend_mem_of_deriv_nonpos (h.isInflectedProfile_shrinkEnd w) hc.le
      (h.deriv_inflection_neg w).2.le (fun Y hY ↦ ?_) (fun Y hY ↦ ?_) ht hd⟩
  · rcases le_total (spanInflection g w) Y with hYx | hYx
    · exact ⟨hμ.le_of_critical hb.1.le hdb hYx,
        (hμ.le_of_critical hYx hY le_rfl).trans hhi⟩
    · exact ⟨hlo.trans (hμ.ge_of_critical hYx hY le_rfl),
        hμ.ge_of_critical ha.2.le hda hYx⟩
  · have hm := steepCubic_critical_mem (h.width_pos w) (h.reach_pos w) (h.gap_pos w) hY
    have h₁ := h.gap_le w a hda
    have h₂ := h.gap_le w b hdb
    rw [abs_of_nonneg (sub_nonneg.2 hhi)] at h₁
    rw [abs_of_nonpos (sub_nonpos.2 hlo)] at h₂
    exact ⟨(le_trans (by linarith) hm.1), hm.2.trans (by linarith)⟩

/-- **Levels which only rose still only rise.** -/
theorem deriv_pos_of_level {w : E} {t X : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {L : Set ℝ}
    (hrise : ∀ v ∈ L, ∀ Y ∈ Icc (P w) (Q w), g (Y, w) = v → 0 < deriv (fun Z ↦ g (Z, w)) Y)
    (hL : shrunkProfile g S D δ (X, w, t) ∈ L) :
    0 < deriv (fun Y ↦ shrunkProfile g S D δ (Y, w, t)) X := by
  by_contra! hle
  obtain ⟨c₁, c₂, hc₁, hc, hc₂, e₁, e₂, hv⟩ := h.exists_criticalValues ht hle
  exact Set.disjoint_left.1 (CobordismLow.Sites.disjoint_Icc_criticalValues
    ((h.contDiff_slice w).of_le (WithTop.coe_le_coe.2 le_top)) (fun Y ↦ h.third Y w) hc.le e₁ e₂
    (show Icc c₁ c₂ ⊆ Icc (P w) (Q w) from Icc_subset_Icc hc₁.le hc₂.le) hrise) hL hv

/-- Left of the span the values stay below each level above those of the start and of the
cubic, and rise where the start does. -/
theorem shrunkProfile_left {w : E} {t X L : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hX : X ≤ P w)
    (hg : g (X, w) ≤ L) (hd : 0 < deriv (fun Y ↦ g (Y, w)) X)
    (hL : g (spanInflection g w, w) - D w ≤ L) :
    shrunkProfile g S D δ (X, w, t) ≤ L ∧
      0 < deriv (fun Y ↦ shrunkProfile g S D δ (Y, w, t)) X := by
  have hS := h.width_pos w
  have habs : S w ≤ |X - spanInflection g w| := by
    rw [abs_of_nonpos] <;> linarith [(h.width_le w).1]
  obtain ⟨hv, hd'⟩ := steepCubic_outside (v := g (spanInflection g w, w)) hS (h.reach_pos w)
    (h.gap_pos w) habs
  obtain ⟨-, hv⟩ | ⟨hlt, -⟩ := hv
  · refine ⟨(convex_Iic L) hg (hv.trans hL) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t), ?_⟩
    rw [h.deriv_shrunkProfile]
    exact (convex_Ioi (0 : ℝ)) hd hd' (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  · linarith [(h.width_le w).1]

/-- Right of the span the values stay above each level below those of the start and of the
cubic, and rise where the start does. -/
theorem shrunkProfile_right {w : E} {t X L : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hX : Q w ≤ X)
    (hg : L ≤ g (X, w)) (hd : 0 < deriv (fun Y ↦ g (Y, w)) X)
    (hL : L ≤ g (spanInflection g w, w) + D w) :
    L ≤ shrunkProfile g S D δ (X, w, t) ∧
      0 < deriv (fun Y ↦ shrunkProfile g S D δ (Y, w, t)) X := by
  have hS := h.width_pos w
  have habs : S w ≤ |X - spanInflection g w| := by
    rw [abs_of_nonneg] <;> linarith [(h.width_le w).2]
  obtain ⟨hv, hd'⟩ := steepCubic_outside (v := g (spanInflection g w, w)) hS (h.reach_pos w)
    (h.gap_pos w) habs
  obtain ⟨hlt, -⟩ | ⟨-, hv⟩ := hv
  · linarith [(h.width_le w).2]
  · refine ⟨(convex_Ici L) hg (hL.trans hv) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t), ?_⟩
    rw [h.deriv_shrunkProfile]
    exact (convex_Ioi (0 : ℝ)) hd hd' (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- **At time one the values within the reach are taken within the width.** -/
theorem abs_sub_lt_width {w : E} {X : ℝ}
    (hX : shrunkProfile g S D δ (X, w, 1) ∈
      Ioo (g (spanInflection g w, w) - D w) (g (spanInflection g w, w) + D w)) :
    |X - spanInflection g w| < S w := by
  refine steepCubic_reach (v := g (spanInflection g w, w)) (h.width_pos w) (h.reach_pos w)
    (h.gap_pos w) ?_
  simpa [shrunkProfile, shrinkEnd] using hX

/-- **The second derivative stays between zero and the magnified one**, where the magnification
takes the part of the time of the third derivative of the cubic. -/
theorem second_mem_uIcc {w : E} {t a X : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hb : ∀ Y ∈ uIcc (spanInflection g w) X,
      t * (24 * D w / S w ^ 3) ≤ (t + a) * iteratedDeriv 3 (fun Z ↦ g (Z, w)) Y) :
    deriv (deriv fun Y ↦ shrunkProfile g S D δ (Y, w, t)) X ∈
      uIcc 0 ((1 + a) * deriv (deriv fun Y ↦ g (Y, w)) X) := by
  set x₀ := spanInflection g w
  set f := fun Y ↦ shrunkProfile g S D δ (Y, w, t)
  set μ := fun Y ↦ g (Y, w)
  have hμ := h.isInflectedProfile w
  have hf : IsInflectedProfile f x₀ := h.isInflectedProfile_shrunkProfile w ht
  have hdiff : ∀ {u : ℝ → ℝ}, IsInflectedProfile u x₀ → Differentiable ℝ (deriv (deriv u)) :=
    fun hu ↦ (ContDiff.deriv' (n := 1)
      (by simpa [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num] using hu.contDiff_deriv)).differentiable
        one_ne_zero
  let u := fun Y ↦ (1 + a) * deriv (deriv μ) Y - deriv (deriv f) Y
  have hu : ∀ Y, HasDerivAt u
      ((1 + a) * iteratedDeriv 3 μ Y - iteratedDeriv 3 f Y) Y := fun Y ↦ by
    have e : ∀ v : ℝ → ℝ, iteratedDeriv 3 v Y = deriv (deriv (deriv v)) Y := fun v ↦ by
      simp [iteratedDeriv_succ]
    rw [e, e]
    exact ((hdiff hμ Y).hasDerivAt.const_mul (1 + a)).sub (hdiff hf Y).hasDerivAt
  have hthird : ∀ Y ∈ uIcc x₀ X, iteratedDeriv 3 f Y ≤ (1 + a) * iteratedDeriv 3 μ Y := by
    intro Y hY
    have hν := (h.isInflectedProfile_shrinkEnd w).contDiff
    rw [show f = (fun Z ↦ (1 - t) * μ Z) + fun Z ↦ t * shrinkEnd g S D δ w Z from rfl,
      iteratedDeriv_add (contDiff_const.mul hμ.contDiff).contDiffAt
        (contDiff_const.mul hν).contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    rw [show iteratedDeriv 3 (shrinkEnd g S D δ w) Y = 24 * D w / S w ^ 3 from
      iteratedDeriv_three_steepCubic _ _ _ _ _ Y]
    linarith [hb Y hY]
  have hmono : MonotoneOn u (uIcc x₀ X) := monotoneOn_of_deriv_nonneg (convex_uIcc x₀ X)
    (fun Y _ ↦ (hu Y).continuousAt.continuousWithinAt)
    (fun Y _ ↦ (hu Y).differentiableAt.differentiableWithinAt) fun Y hY ↦ by
      rw [(hu Y).deriv]
      exact sub_nonneg.2 (hthird Y (interior_subset hY))
  have hu₀ : u x₀ = 0 := by
    simp only [u, hf.inflection, show deriv (deriv μ) x₀ = 0 from hμ.inflection, mul_zero, sub_zero]
  rcases le_total x₀ X with hX | hX
  · have h₁ := hf.strictMono_deriv_deriv.monotone hX
    have h₂ := hmono left_mem_uIcc right_mem_uIcc hX
    rw [hu₀] at h₂
    rw [hf.inflection] at h₁
    simp only [u] at h₂
    exact mem_uIcc.2 (Or.inl ⟨h₁, by linarith⟩)
  · have h₁ := hf.strictMono_deriv_deriv.monotone hX
    have h₂ := hmono right_mem_uIcc left_mem_uIcc hX
    rw [hu₀] at h₂
    rw [hf.inflection] at h₁
    simp only [u] at h₂
    exact mem_uIcc.2 (Or.inr ⟨by linarith, h₁⟩)

/-- **A bound on the move** at a point not further than `L` from the inflection. -/
theorem abs_rise_le {w : E} {t X L : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hX : |X - spanInflection g w| ≤ L) :
    |shrunkProfile g S D δ (X, w, t) - g (X, w)| ≤
      12 * D w / S w ^ 3 * (L ^ 3 / 3 + S w ^ 2 / 4 * L) +
        |g (X, w) - g (spanInflection g w, w)| := by
  rw [show shrunkProfile g S D δ (X, w, t) - g (X, w) =
    t * (shrinkEnd g S D δ w X - g (X, w)) by simp only [shrunkProfile]; ring, abs_mul,
    abs_of_nonneg ht.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans ?_
  refine (abs_sub_le _ (g (spanInflection g w, w)) _).trans (add_le_add ?_ (abs_sub_comm _ _).le)
  exact abs_steepCubic_sub_le (h.width_pos w) (h.reach_pos w) (h.gap_pos w) hX

variable [FiniteDimensional ℝ E]

/-- The inflection moves smoothly. -/
theorem contDiff_inflection : ContDiff ℝ ∞ (spanInflection g) :=
  contDiff_iff_contDiffAt.2 fun w ↦ h.contDiffAt_spanInflection (h.second_neg_pos w)

/-- **The profiles move smoothly.** -/
theorem contDiff_shrunkProfile : ContDiff ℝ ∞ (shrunkProfile g S D δ) := by
  have hw : ContDiff ℝ ∞ fun z : ℝ × E × ℝ ↦ z.2.1 := contDiff_fst.comp contDiff_snd
  have hx := h.contDiff_inflection.comp hw
  have hS := h.contDiff_width.comp hw
  have hD := h.contDiff_reach.comp hw
  have hδ := h.contDiff_gap.comp hw
  have hne : ∀ z : ℝ × E × ℝ, D z.2.1 + δ z.2.1 ≠ 0 := fun z ↦
    (add_pos (h.reach_pos _) (h.gap_pos _)).ne'
  refine ((contDiff_const.sub (contDiff_snd.comp contDiff_snd)).mul
    (h.smooth.comp (contDiff_fst.prodMk hw))).add ((contDiff_snd.comp contDiff_snd).mul
      ((h.smooth.comp (hx.prodMk hw)).add (((contDiff_const.mul hD).div (hS.pow 3)
        fun z ↦ pow_ne_zero 3 (h.width_pos _).ne').mul ((((contDiff_fst.sub hx).pow 3).div_const
          3).sub ((((hS.div_const 2).mul (hδ.div (hD.add hδ) hne)).pow 2).mul
            (contDiff_fst.sub hx))))))

end IsShrinkRoom

end Family

end TangleGeneral.Higher

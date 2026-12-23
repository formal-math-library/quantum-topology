import Canon.Knot.DiscStringLink.Milnor
import Canon.Lemmas.Links3.Analysis.SubMulAbs
import Canon.Lemmas.Links3.Braid.LoopArc
import Canon.Published3.Braid.CylinderStringLink
import Canon.Published3.Braid.SmoothIsotopy

/-!
# Tests for string links in the cylinder over a region of the plane

* Over the open unit disc these are the smooth string links of `DiscStringLink`.
* The strands of a smooth pure braid are a string link; there are string links of which an arc goes
  down for a while.
* Arcs that meet, end above a different point, leave the region or stop are not allowed.
-/

namespace Published3.CylinderStringLink

open Set
open scoped ContDiff

/-- Over the open unit disc these are the smooth string links of `DiscStringLink`. -/
theorem ball_iff {n : ℕ} {p : Fin n → ℂ} (hp : ∀ i, p i ∈ Metric.ball (0 : ℂ) 1)
    (L : Fin n → ℝ → ℂ × ℝ) :
    IsCylinderStringLink (Metric.ball 0 1) p L ↔ DiscStringLink.IsSmoothStringLink p L := by
  refine ⟨fun h => ⟨h.contDiffOn, h.derivWithin_ne_zero, fun i => ⟨h.apply_zero i, h.apply_one i⟩,
    fun i t ht => ⟨h.mem i t (Ioo_subset_Icc_self ht), h.height_mem i t ht⟩, h.injective⟩,
    fun h => ⟨h.1, h.2.1, fun i => (h.2.2.1 i).1, fun i => (h.2.2.1 i).2, fun i t ht => ?_,
      fun i t ht => (h.2.2.2.1 i t ht).2, h.2.2.2.2⟩⟩
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0, (h.2.2.1 i).1]
    exact hp i
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · rw [h1, (h.2.2.1 i).2]
    exact hp i
  · exact (h.2.2.2.1 i t ⟨h0, h1⟩).1

/-- The strands of a smooth pure braid form a string link. -/
theorem of_isSmoothBraid {ι : Type*} {U : Set ℂ} {P : ι → ℂ} {γ : ι → ℝ → ℂ}
    (h : IsSmoothBraid U P P γ) : IsCylinderStringLink U P fun i t => (γ i t, t) := by
  refine ⟨fun i => ((h.contDiff i).prodMk contDiff_id).contDiffOn, fun i t ht => ?_,
    fun i => Prod.ext (h.apply_zero i) rfl, fun i => Prod.ext (h.apply_one i) rfl,
    fun i t ht => h.mem t ht i, fun _ _ ht => ht, fun i j s hs t _ e => ?_⟩
  · have h1 : HasDerivAt (fun t => (γ i t, t)) (deriv (γ i) t, (1 : ℝ)) t :=
      (((h.contDiff i).differentiable (by simp)) t).hasDerivAt.prodMk (hasDerivAt_id t)
    rw [h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    exact fun e => one_ne_zero (congrArg Prod.snd e)
  · obtain rfl : s = t := congrArg Prod.snd e
    exact ⟨h.injective s hs (congrArg Prod.fst e), rfl⟩

/-- An arc of a string link may go down for a while. -/
theorem isCylinderStringLink_bend :
    IsCylinderStringLink (Metric.ball 0 1) (fun _ : Fin 1 => 0)
      fun _ => loopArc fun t => 8 * t ^ 3 - 12 * t ^ 2 + 5 * t := by
  have hh : ContDiff ℝ ∞ fun t : ℝ => 8 * t ^ 3 - 12 * t ^ 2 + 5 * t := by fun_prop
  refine ⟨fun _ => (contDiff_loopArc hh).contDiffOn, fun _ t => derivWithin_loopArc_ne_zero hh,
    fun _ => by simp [loopArc_zero], fun _ => by norm_num [loopArc_one],
    fun _ t => loopArc_fst_mem_ball, fun _ t ht => ⟨?_, ?_⟩, fun i j s _ t _ e =>
      ⟨Subsingleton.elim _ _, loopArc_injective (by norm_num) e⟩⟩
  · change 0 < 8 * t ^ 3 - 12 * t ^ 2 + 5 * t
    nlinarith [mul_pos ht.1 (show 0 < 8 * t ^ 2 - 12 * t + 5 by nlinarith [sq_nonneg (4 * t - 3)])]
  · change 8 * t ^ 3 - 12 * t ^ 2 + 5 * t < 1
    nlinarith [mul_pos (sub_pos.2 ht.2) (show 0 < 8 * t ^ 2 - 4 * t + 1 by
      nlinarith [sq_nonneg (4 * t - 1)])]

/-- It must not climb above the top. -/
theorem not_above (p : Fin 1 → ℂ) :
    ¬ IsCylinderStringLink univ p fun _ => loopArc fun t => 5 * t - 4 * t ^ 2 := by
  intro h
  have h1 := (h.height_mem 0 (1 / 2) ⟨by norm_num, by norm_num⟩).2
  norm_num [loopArc] at h1

/-- An arc whose curvature jumps is not smooth. -/
theorem not_jump (p : Fin 1 → ℂ) :
    ¬ IsCylinderStringLink univ p fun _ t => (((t - 1 / 2) * |t - 1 / 2| - t / 2 : ℝ), t) := by
  intro h
  have h1 := ((Complex.reCLM.contDiff.comp contDiff_fst).comp_contDiffOn ((h.contDiffOn 0).mono
    Ioo_subset_Icc_self)).add (contDiff_id.div_const (2 : ℝ)).contDiffOn
  exact not_contDiffOn_sub_mul_abs (c := 1 / 2) isOpen_Ioo ⟨by norm_num, by norm_num⟩
    (h1.congr fun t _ => by simp)

/-- Two arcs that meet half way and turn back do not form a string link. -/
theorem not_meet (p : Fin 2 → ℂ) :
    ¬ IsCylinderStringLink univ p fun i t => ((-1) ^ i.val * (1 - 2 * t) ^ 2, t) := by
  intro h
  have h1 := h.injective 0 1 (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    (by norm_num)
  exact absurd h1.1 (by decide)

/-- Two arcs that exchange their places do not form a string link. -/
theorem not_exchange (p : Fin 2 → ℂ) :
    ¬ IsCylinderStringLink univ p fun i t =>
      ((-1) ^ i.val * Complex.exp (Real.pi * t * Complex.I), t) := by
  intro h
  have h0 := congrArg Prod.fst (h.apply_zero 0)
  have h1 := congrArg Prod.fst (h.apply_one 0)
  simp at h0 h1
  rw [← h0] at h1
  norm_num at h1

/-- An arc must not leave the region. -/
theorem not_leave (p : Fin 1 → ℂ) :
    ¬ IsCylinderStringLink {0}ᶜ p fun _ t => ((1 - 2 * t) ^ 2, t) := fun h =>
  h.mem 0 (1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num)

/-- An arc must not stop on its way. -/
theorem not_stop (p : Fin 1 → ℂ) :
    ¬ IsCylinderStringLink univ p fun _ t => (0, 4 * t ^ 3 - 6 * t ^ 2 + 3 * t) := by
  intro h
  have h1 : HasDerivWithinAt (fun t : ℝ => ((0 : ℂ), 4 * t ^ 3 - 6 * t ^ 2 + 3 * t)) (0, 0)
      (Icc 0 1) (1 / 2) := by
    refine HasDerivAt.hasDerivWithinAt ((hasDerivAt_const _ _).prodMk ?_)
    exact ((((hasDerivAt_pow 3 _).const_mul 4).sub ((hasDerivAt_pow 2 _).const_mul 6)).add
      ((hasDerivAt_id _).const_mul 3)).congr_deriv (by norm_num)
  exact h.derivWithin_ne_zero 0 (1 / 2) ⟨by norm_num, by norm_num⟩
    (h1.derivWithin (uniqueDiffOn_Icc zero_lt_one _ ⟨by norm_num, by norm_num⟩))

end Published3.CylinderStringLink

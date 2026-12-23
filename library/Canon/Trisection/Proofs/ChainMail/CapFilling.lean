/-
Filling the star-shaped sublevels of maps of the plane near a multiple of the identity.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Filling a family of caps

A map of a disc of the plane that differs from a multiple of the identity by a map of small
Lipschitz constant and is small at the centre can be changed near the centre, without changing the
points where a gauge of its value is at least one, to be exactly the multiple there.  The changed
map is a bijection onto a larger set, so pulling back the star-shaped sublevel of the gauge fills
it by a disc, linearly near the centre, with the given directions on the boundary.

## Main results

* `HandleCalculus.ChainMail.exists_capFilling`.
-/

open Set Metric Filter Function Topology

noncomputable section

namespace HandleCalculus.ChainMail

/-- The cutoff: zero up to `1 / (8 * M)`, one from `1 / (4 * M)` on. -/
def capCutoff (M t : ℝ) : ℝ := max 0 (min 1 (8 * M * t - 1))

/-- The factor by which a point of the closed disc is pushed into the sublevel of the gauge:
`b` near the centre, the inverse of the gauge on the circle. -/
def capFactor (H : ℂ → ℝ) (m b : ℝ) (w : ℂ) : ℝ :=
  b + max 0 (2 * ‖w‖ - 1) * ((max (H w) (m / 2))⁻¹ - b / max ‖w‖ (1 / 2))

/-- The cutoff lies between zero and one. -/
theorem capCutoff_mem (M t : ℝ) : capCutoff M t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The cutoff is Lipschitz. -/
theorem abs_capCutoff_sub_le {M : ℝ} (hM : 0 ≤ M) (s t : ℝ) :
    |capCutoff M s - capCutoff M t| ≤ 8 * M * |s - t| := by
  have := abs_max_sub_max_le_max (0 : ℝ) (min 1 (8 * M * s - 1)) 0 (min 1 (8 * M * t - 1))
  have h2 := abs_min_sub_min_le_max (1 : ℝ) (8 * M * s - 1) 1 (8 * M * t - 1)
  rw [sub_self, abs_zero] at this h2
  rw [max_eq_right (abs_nonneg (min 1 (8 * M * s - 1) - min 1 (8 * M * t - 1)))] at this
  rw [max_eq_right (abs_nonneg (8 * M * s - 1 - (8 * M * t - 1)))] at h2
  calc |capCutoff M s - capCutoff M t| ≤ |8 * M * s - 1 - (8 * M * t - 1)| := this.trans h2
    _ = 8 * M * |s - t| := by
      rw [show 8 * M * s - 1 - (8 * M * t - 1) = 8 * M * (s - t) by ring, abs_mul,
        abs_of_nonneg (by positivity)]

section Solve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a R : ℝ} {δ : E → E}

/-- A multiple of the identity plus half as steep a map is bounded below. -/
theorem le_norm_perturbed (ha : 0 < a)
    (hδ : ∀ q ∈ closedBall (0 : E) R, ∀ q' ∈ closedBall 0 R, ‖δ q - δ q'‖ ≤ a / 2 * ‖q - q'‖)
    {q q' : E} (hq : q ∈ closedBall 0 R) (hq' : q' ∈ closedBall 0 R) :
    a / 2 * ‖q - q'‖ ≤ ‖a • q + δ q - (a • q' + δ q')‖ := by
  have h := norm_sub_norm_le (a • (q - q')) (-(δ q - δ q'))
  rw [norm_neg, sub_neg_eq_add, norm_smul, Real.norm_of_nonneg ha.le] at h
  rw [show a • q + δ q - (a • q' + δ q') = a • (q - q') + (δ q - δ q') by rw [smul_sub]; abel]
  linarith [hδ q hq q' hq']

/-- A multiple of the identity plus half as steep a map takes the values of the half ball. -/
theorem exists_perturbed_eq [CompleteSpace E] (ha : 0 < a) (hR : 0 ≤ R)
    (hδ : ∀ q ∈ closedBall (0 : E) R, ∀ q' ∈ closedBall 0 R, ‖δ q - δ q'‖ ≤ a / 2 * ‖q - q'‖)
    (h0 : δ 0 = 0) {z : E} (hz : ‖z‖ ≤ a * R / 2) :
    ∃ q ∈ closedBall 0 R, a • q + δ q = z := by
  set T : E → E := fun q => a⁻¹ • (z - δ q)
  have hT : MapsTo T (closedBall 0 R) (closedBall 0 R) := fun q hq => by
    have := hδ q hq 0 (mem_closedBall_self hR)
    rw [h0, sub_zero, sub_zero] at this
    rw [mem_closedBall_zero_iff] at hq ⊢
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_le_iff₀ ha]
    linarith [norm_sub_le z (δ q), mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ a / 2)]
  have hc : ContractingWith (1 / 2) (hT.restrict T (closedBall 0 R) (closedBall 0 R)) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply,
      dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg ha.le,
      inv_mul_le_iff₀ ha, show z - δ x - (z - δ y) = -(δ x - δ y) by abel, norm_neg]
    have := hδ x x.2 y y.2
    push_cast
    linarith
  obtain ⟨q, hq, hqf, -, -⟩ :=
    hc.exists_fixedPoint' isClosed_closedBall.isComplete hT (mem_closedBall_self hR)
      (edist_ne_top _ _)
  refine ⟨q, hq, ?_⟩
  have hqz : a • q = z - δ q := by
    rw [← smul_inv_smul₀ ha.ne' (z - δ q)]
    exact congrArg (a • ·) hqf.eq.symm
  rw [hqz, sub_add_cancel]

end Solve

section Radial

variable {H : ℂ → ℝ} {m M b : ℝ} (hHh : ∀ (t : ℝ) (z : ℂ), 0 ≤ t → H (t • z) = t * H z)
  (hm : 0 < m) (hH : ∀ z, m * ‖z‖ ≤ H z ∧ H z ≤ M * ‖z‖) (hb : 0 < b) (hbM : b * M ≤ 1 / 2)

/-- The factor is continuous. -/
theorem continuous_capFactor (hHc : Continuous H) (hm : 0 < m) (b : ℝ) :
    Continuous (capFactor H m b) := by
  unfold capFactor
  refine continuous_const.add ((by fun_prop : Continuous fun w : ℂ => max 0 (2 * ‖w‖ - 1)).mul ?_)
  exact ((hHc.max continuous_const).inv₀ fun w => (lt_max_of_lt_right (half_pos hm)).ne').sub
    (continuous_const.div (by fun_prop) fun w => (lt_max_of_lt_right one_half_pos).ne')

omit hHh hb hbM in
/-- The factor near the centre. -/
theorem capFactor_eq_of_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : capFactor H m b w = b := by
  rw [capFactor, max_eq_left (by linarith), zero_mul, add_zero]

include hm hH in
omit hHh hb hbM in
/-- The gauge of a pushed point outside half the disc. -/
theorem capFactor_mul_of_le {w : ℂ} (hw : 1 / 2 ≤ ‖w‖) :
    capFactor H m b w * H w = (1 - ‖w‖) * (b * H w / ‖w‖) + (2 * ‖w‖ - 1) := by
  have hw0 : 0 < ‖w‖ := by linarith
  have hH0 : 0 < H w := (mul_pos hm hw0).trans_le (hH w).1
  rw [capFactor, max_eq_right (by linarith),
    max_eq_left (show m / 2 ≤ H w from le_trans (by nlinarith) (hH w).1), max_eq_left hw]
  field_simp
  ring

include hm hH hb hbM in
omit hHh in
/-- A pushed point lies in the sublevel, on its boundary exactly from the circle. -/
theorem capFactor_spec {w : ℂ} (hw : ‖w‖ ≤ 1) :
    0 < capFactor H m b w ∧ capFactor H m b w * H w ≤ 1 ∧
      (‖w‖ < 1 → capFactor H m b w * H w < 1) ∧
      (‖w‖ = 1 → capFactor H m b w = (H w)⁻¹) := by
  rcases le_total ‖w‖ (1 / 2) with h | h
  · rw [capFactor_eq_of_le h]
    have : b * H w < 1 := by
      have h1 := mul_le_mul_of_nonneg_left (hH w).2 hb.le
      have h2 : b * M * ‖w‖ ≤ 1 / 2 * ‖w‖ := mul_le_mul_of_nonneg_right hbM (norm_nonneg w)
      linarith
    exact ⟨hb, this.le, fun _ => this, fun e => by linarith⟩
  have hw0 : 0 < ‖w‖ := by linarith
  have hH0 : 0 < H w := (mul_pos hm hw0).trans_le (hH w).1
  have hx : b * H w / ‖w‖ ≤ 1 / 2 := by
    rw [div_le_iff₀ hw0]
    have h1 := mul_le_mul_of_nonneg_left (hH w).2 hb.le
    have h2 : b * M * ‖w‖ ≤ 1 / 2 * ‖w‖ := mul_le_mul_of_nonneg_right hbM (norm_nonneg w)
    linarith
  have hx0 : 0 < b * H w / ‖w‖ := div_pos (mul_pos hb hH0) hw0
  have key := capFactor_mul_of_le (b := b) hm hH h
  have hle := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1 - ‖w‖ by linarith)
  have hpos : 0 < capFactor H m b w * H w := by
    rw [key]
    rcases hw.eq_or_lt with e | e
    · rw [e]; norm_num
    · linarith [mul_pos (show 0 < 1 - ‖w‖ by linarith) hx0]
  refine ⟨pos_of_mul_pos_left hpos hH0.le, by linarith, fun e => by linarith, fun e => ?_⟩
  exact eq_inv_of_mul_eq_one_left (by rw [key, e]; ring)

include hHh hm hH hb hbM in
/-- Pushing is one to one on the closed disc. -/
theorem capFactor_injOn :
    InjOn (fun w => capFactor H m b w • w) (closedBall 0 1) := by
  intro w hw w' hw' e
  rw [mem_closedBall_zero_iff] at hw hw'
  dsimp only at e
  obtain ⟨hs, -⟩ := capFactor_spec hm hH hb hbM hw
  obtain ⟨hs', -⟩ := capFactor_spec hm hH hb hbM hw'
  set s := capFactor H m b w with hsdef
  set s' := capFactor H m b w' with hsdef'
  -- the two points are on one ray
  have hw'eq : w' = (s / s') • w := by
    rw [div_eq_inv_mul, mul_smul, e, inv_smul_smul₀ hs'.ne']
  suffices h : ‖w‖ = ‖w'‖ by
    have h' : ‖w'‖ = s / s' * ‖w‖ := by
      rw [hw'eq, norm_smul, Real.norm_of_nonneg (div_pos hs hs').le]
    rcases eq_or_ne w 0 with rfl | h0
    · rw [hw'eq, smul_zero]
    · have h1 : s / s' = 1 := by
        rw [h] at h'
        exact (mul_eq_right₀ (h ▸ norm_ne_zero_iff.2 h0)).1 h'.symm
      rw [hw'eq, h1, one_smul]
  have hn : s * ‖w‖ = s' * ‖w'‖ := by
    have := congrArg norm e
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hs'.le] at this
  have hu : ∀ {u v : ℂ}, ‖u‖ ≤ 1 → ‖v‖ < ‖u‖ → (∃ r : ℝ, 0 ≤ r ∧ v = r • u) →
      capFactor H m b v * ‖v‖ < capFactor H m b u * ‖u‖ := by
    rintro u v hu hlt ⟨r, hr, rfl⟩
    have hu0 : 0 < ‖u‖ := (norm_nonneg _).trans_lt hlt
    have hH0 : 0 < H u := (mul_pos hm hu0).trans_le (hH u).1
    have hbu : b < ‖u‖ / H u := by
      rw [lt_div_iff₀ hH0]
      nlinarith [mul_le_mul_of_nonneg_left (hH u).2 hb.le]
    have hv : ‖r • u‖ = r * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hr]
    have main : ∀ z : ℂ, (∃ t : ℝ, 0 ≤ t ∧ z = t • u) → capFactor H m b z * ‖z‖ =
        b * ‖z‖ + max 0 (2 * ‖z‖ - 1) * (‖u‖ / H u - b) := by
      rintro z ⟨t, ht, rfl⟩
      rcases le_total ‖t • u‖ (1 / 2) with h | h
      · rw [capFactor_eq_of_le h, max_eq_left (by linarith), zero_mul, add_zero]
      · have ht0 : 0 < t := ht.lt_of_ne (by
          rintro rfl
          rw [zero_smul, norm_zero] at h
          linarith)
        have hz : 0 < ‖t • u‖ := by linarith
        rw [capFactor, max_eq_right (by linarith), max_eq_left (show m / 2 ≤ H (t • u) from
          le_trans (by nlinarith) (hH _).1), max_eq_left h, hHh t u ht, norm_smul,
          Real.norm_of_nonneg ht]
        field_simp
    rw [main _ ⟨r, hr, rfl⟩, main u ⟨1, zero_le_one, (one_smul ℝ u).symm⟩]
    nlinarith [mul_lt_mul_of_pos_left hlt hb, max_le_max (le_refl (0 : ℝ))
      (show 2 * ‖r • u‖ - 1 ≤ 2 * ‖u‖ - 1 by linarith)]
  rcases lt_trichotomy ‖w‖ ‖w'‖ with h | h | h
  · exact absurd hn (hu hw' h ⟨s' / s, (div_pos hs' hs).le, by
      rw [div_eq_inv_mul, mul_smul, ← e, inv_smul_smul₀ hs.ne']⟩).ne
  · exact h
  · exact absurd hn (hu hw h ⟨s / s', (div_pos hs hs').le, hw'eq⟩).ne'

include hHh hm hH hb hbM in
/-- Pushing takes every point of the sublevel. -/
theorem exists_capFactor_smul (hHc : Continuous H) {z : ℂ} (hz : H z ≤ 1) :
    ∃ w ∈ closedBall (0 : ℂ) 1, capFactor H m b w • w = z := by
  rcases eq_or_ne z 0 with rfl | h0
  · exact ⟨0, mem_closedBall_self zero_le_one, smul_zero _⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  set u := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := by simp [u, hn.ne']
  have hHu : 0 < H u := (mul_pos hm (hu.symm ▸ one_pos)).trans_le (hH u).1
  have hcont : Continuous fun t : ℝ => capFactor H m b (t • u) * t :=
    ((continuous_capFactor hHc hm b).comp (by fun_prop)).mul continuous_id
  obtain ⟨t, ht, htz⟩ : ‖z‖ ∈ (fun t : ℝ => capFactor H m b (t • u) * t) '' Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one hcont.continuousOn ⟨by simp, ?_⟩
    rw [one_smul, (capFactor_spec hm hH hb hbM hu.le).2.2.2 hu, mul_one,
      le_inv_comm₀ hn hHu]
    rw [show z = ‖z‖ • u by simp [u, hn.ne'], hHh _ _ hn.le] at hz
    exact (le_inv_mul_iff₀ hn).2 hz |>.trans_eq (mul_one _)
  refine ⟨t • u, mem_closedBall_zero_iff.2 ?_, ?_⟩
  · rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht.1]
    exact ht.2
  · rw [smul_smul, show capFactor H m b (t • u) * t = ‖z‖ from htz]
    simp [u, hn.ne']

end Radial

/-- **Filling a family of caps.** -/
theorem exists_capFilling {H : ℂ → ℝ} (hHc : Continuous H)
    (hHh : ∀ (t : ℝ) (z : ℂ), 0 ≤ t → H (t • z) = t * H z) {m M : ℝ} (hm : 0 < m)
    (hH : ∀ z, m * ‖z‖ ≤ H z ∧ H z ≤ M * ‖z‖) {a : Circle → ℝ} (hac : Continuous a)
    (ha : ∀ θ, 0 < a θ) {R η : ℝ} (hR : 0 < R) (haR : ∀ θ, 4 * (1 / m + 1) ≤ R * a θ)
    (hη : 0 ≤ η) (hη1 : η * (3 + 8 * M) ≤ 1 / 2)
    {G : Circle × ℂ → ℂ} (hG : ContinuousOn G {p | ‖p.2‖ ≤ R}) (hG0 : ∀ θ, ‖G (θ, 0)‖ ≤ η)
    (hGl : ∀ θ, ∀ q ∈ closedBall (0 : ℂ) R, ∀ q' ∈ closedBall 0 R,
      ‖(G (θ, q) - G (θ, q')) - a θ • (q - q')‖ ≤ η * a θ * ‖q - q'‖) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ ∈ Ioc 0 κ₀, ∃ F : Circle × ℂ → ℂ, ContinuousOn F {p | ‖p.2‖ ≤ 1} ∧
      (∀ θ, InjOn (fun w => F (θ, w)) (closedBall 0 1)) ∧
      (∀ θ, (fun w => F (θ, w)) '' closedBall 0 1 = {q ∈ closedBall 0 R | H (G (θ, q)) ≤ 1}) ∧
      (∀ θ w, ‖w‖ = 1 → G (θ, F (θ, w)) = (H w)⁻¹ • w) ∧
      (∀ θ w, ‖w‖ < 1 → H (G (θ, F (θ, w))) < 1) ∧ (∀ θ, F (θ, 0) = 0) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ θ w, ‖w‖ < r → F (θ, w) = κ • w := by
  have hmM : m ≤ M := by
    have := (hH 1).1.trans (hH 1).2
    simpa using this
  have hM : 0 < M := hm.trans_le hmM
  have hR0 := hR.le
  -- the changed map
  set χ : Circle → ℂ → ℝ := fun θ q => capCutoff M (a θ * ‖q‖)
  set δ : Circle → ℂ → ℂ := fun θ q => χ θ q • (G (θ, q) - a θ • q)
  have hE : ∀ θ, ∀ q ∈ closedBall (0 : ℂ) R, ‖G (θ, q) - a θ • q‖ ≤ η * (1 + a θ * ‖q‖) :=
    fun θ q hq => by
      have h := hGl θ q hq 0 (mem_closedBall_self hR0)
      rw [sub_zero, sub_right_comm] at h
      have := norm_le_norm_add_norm_sub' (G (θ, q) - a θ • q) (G (θ, 0))
      linarith [hG0 θ]
  have hδ : ∀ θ, ∀ q ∈ closedBall (0 : ℂ) R, ∀ q' ∈ closedBall 0 R,
      ‖δ θ q - δ θ q'‖ ≤ a θ / 2 * ‖q - q'‖ := fun θ => by
    suffices key : ∀ q ∈ closedBall (0 : ℂ) R, ∀ q' ∈ closedBall 0 R, ‖q'‖ ≤ ‖q‖ →
        ‖δ θ q - δ θ q'‖ ≤ a θ / 2 * ‖q - q'‖ by
      intro q hq q' hq'
      rcases le_total ‖q'‖ ‖q‖ with h | h
      · exact key q hq q' hq' h
      · rw [norm_sub_rev (δ θ q), norm_sub_rev q]
        exact key q' hq' q hq h
    intro q hq q' hq' hle
    have hd : δ θ q - δ θ q' = χ θ q • ((G (θ, q) - G (θ, q')) - a θ • (q - q')) +
        (χ θ q - χ θ q') • (G (θ, q') - a θ • q') := by
      simp only [δ, smul_sub, sub_smul]
      abel
    have h1 : |χ θ q| * ‖(G (θ, q) - G (θ, q')) - a θ • (q - q')‖ ≤ η * a θ * ‖q - q'‖ := by
      rw [abs_of_nonneg (capCutoff_mem M _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (capCutoff_mem M _).2).trans
        (hGl θ q hq q' hq')
    have h2 : |χ θ q - χ θ q'| * ‖G (θ, q') - a θ • q'‖ ≤
        η * (2 + 8 * M) * a θ * ‖q - q'‖ := by
      rcases le_total (a θ * ‖q'‖) (1 / (4 * M)) with h | h
      · have hq1 : ‖G (θ, q') - a θ • q'‖ ≤ η * (1 + 1 / (4 * M)) :=
          (hE θ q' hq').trans (mul_le_mul_of_nonneg_left (by linarith) hη)
        have hq2 : |χ θ q - χ θ q'| ≤ 8 * M * (a θ * ‖q - q'‖) :=
          (abs_capCutoff_sub_le hM.le _ _).trans (by
            rw [← mul_sub, abs_mul, abs_of_pos (ha θ)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (abs_norm_sub_norm_le q q') (ha θ).le) (by positivity))
        calc |χ θ q - χ θ q'| * ‖G (θ, q') - a θ • q'‖
            ≤ 8 * M * (a θ * ‖q - q'‖) * (η * (1 + 1 / (4 * M))) :=
              mul_le_mul hq2 hq1 (norm_nonneg _) (by have := (ha θ).le; positivity)
          _ = η * (2 + 8 * M) * a θ * ‖q - q'‖ := by field_simp; ring
      · have h' : 1 / (4 * M) ≤ a θ * ‖q‖ := h.trans (mul_le_mul_of_nonneg_left hle (ha θ).le)
        have e : ∀ t, 1 / (4 * M) ≤ t → capCutoff M t = 1 := fun t ht => by
          rw [div_le_iff₀ (by positivity)] at ht
          rw [capCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]
        simp only [χ, e _ h, e _ h', sub_self, abs_zero, zero_mul]
        have := (ha θ).le
        positivity
    have h3 := mul_le_mul_of_nonneg_right hη1
      (mul_nonneg (ha θ).le (norm_nonneg (q - q')))
    rw [hd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have hδsmall : ∀ θ q, a θ * ‖q‖ ≤ 1 / (8 * M) → δ θ q = 0 := fun θ q h => by
    rw [le_div_iff₀ (by positivity)] at h
    simp only [δ, χ, capCutoff, max_eq_left ((min_le_right _ _).trans
      (by linarith : 8 * M * (a θ * ‖q‖) - 1 ≤ 0)), zero_smul]
  have hδ0 : ∀ θ, δ θ 0 = 0 := fun θ => hδsmall θ 0 (by rw [norm_zero, mul_zero]; positivity)
  -- it agrees where the gauge of either value is at least one
  have hsame : ∀ θ, ∀ q ∈ closedBall (0 : ℂ) R, a θ • q + δ θ q = G (θ, q) ∨
      H (G (θ, q)) < 1 ∧ H (a θ • q + δ θ q) < 1 := fun θ q hq => by
    rcases le_total (1 / (4 * M)) (a θ * ‖q‖) with h | h
    · left
      rw [div_le_iff₀ (by positivity)] at h
      simp only [δ, χ, capCutoff, min_eq_left (by linarith : (1 : ℝ) ≤ 8 * M * (a θ * ‖q‖) - 1),
        max_eq_right zero_le_one, one_smul]
      abel
    · right
      have h4 : M * (1 / (4 * M)) = 1 / 4 := by field_simp
      have hMη : M * η ≤ 1 / 16 := by nlinarith [mul_nonneg hη hM.le]
      have b1 : ‖G (θ, q) - a θ • q‖ ≤ η * (1 + 1 / (4 * M)) :=
        (hE θ q hq).trans (mul_le_mul_of_nonneg_left (by linarith) hη)
      have b2 : ‖a θ • q‖ ≤ 1 / (4 * M) := by rwa [norm_smul, Real.norm_of_nonneg (ha θ).le]
      have b3 : ‖δ θ q‖ ≤ η * (1 + 1 / (4 * M)) := by
        simp only [δ]
        rw [norm_smul, Real.norm_of_nonneg (capCutoff_mem M _).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (capCutoff_mem M _).2).trans b1
      have key : ∀ z : ℂ, ‖z‖ ≤ 1 / (4 * M) + η * (1 + 1 / (4 * M)) → H z < 1 := fun z hz => by
        have := (hH z).2.trans (mul_le_mul_of_nonneg_left hz hM.le)
        have e : M * (η * (1 + 1 / (4 * M))) = M * η + η / 4 := by field_simp
        rw [mul_add, h4, e] at this
        linarith
      refine ⟨key _ ?_, key _ ((norm_add_le _ _).trans (by linarith))⟩
      have := norm_le_norm_add_norm_sub' (G (θ, q)) (a θ • q)
      linarith
  -- the bound of `κ`
  obtain ⟨θ₁, -, hθ₁⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hac.continuousOn
  refine ⟨(1 : ℝ) / (2 * M * a θ₁), one_div_pos.2 (mul_pos (by positivity) (ha θ₁)),
    fun κ hκ => ?_⟩
  have hb : ∀ θ, 0 < a θ * κ := fun θ => mul_pos (ha θ) hκ.1
  have hbM : ∀ θ, a θ * κ * M ≤ 1 / 2 := fun θ => by
    have h1 : a θ * κ ≤ a θ₁ * (1 / (2 * M * a θ₁)) :=
      mul_le_mul (hθ₁ (mem_univ θ)) hκ.2 hκ.1.le (ha θ₁).le
    rw [show a θ₁ * (1 / (2 * M * a θ₁)) = 1 / (2 * M) by field_simp [(ha θ₁).ne']] at h1
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hsol : ∀ θ w, ‖w‖ ≤ 1 → ∃ q ∈ closedBall (0 : ℂ) R,
      a θ • q + δ θ q = capFactor H m (a θ * κ) w • w := fun θ w hw => by
    refine exists_perturbed_eq (ha θ) hR0 (hδ θ) (hδ0 θ) ?_
    obtain ⟨hs, hs1, -⟩ := capFactor_spec hm hH (hb θ) (hbM θ) hw
    have h1 : capFactor H m (a θ * κ) w * (m * ‖w‖) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hH w).1 hs.le).trans hs1
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    have h2 : capFactor H m (a θ * κ) w * ‖w‖ ≤ 1 / m := by
      rw [le_div_iff₀ hm]
      linarith
    have := haR θ
    have := one_div_pos.2 hm
    linarith
  choose! sol hsolR hsolE using hsol
  refine ⟨fun p => sol p.1 p.2, ?_, fun θ w hw w' hw' e => ?_, fun θ => ?_, fun θ w hw => ?_,
    fun θ w hw => ?_, fun θ => ?_, ?_⟩
  · -- continuity
    intro p hp
    have hq := hsolR p.1 p.2 hp
    set q₀ := sol p.1 p.2
    set Φ : Circle × ℂ → ℂ := fun x =>
      capFactor H m (a x.1 * κ) x.2 • x.2 - (a x.1 • q₀ + δ x.1 q₀)
    have hΦc : ContinuousOn Φ {x | ‖x.2‖ ≤ 1} := by
      have hf : Continuous fun x : Circle × ℂ => capFactor H m (a x.1 * κ) x.2 := by
        unfold capFactor
        refine ((hac.comp continuous_fst).mul continuous_const).add
          ((by fun_prop : Continuous fun x : Circle × ℂ => max 0 (2 * ‖x.2‖ - 1)).mul ?_)
        exact (((hHc.comp continuous_snd).max continuous_const).inv₀
          fun x => (lt_max_of_lt_right (half_pos hm)).ne').sub
          (((hac.comp continuous_fst).mul continuous_const).div (by fun_prop)
            fun x => (lt_max_of_lt_right one_half_pos).ne')
      have hGq : ContinuousOn (fun x : Circle × ℂ => G (x.1, q₀)) {x | ‖x.2‖ ≤ 1} :=
        hG.comp (by fun_prop) fun x _ => mem_closedBall_zero_iff.1 hq
      have hχ : Continuous fun x : Circle × ℂ => capCutoff M (a x.1 * ‖q₀‖) := by
        unfold capCutoff
        have := hac.comp (continuous_fst (X := Circle) (Y := ℂ))
        fun_prop
      exact ((hf.smul continuous_snd).continuousOn).sub
        ((((hac.comp continuous_fst).smul continuous_const).continuousOn).add
          (hχ.continuousOn.smul (hGq.sub
            (((hac.comp continuous_fst).smul continuous_const).continuousOn))))
    have hΦ0 : Φ p = 0 := by
      simp only [Φ, q₀]
      rw [hsolE p.1 p.2 hp, sub_self]
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun x : Circle × ℂ => 2 / a x.1 * ‖Φ x‖)
        (𝓝[{x | ‖x.2‖ ≤ 1}] p) (𝓝 0) := by
      have h := (((continuous_const (y := (2 : ℝ))).div (hac.comp continuous_fst)
        fun x => (ha x.1).ne').continuousAt.continuousWithinAt).mul (hΦc p hp).norm
      simp only [ContinuousWithinAt, Pi.mul_apply, hΦ0, norm_zero, mul_zero] at h
      exact h
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h := le_norm_perturbed (ha x.1) (hδ x.1) (hsolR x.1 x.2 hx) hq
    rw [hsolE x.1 x.2 hx] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (ha x.1)]
    linarith
  · have h1 := hsolE θ w (mem_closedBall_zero_iff.1 hw)
    rw [show sol θ w = sol θ w' from e, hsolE θ w' (mem_closedBall_zero_iff.1 hw')] at h1
    exact capFactor_injOn hHh hm hH (hb θ) (hbM θ) hw hw' h1.symm
  · ext q
    simp only [mem_image, mem_closedBall_zero_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hq := hsolR θ w hw
      refine ⟨mem_closedBall_zero_iff.1 hq, ?_⟩
      rcases hsame θ _ hq with h | h
      · rw [← h, hsolE θ w hw]
        obtain ⟨hs, hs1, -⟩ := capFactor_spec hm hH (hb θ) (hbM θ) hw
        rwa [hHh _ _ hs.le]
      · exact h.1.le
    · rintro ⟨hq, hq1⟩
      have hq' := mem_closedBall_zero_iff.2 hq
      have : H (a θ • q + δ θ q) ≤ 1 := by
        rcases hsame θ q hq' with h | h
        · rwa [h]
        · exact h.2.le
      obtain ⟨w, hw, hwe⟩ := exists_capFactor_smul hHh hm hH (hb θ) (hbM θ) hHc this
      rw [mem_closedBall_zero_iff] at hw
      refine ⟨w, hw, ?_⟩
      have h := le_norm_perturbed (ha θ) (hδ θ) (hsolR θ w hw) hq'
      rw [hsolE θ w hw, hwe, sub_self, norm_zero] at h
      exact sub_eq_zero.1 (norm_le_zero_iff.1
        (nonpos_of_mul_nonpos_right h (by linarith [ha θ])))
  · have hq := hsolR θ w hw.le
    obtain ⟨hs, -, -, hs1⟩ := capFactor_spec hm hH (hb θ) (hbM θ) hw.le
    show G (θ, sol θ w) = _
    rcases hsame θ _ hq with h | h
    · rw [← h, hsolE θ w hw.le, hs1 hw]
    · exfalso
      have h2 := h.2
      rw [hsolE θ w hw.le, hHh _ _ hs.le, hs1 hw,
        inv_mul_cancel₀ ((mul_pos hm (hw.symm ▸ one_pos)).trans_le (hH w).1).ne'] at h2
      exact lt_irrefl _ h2
  · have hq := hsolR θ w hw.le
    obtain ⟨hs, -, hs1, -⟩ := capFactor_spec hm hH (hb θ) (hbM θ) hw.le
    show H (G (θ, sol θ w)) < 1
    rcases hsame θ _ hq with h | h
    · rw [← h, hsolE θ w hw.le, hHh _ _ hs.le]
      exact hs1 hw
    · exact h.1
  · have h0 : ‖(0 : ℂ)‖ ≤ 1 := by simp
    have h := le_norm_perturbed (ha θ) (hδ θ) (hsolR θ 0 h0) (mem_closedBall_self hR0)
    simp only [hsolE θ 0 h0, hδ0, smul_zero, add_zero, sub_zero, norm_zero] at h
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h (by linarith [ha θ]))
  · refine ⟨1 / 4, by norm_num, fun θ w hw => ?_⟩
    have hw1 : ‖w‖ ≤ 1 := by linarith
    have hn : ‖κ • w‖ = κ * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hκ.1.le]
    have h8 : a θ * ‖κ • w‖ ≤ 1 / (8 * M) := by
      rw [hn, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul (hbM θ) hw.le (norm_nonneg w) (by norm_num)]
    have hR' : κ • w ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, hn]
      refine le_of_mul_le_mul_left ?_ (ha θ)
      have e1 : 1 / (8 * M) ≤ 1 / m := by
        gcongr
        linarith
      rw [hn] at h8
      have := haR θ
      have := one_div_pos.2 hm
      linarith
    have h := le_norm_perturbed (ha θ) (hδ θ) (hsolR θ w hw1) hR'
    rw [hsolE θ w hw1, capFactor_eq_of_le (by linarith), hδsmall θ _ h8, add_zero, mul_smul,
      sub_self, norm_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1
      (nonpos_of_mul_nonpos_right h (by linarith [ha θ])))

end HandleCalculus.ChainMail

end

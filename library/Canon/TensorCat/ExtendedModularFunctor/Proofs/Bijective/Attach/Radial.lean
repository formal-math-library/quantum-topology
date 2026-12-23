/-
The radial moves of the plane by which a band is attached along a circle.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Radial moves for attaching a band

Multiplying the plane by `16` on the unit disc, and by less and less up to the radius `31`, from
where on nothing moves, makes room for the band `1 ≤ |z| ≤ 16` about a circle.  A second move
carries the band between the radii `1 / 16` and `1` onto the one between `1` and `16`; outside it
agrees with the first move and inside with its inverse read through `z ↦ 1 / z`, so that it moves
nothing within the radius `1 / 31`.

## Main definitions

* `BordismPresentation.ModularFunctor.squeezeFactor`, `bandFactor`: the two factors.
* `BordismPresentation.ModularFunctor.radialMove c t`: the part `t` of the move by the factor `c`.

## Main results

* `BordismPresentation.ModularFunctor.bijective_radialMove`.
* `BordismPresentation.ModularFunctor.bandFactor_inv`: the reflected inverse.
-/

open Set Function

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The factor which makes room for the band: `16` up to the radius `1`, then
`1 / 2 + 31 / (2ρ)` up to the radius `31`, then `1`. -/
def squeezeFactor (ρ : ℝ) : ℝ :=
  max 1 (1 / 2 + 31 / (2 * max 1 ρ))

/-- The factor which carries the band between `1 / 16` and `1` to the one between `1` and
`16`. -/
def bandFactor (ρ : ℝ) : ℝ :=
  min (squeezeFactor ρ) (max 1 (max (1 / 16) (2 - 31 * ρ))⁻¹)

/-- The part `t` of the radial move by the factor `c`. -/
def radialMove (c : ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  ((1 - t) + t * c ‖z‖) • z

theorem one_le_squeezeFactor (ρ : ℝ) : 1 ≤ squeezeFactor ρ :=
  le_max_left _ _

theorem squeezeFactor_of_le_one {ρ : ℝ} (h : ρ ≤ 1) : squeezeFactor ρ = 16 := by
  rw [squeezeFactor, max_eq_left h]
  norm_num

theorem squeezeFactor_le (ρ : ℝ) : squeezeFactor ρ ≤ 16 := by
  refine max_le (by norm_num) ?_
  have h : 31 / (2 * max 1 ρ) ≤ 31 / 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [le_max_left (1 : ℝ) ρ])
  linarith

theorem squeezeFactor_of_ge {ρ : ℝ} (h : 31 ≤ ρ) : squeezeFactor ρ = 1 := by
  refine max_eq_left ?_
  have h' : 31 / (2 * max 1 ρ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [le_max_right 1 ρ]
  linarith

theorem squeezeFactor_of_mem {ρ : ℝ} (h : ρ ∈ Icc (1 : ℝ) 31) :
    squeezeFactor ρ = 1 / 2 + 31 / (2 * ρ) := by
  rw [squeezeFactor, max_eq_right h.1, max_eq_right]
  have h' : 1 / 2 ≤ 31 / (2 * ρ) := by
    rw [le_div_iff₀ (by linarith [h.1])]
    linarith [h.2]
  linarith

theorem continuous_squeezeFactor : Continuous squeezeFactor := by
  refine continuous_const.max
    (continuous_const.add (continuous_const.div (by fun_prop) fun ρ => ?_))
  have := le_max_left (1 : ℝ) ρ
  linarith

theorem strictMonoOn_mul_squeezeFactor :
    StrictMonoOn (fun ρ => ρ * squeezeFactor ρ) (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  simp only [squeezeFactor, mul_max_of_nonneg _ _ (mem_Ici.1 hx),
    mul_max_of_nonneg _ _ (mem_Ici.1 hy), mul_one]
  have key : ∀ v : ℝ, 0 ≤ v → v * (1 / 2 + 31 / (2 * max 1 v)) = v / 2 + 31 / 2 * min 1 v := by
    intro v _
    rcases le_total v 1 with h | h
    · rw [max_eq_left h, min_eq_right h]; ring
    · rw [max_eq_right h, min_eq_left h]
      field_simp
  rw [key x hx, key y hy]
  exact max_lt_max hxy (by linarith [min_le_min_left (1 : ℝ) hxy.le])

theorem one_le_bandFactor (ρ : ℝ) : 1 ≤ bandFactor ρ :=
  le_min (one_le_squeezeFactor ρ) (le_max_left _ _)

theorem continuous_bandFactor : Continuous bandFactor :=
  continuous_squeezeFactor.min (continuous_const.max
    ((continuous_const.max (by fun_prop)).inv₀ fun ρ =>
      ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left (1 / 16 : ℝ) _))))

theorem strictMonoOn_mul_bandFactor : StrictMonoOn (fun ρ => ρ * bandFactor ρ) (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  simp only [bandFactor, mul_min_of_nonneg _ _ (mem_Ici.1 hx), mul_min_of_nonneg _ _ (mem_Ici.1 hy),
    mul_max_of_nonneg _ _ (mem_Ici.1 hx), mul_max_of_nonneg _ _ (mem_Ici.1 hy), mul_one]
  have hpos : 0 < max (1 / 16 : ℝ) (2 - 31 * y) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine min_lt_min (strictMonoOn_mul_squeezeFactor hx hy hxy) (max_lt_max hxy ?_)
  refine (mul_le_mul_of_nonneg_left (inv_anti₀ hpos ?_) hx).trans_lt
    (mul_lt_mul_of_pos_right hxy (inv_pos.2 hpos))
  exact max_le_max le_rfl (by linarith)

theorem bandFactor_of_one_le {ρ : ℝ} (h : 1 ≤ ρ) : bandFactor ρ = squeezeFactor ρ := by
  rw [bandFactor, max_eq_left (show 2 - 31 * ρ ≤ 1 / 16 by linarith)]
  exact min_eq_left ((squeezeFactor_le ρ).trans (by norm_num))

theorem bandFactor_of_mem {ρ : ℝ} (h : ρ ∈ Icc (1 / 16 : ℝ) 1) : bandFactor ρ = 16 := by
  rw [bandFactor, max_eq_left (show 2 - 31 * ρ ≤ 1 / 16 by linarith [h.1]),
    squeezeFactor_of_le_one h.2]
  norm_num

theorem bandFactor_of_le {ρ : ℝ} (h : ρ ≤ 1 / 31) : bandFactor ρ = 1 := by
  rw [bandFactor, squeezeFactor_of_le_one (by linarith),
    max_eq_right (show (1 : ℝ) / 16 ≤ 2 - 31 * ρ by linarith), max_eq_left, min_eq_right]
  · norm_num
  · exact inv_le_one_of_one_le₀ (by linarith)

theorem bandFactor_of_ge {ρ : ℝ} (h : 31 ≤ ρ) : bandFactor ρ = 1 := by
  rw [bandFactor_of_one_le (by linarith), squeezeFactor_of_ge h]

/-- **Inside, the move of the band is the inverse of the squeeze, read through `z ↦ 1 / z`.** -/
theorem bandFactor_inv {r : ℝ} (hr : 1 ≤ r) :
    bandFactor (r * squeezeFactor r)⁻¹ = squeezeFactor r := by
  rcases le_total 31 r with h | h
  · rw [squeezeFactor_of_ge h, mul_one, bandFactor_of_le]
    rw [one_div]
    exact inv_anti₀ (by norm_num) h
  · have hs := squeezeFactor_of_mem ⟨hr, h⟩
    have hσ : r * squeezeFactor r = (r + 31) / 2 := by rw [hs]; field_simp
    have hd : 2 - 31 * ((r + 31) / 2)⁻¹ = 2 * r / (r + 31) := by field_simp; ring
    have h1 : 1 / 16 ≤ 2 * r / (r + 31) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have h2 : (2 * r / (r + 31))⁻¹ = squeezeFactor r := by rw [hs]; field_simp
    rw [bandFactor, hσ, squeezeFactor_of_le_one (inv_le_one_of_one_le₀ (by linarith)), hd,
      max_eq_right h1, h2, max_eq_right (one_le_squeezeFactor r),
      min_eq_right (squeezeFactor_le r)]

variable {c : ℝ → ℝ}

theorem continuous_radialMove (hc : Continuous c) :
    Continuous fun p : ℝ × ℂ => radialMove c p.1 p.2 := by
  unfold radialMove
  fun_prop

@[simp]
theorem radialMove_zero (c : ℝ → ℝ) (z : ℂ) : radialMove c 0 z = z := by
  simp [radialMove]

theorem radialMove_one (c : ℝ → ℝ) (z : ℂ) : radialMove c 1 z = c ‖z‖ • z := by
  simp [radialMove]

theorem radialMove_of_eq_one (t : ℝ) {z : ℂ} (h : c ‖z‖ = 1) : radialMove c t z = z := by
  simp [radialMove, h]

/-- **A radial move which stretches strictly is bijective at every stage.** -/
theorem bijective_radialMove (hc : Continuous c) (h1 : ∀ ρ, 1 ≤ c ρ) {R : ℝ}
    (hR : ∀ ρ, R ≤ ρ → c ρ = 1) (hmono : StrictMonoOn (fun ρ => ρ * c ρ) (Ici (0 : ℝ))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Bijective (radialMove c t) := by
  set s : ℝ → ℝ := fun ρ => (1 - t) + t * c ρ with hs
  have hs1 : ∀ ρ, 1 ≤ s ρ := fun ρ => by
    simp only [hs]
    nlinarith [h1 ρ, ht.1]
  have hnorm : ∀ z, ‖radialMove c t z‖ = ‖z‖ * s ‖z‖ := fun z => by
    rw [radialMove, norm_smul, Real.norm_of_nonneg (zero_le_one.trans (hs1 ‖z‖)), mul_comm]
  have hmono' : StrictMonoOn (fun ρ => ρ * s ρ) (Ici (0 : ℝ)) := by
    intro x hx y hy hxy
    rcases ht.1.eq_or_lt with rfl | ht0
    · simpa [hs] using hxy
    · simp only [hs]
      nlinarith [mul_lt_mul_of_pos_left (hmono hx hy hxy) ht0, ht.2]
  refine ⟨fun z w h => ?_, fun w => ?_⟩
  · have e : ‖z‖ = ‖w‖ := hmono'.injOn (norm_nonneg z) (norm_nonneg w)
      ((hnorm z).symm.trans ((congrArg norm h).trans (hnorm w)))
    rw [radialMove, radialMove, e] at h
    exact smul_right_injective ℂ (zero_lt_one.trans_le (hs1 ‖w‖)).ne' h
  · obtain ⟨ρ, hρ, he⟩ : ∃ ρ ∈ Icc 0 (max R ‖w‖), ρ * s ρ = ‖w‖ := by
      refine intermediate_value_Icc ((norm_nonneg w).trans (le_max_right _ _))
        (Continuous.continuousOn (by fun_prop)) ⟨by simp, ?_⟩
      simp [hs, hR _ (le_max_left R ‖w‖)]
    have hs0 : 0 < s ρ := zero_lt_one.trans_le (hs1 ρ)
    refine ⟨(s ρ)⁻¹ • w, ?_⟩
    have hn : ‖(s ρ)⁻¹ • w‖ = ρ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le), ← he]
      field_simp
    rw [radialMove, hn]
    exact smul_inv_smul₀ hs0.ne' w

end BordismPresentation.ModularFunctor

end

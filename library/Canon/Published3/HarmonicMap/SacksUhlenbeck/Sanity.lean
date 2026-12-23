import Canon.Lemmas.Riemannian.Surgery.Width.EntropyPoincare
import Canon.Published3.HarmonicMap.EnergyDensity.Sanity
import Canon.Published3.HarmonicMap.SacksUhlenbeck
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Tests for the perturbed energy of Sacks and Uhlenbeck

* The identity of the round sphere has the energy density `1` and `E_α = 4 π 3 ^ α`.
* A constant map has the area of the surface as its perturbed energy, for every `α`.
* For `α = 1` the perturbed energy is the area plus twice the Dirichlet energy.
* The perturbed energy does not depend on the isothermal coordinate, and increases with `α`.
* It depends on the metric of the surface, and not only on its conformal class.
* The normalised densities `((1 + 2 e) ^ α - 1) / (2 α)` of `Riemannian.Width`.
-/

namespace Published3.HarmonicMap.SacksUhlenbeckSanity

open MeasureTheory EnergyDensitySanity
open scoped ENNReal Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → E →L[ℝ] E →L[ℝ] ℝ}
  {σ : ℂ → ℝ} {u : ℂ → E} {z : ℂ} {α β : ℝ} {Ω : Set ℂ}

/-! ### The round sphere -/

/-- The round metric in the stereographic coordinate. -/
noncomputable def roundFactor (z : ℂ) : ℝ :=
  4 / (1 + Complex.normSq z) ^ 2

/-- The round metric is positive. -/
theorem roundFactor_pos (z : ℂ) : 0 < roundFactor z :=
  Riemannian.Width.roundDensity_pos z

/-- Example. The identity of the round sphere has the energy density `1`. -/
theorem surfaceEnergyDensity_id (z : ℂ) :
    surfaceEnergyDensity roundFactor (fun x => roundFactor x • innerSL ℝ) id z = 1 := by
  have h := energyDensity_add_conj (hasDerivAt_id z) (hasDerivAt_const z (0 : ℂ))
  simp only [id, map_zero, add_zero, norm_one, norm_zero] at h
  rw [surfaceEnergyDensity, energyDensity_smul, id, show (id : ℂ → ℂ) = fun z => z from rfl, h]
  simp [(roundFactor_pos z).ne']

/-- Value. The identity of the round sphere, whose area is `4 π`, has `|du|² = 2` and therefore the
perturbed energy `4 π 3 ^ α`. -/
theorem perturbedEnergy_id (α : ℝ) :
    perturbedEnergy roundFactor (fun x => roundFactor x • innerSL ℝ) α Set.univ id =
      ENNReal.ofReal (4 * π * 3 ^ α) := by
  simp only [perturbedEnergy, perturbedDensity, surfaceEnergyDensity_id, Measure.restrict_univ]
  norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_const_mul]
  · rw [show ∫ z, roundFactor z = 4 * π from Riemannian.Width.integral_roundDensity, mul_comm]
  · exact Riemannian.Width.integrable_roundDensity.const_mul _
  · exact .of_forall fun z => mul_nonneg (by positivity) (roundFactor_pos z).le

/-! ### Constant maps and the exponent one -/

/-- Value. A constant map has the area of the surface as its perturbed energy. -/
theorem perturbedEnergy_const (σ : ℂ → ℝ) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (α : ℝ) (Ω : Set ℂ) (p : E) :
    perturbedEnergy σ G α Ω (fun _ => p) = ∫⁻ z in Ω, ENNReal.ofReal (σ z) := by
  simp [perturbedEnergy, perturbedDensity, surfaceEnergyDensity, energyDensity]

/-- The energy density is not negative. -/
theorem surfaceEnergyDensity_nonneg (hσ : ∀ z, 0 < σ z) (hG : ∀ x v, 0 ≤ G x v v) (u : ℂ → E)
    (z : ℂ) : 0 ≤ surfaceEnergyDensity σ G u z :=
  div_nonneg (div_nonneg (add_nonneg (hG _ _) (hG _ _)) zero_le_two) (hσ z).le

/-- Property. For `α = 1` the perturbed energy is the area of the surface plus twice the Dirichlet
energy, which does not depend on `σ`. -/
theorem perturbedEnergy_one (hσ : ∀ z, 0 < σ z) (hm : Measurable σ) (hG : ∀ x v, 0 ≤ G x v v)
    (Ω : Set ℂ) (u : ℂ → E) :
    perturbedEnergy σ G 1 Ω u = (∫⁻ z in Ω, ENNReal.ofReal (σ z)) +
      2 * ∫⁻ z in Ω, ENNReal.ofReal (energyDensity G u z) := by
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_add_left hm.ennreal_ofReal]
  refine lintegral_congr fun z => ?_
  have h : 0 ≤ energyDensity G u z := div_nonneg (add_nonneg (hG _ _) (hG _ _)) zero_le_two
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (hσ z).le (by positivity), perturbedDensity, surfaceEnergyDensity,
    Real.rpow_one]
  congr 1
  field_simp [(hσ z).ne']

/-- Property. The perturbed energy increases with `α`. -/
theorem perturbedEnergy_mono (hσ : ∀ z, 0 < σ z) (hG : ∀ x v, 0 ≤ G x v v) (h : α ≤ β)
    (Ω : Set ℂ) (u : ℂ → E) : perturbedEnergy σ G α Ω u ≤ perturbedEnergy σ G β Ω u := by
  refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ?_ h) (hσ z).le
  linarith [surfaceEnergyDensity_nonneg hσ hG u z]

/-! ### Isothermal coordinates -/

/-- Property. The energy density does not depend on the isothermal coordinate: in the coordinate
`z` with `w (z)` as the old one, the metric is `σ (w z) |w' z|² |dz|²`. -/
theorem surfaceEnergyDensity_comp {w w' : ℂ → ℂ} (hs : ∀ x v v', G x v v' = G x v' v)
    (hw : HasDerivAt w (w' z) z) (h0 : w' z ≠ 0) (hu : DifferentiableAt ℝ u (w z)) :
    surfaceEnergyDensity (fun z => ‖w' z‖ ^ 2 * σ (w z)) G (u ∘ w) z =
      surfaceEnergyDensity σ G u (w z) := by
  have h : ‖w' z‖ ^ 2 ≠ 0 := by simpa using h0
  rw [surfaceEnergyDensity, energyDensity_comp hs hw hu, mul_div_mul_left _ _ h,
    surfaceEnergyDensity]

/-- Property. The perturbed energy does not depend on the isothermal coordinate. -/
theorem perturbedEnergy_comp {w w' : ℂ → ℂ} (hs : ∀ x v v', G x v v' = G x v' v)
    (hΩ : MeasurableSet Ω) (hw : ∀ z ∈ Ω, HasDerivAt w (w' z) z) (hi : Set.InjOn w Ω)
    (h0 : ∀ z ∈ Ω, w' z ≠ 0) (hu : ∀ z ∈ Ω, DifferentiableAt ℝ u (w z)) :
    perturbedEnergy (fun z => ‖w' z‖ ^ 2 * σ (w z)) G α Ω (u ∘ w) =
      perturbedEnergy σ G α (w '' Ω) u := by
  rw [perturbedEnergy, perturbedEnergy, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hΩ
    (fun z hz => ((hw z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hi]
  refine setLIntegral_congr_fun hΩ fun z hz => ?_
  have hd : ((ContinuousLinearMap.toSpanSingleton ℂ (w' z)).restrictScalars ℝ).det =
      ‖w' z‖ ^ 2 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
      LinearMap.det_restrictScalars]
    simp [Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]
  rw [hd, abs_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity), perturbedDensity,
    perturbedDensity, surfaceEnergyDensity_comp hs (hw z hz) (h0 z hz) (hu z hz)]
  congr 1
  ring

/-- Value. The identity of the plane, with the metric `c |dz|²` in the domain and the flat metric in
the target, has the energy density `1 / c`. -/
theorem surfaceEnergyDensity_plane (c : ℝ) (z : ℂ) :
    surfaceEnergyDensity (fun _ => c) (fun _ => innerSL ℝ) (fun z : ℂ => z) z = 1 / c := by
  have h := energyDensity_add_conj (hasDerivAt_id z) (hasDerivAt_const z (0 : ℂ))
  simp only [id, map_zero, add_zero, norm_one, norm_zero] at h
  rw [surfaceEnergyDensity, h]
  norm_num

/-- Value. The same map has the perturbed density `(1 + 2 / c) ^ α`. -/
theorem perturbedDensity_plane (c α : ℝ) (z : ℂ) :
    perturbedDensity (fun _ => c) (fun _ => innerSL ℝ) α (fun z : ℂ => z) z = (1 + 2 / c) ^ α := by
  rw [perturbedDensity, surfaceEnergyDensity_plane, mul_one_div]

/-- Value. The inclusion of the unit disc with the metric `c |dz|²` into the plane has the perturbed
energy `π c (1 + 2 / c) ^ α`. -/
theorem perturbedEnergy_disc {c : ℝ} (hc : 0 < c) (α : ℝ) :
    perturbedEnergy (fun _ => c) (fun _ => innerSL ℝ) α (Metric.ball 0 1) (fun z : ℂ => z) =
      ENNReal.ofReal (π * c * (1 + 2 / c) ^ α) := by
  simp only [perturbedEnergy, perturbedDensity_plane, setLIntegral_const, Complex.volume_ball]
  have h1 : ENNReal.ofReal 1 ^ 2 * (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal π := by
    rw [ENNReal.ofReal_one, one_pow, one_mul, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [h1, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Non-example. The perturbed energy is not an invariant of the conformal class of the surface: for
`α = 2` it changes if the metric of the unit disc is doubled. -/
theorem perturbedEnergy_ne :
    perturbedEnergy (fun _ => 1) (fun _ => innerSL ℝ) 2 (Metric.ball 0 1) (fun z : ℂ => z) ≠
      perturbedEnergy (fun _ => 2) (fun _ => innerSL ℝ) 2 (Metric.ball 0 1) (fun z : ℂ => z) := by
  rw [perturbedEnergy_disc one_pos, perturbedEnergy_disc two_pos, Ne,
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
  norm_num
  intro h
  linarith [Real.pi_pos]

/-! ### The normalised densities -/

/-- Property. The normalised density `((1 + 2 e) ^ α - 1) / (2 α)` of a map of the round sphere,
with the energy density `e`. -/
theorem perturb_eq (α : ℝ) (u : ℂ → E) (z : ℂ) :
    Riemannian.Width.perturb α (Riemannian.Width.roundEnergyDensity G u z) =
      (perturbedDensity roundFactor G α u z - 1) / (2 * α) :=
  rfl

/-- Property. The normalised energy of a map of the round sphere of finite perturbed energy is
`(E_α - 4 π) / (2 α)`. -/
theorem perturbedEnergy_eq (hG : ∀ x v, 0 ≤ G x v v)
    (hu : Integrable fun z => perturbedDensity roundFactor G α u z * roundFactor z) :
    Riemannian.Width.perturbedEnergy G α u =
      ((perturbedEnergy roundFactor G α Set.univ u).toReal - 4 * π) / (2 * α) := by
  have h0 (z : ℂ) : 0 ≤ perturbedDensity roundFactor G α u z * roundFactor z :=
    mul_nonneg (Real.rpow_nonneg
      (by linarith [surfaceEnergyDensity_nonneg roundFactor_pos hG u z]) _) (roundFactor_pos z).le
  rw [perturbedEnergy, Measure.restrict_univ,
    ← integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hu.1,
    ← Riemannian.Width.integral_roundDensity,
    ← integral_sub hu Riemannian.Width.integrable_roundDensity, ← integral_div]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change roundFactor z * ((perturbedDensity roundFactor G α u z - 1) / (2 * α)) =
    (perturbedDensity roundFactor G α u z * roundFactor z - roundFactor z) / (2 * α)
  ring

end Published3.HarmonicMap.SacksUhlenbeckSanity

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Two angles on the circle

The angle in `(-π, π]` and the one in `(0, 2π]`: each is smooth, and inverse to the exponential,
away from one point.
-/

noncomputable section

open Real Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Plumbing

/-- The angle in `(-π, π]`. -/
def angle (z : Circle) : ℝ := Complex.arg z

/-- The angle in `(0, 2π]`. -/
def angle' (z : Circle) : ℝ := π + angle (Circle.exp π * z)

lemma exp_angle (z : Circle) : Circle.exp (angle z) = z := Circle.exp_arg z

lemma angle_mem (z : Circle) : angle z ∈ Ioc (-π) π :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

lemma angle_exp {θ : ℝ} (h : |θ| < π) : angle (Circle.exp θ) = θ :=
  Circle.arg_exp (abs_lt.1 h).1 (abs_lt.1 h).2.le

lemma angle_one : angle 1 = 0 := by simp [angle]

lemma angle'_mem (z : Circle) : angle' z ∈ Ioc 0 (2 * π) := by
  obtain ⟨h1, h2⟩ := angle_mem (Circle.exp π * z)
  constructor <;> unfold angle' <;> linarith

lemma exp_angle' (z : Circle) : Circle.exp (angle' z) = z := by
  rw [angle', Circle.exp_add, exp_angle, ← mul_assoc, ← Circle.exp_add, ← two_mul,
    Circle.exp_two_pi, one_mul]

lemma angle'_exp {θ : ℝ} (h : θ ∈ Ioo 0 (2 * π)) : angle' (Circle.exp θ) = θ := by
  rw [angle', ← Circle.exp_add, show Circle.exp (π + θ) = Circle.exp (θ - π) from
    Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩,
    angle_exp (abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩)]
  ring

lemma angle'_of_pos {z : Circle} (h : 0 < angle z) : angle' z = angle z := by
  conv_lhs => rw [← exp_angle z]
  exact angle'_exp ⟨h, by linarith [(angle_mem z).2, pi_pos]⟩

lemma angle'_of_neg {z : Circle} (h : angle z < 0) : angle' z = angle z + 2 * π := by
  conv_lhs => rw [← exp_angle z, show Circle.exp (angle z) = Circle.exp (angle z + 2 * π) from
    Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩]
  exact angle'_exp ⟨by linarith [(angle_mem z).1, pi_pos], by linarith⟩

lemma angle'_one : angle' 1 = 2 * π := by
  rw [angle', mul_one]
  simp [angle]
  ring

/-- An angle at most `r` from zero has cosine at least `cos r`, and conversely. -/
lemma cos_le_re_iff {z : Circle} {r : ℝ} (hr : r ∈ Icc 0 π) :
    cos r ≤ (z : ℂ).re ↔ |angle z| ≤ r := by
  obtain ⟨h1, h2⟩ := angle_mem z
  have habs : |angle z| ∈ Icc 0 π := ⟨abs_nonneg _, abs_le.2 ⟨h1.le, h2⟩⟩
  have hre : (z : ℂ).re = cos (angle z) := by
    conv_lhs => rw [← exp_angle z, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rw [hre, ← cos_abs (angle z)]
  exact strictAntiOn_cos.le_iff_ge hr habs

lemma contMDiffAt_angle {z : Circle} (h : angle z < π) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ) ∞ angle z := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hs : (z : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.2 ⟨h.ne, Circle.coe_ne_zero z⟩
  have hc : ContDiffAt ℝ ∞ (fun w : ℂ => (Complex.log w).im) (z : ℂ) :=
    Complex.imCLM.contDiff.contDiffAt.comp _ ((Complex.contDiffAt_log hs).restrict_scalars ℝ)
  let v : Circle → ℂ := Subtype.val
  have hv : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ v := contMDiff_coe_sphere
  exact (hc.contMDiffAt.comp z (hv z)).congr_of_eventuallyEq
    (Eventually.of_forall fun w => (Complex.log_im _).symm)

lemma contMDiffAt_angle' {z : Circle} (h : angle' z < 2 * π) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ) ∞ angle' z :=
  contMDiffAt_const.add <| (contMDiffAt_angle (by unfold angle' at h; linarith)).comp z
    (contMDiff_mul_left (a := Circle.exp π) z)

lemma isOpen_angle_preimage {s : Set ℝ} (hs : IsOpen s) (h : π ∉ s) : IsOpen (angle ⁻¹' s) :=
  isOpen_iff_mem_nhds.2 fun z hz => (contMDiffAt_angle ((angle_mem z).2.lt_of_ne
    fun e => h (e ▸ hz))).continuousAt.preimage_mem_nhds (hs.mem_nhds hz)

lemma isOpen_angle'_preimage {s : Set ℝ} (hs : IsOpen s) (h : 2 * π ∉ s) :
    IsOpen (angle' ⁻¹' s) :=
  isOpen_iff_mem_nhds.2 fun z hz => (contMDiffAt_angle' ((angle'_mem z).2.lt_of_ne
    fun e => h (e ▸ hz))).continuousAt.preimage_mem_nhds (hs.mem_nhds hz)

end Canon.Skein.Plumbing

end

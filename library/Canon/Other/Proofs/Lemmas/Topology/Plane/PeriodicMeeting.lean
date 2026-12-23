import Canon.Other.Proofs.Lemmas.Skein.CircleLift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Periodic paths of independent periods meet

A continuous map of the plane at bounded distance from the identity vanishes somewhere. So two
continuous paths of the plane that repeat up to independent translations have a common point.
-/

open Real Set

namespace Canon

/-- A continuous map of the plane at bounded distance from the identity has a zero. -/
theorem exists_eq_zero_of_norm_sub_le {g : ℂ → ℂ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ z, ‖g z - z‖ ≤ M) : ∃ z, g z = 0 := by
  by_contra! hne
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let unit : ℂ → Circle := fun z => ⟨g z / (‖g z‖ : ℂ), by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hne z))]⟩
  have hunit : Continuous unit := (hg.div (Complex.continuous_ofReal.comp hg.norm)
    fun z => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne z))).subtype_mk _
  obtain ⟨θ, hθ, hlift⟩ := exists_continuous_circleExp_lift hunit
  let c : ℝ → ℂ := fun t => ((M + 1 : ℝ) : ℂ) * Complex.exp (t * Complex.I)
  let φ : ℝ → ℝ := fun t => θ (c t) - t
  have hφ : Continuous φ := by fun_prop
  have hpos : ∀ t, 0 < cos (φ t) := fun t => by
    have hn : (‖g (c t)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne _))
    have hu : Complex.exp ((θ (c t) : ℝ) * Complex.I) = g (c t) / (‖g (c t)‖ : ℂ) := by
      rw [← Circle.coe_exp, hlift]
    have he : (‖g (c t)‖ : ℂ) * Complex.exp ((φ t : ℝ) * Complex.I) =
        g (c t) * Complex.exp (-(t * Complex.I)) := by
      rw [show ((φ t : ℝ) : ℂ) * Complex.I =
          (θ (c t) : ℂ) * Complex.I + -((t : ℂ) * Complex.I) by simp only [φ]; push_cast; ring,
        Complex.exp_add, hu, ← mul_assoc, mul_div_cancel₀ _ hn]
    have hc : c t * Complex.exp (-(t * Complex.I)) = ((M + 1 : ℝ) : ℂ) := by
      simp only [c]
      rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    have herr : ‖g (c t) * Complex.exp (-(t * Complex.I)) - ((M + 1 : ℝ) : ℂ)‖ ≤ M := by
      rw [← hc, ← sub_mul, norm_mul, show -((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hM _
    rw [← he] at herr
    have hre := (abs_le.1 ((Complex.abs_re_le_norm _).trans herr)).1
    simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re] at hre
    nlinarith [norm_nonneg (g (c t))]
  have hper : φ (2 * π) = φ 0 - 2 * π := by
    simp only [φ, c]
    push_cast
    rw [Complex.exp_two_pi_mul_I]
    simp
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (by positivity) hφ.continuousOn
    (show φ 0 - π ∈ Icc (φ (2 * π)) (φ 0) by
      rw [hper]; constructor <;> linarith [pi_pos])
  have := hpos t
  rw [ht, cos_sub_pi] at this
  linarith [hpos 0]

/-- Paths of the plane that repeat up to translations spanning the plane meet. -/
theorem exists_eq_of_add_period {V W : ℝ → ℝ × ℝ} (hV : Continuous V) (hW : Continuous W)
    {v w : ℝ × ℝ} (hv : ∀ s, V (s + 1) = V s + v) (hw : ∀ t, W (t + 1) = W t + w)
    (hd : v.1 * w.2 - v.2 * w.1 ≠ 0) : ∃ s t, V s = W t := by
  have hb : ∀ {U : ℝ → ℝ × ℝ} {u : ℝ × ℝ}, Continuous U → (∀ s, U (s + 1) = U s + u) →
      ∃ M, ∀ s, ‖U s - s • u‖ ≤ M := fun {U u} hU hu => by
    obtain ⟨M, hM⟩ := (Function.Periodic.compact_of_continuous
      (f := fun s => U s - s • u) (c := 1) (fun s => by simp [hu, add_smul]) one_ne_zero
      (by fun_prop)).isBounded.exists_norm_le
    exact ⟨M, fun s => hM _ ⟨s, rfl⟩⟩
  obtain ⟨A, hA⟩ := hb hV hv
  obtain ⟨B, hB⟩ := hb hW hw
  set d := v.1 * w.2 - v.2 * w.1 with hd'
  let e : ℝ × ℝ → ℂ := fun x => x.1 + x.2 * Complex.I
  let a : ℂ → ℝ := fun z => (z.re * w.2 - z.im * w.1) / d
  let b : ℂ → ℝ := fun z => (z.re * v.2 - z.im * v.1) / d
  obtain ⟨z, hz⟩ := exists_eq_zero_of_norm_sub_le (g := fun z => e (V (a z) - W (b z)))
    (by fun_prop) (M := 2 * (A + B)) fun z => by
      have hsol : z = e (a z • v - b z • w) := by
        apply Complex.ext <;> simp [e, a, b] <;> field_simp <;> rw [hd'] <;> ring
      have hsub : e (V (a z) - W (b z)) - z =
          e ((V (a z) - a z • v) - (W (b z) - b z • w)) := by
        conv_lhs => arg 2; rw [hsol]
        simp only [e, Prod.fst_sub, Prod.snd_sub]
        push_cast
        ring
      have he : ∀ x : ℝ × ℝ, ‖e x‖ ≤ 2 * ‖x‖ := fun x => by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
        linarith [norm_fst_le x, norm_snd_le x]
      rw [hsub]
      linarith [he ((V (a z) - a z • v) - (W (b z) - b z • w)),
        norm_sub_le (V (a z) - a z • v) (W (b z) - b z • w), hA (a z), hB (b z)]
  exact ⟨a z, b z, sub_eq_zero.1 (Prod.ext (by simpa [e] using congrArg Complex.re hz)
    (by simpa [e] using congrArg Complex.im hz))⟩

end Canon

import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabCapLayer
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.LayerValue

/-!
# The value of a layer with one turn

A layer of graphs over the level and of one arc with both ends on a face, the arc framed along the
first coordinate, has the weights of a cap or a cup with further strands. Where the arc is level
its first coordinate and its depth change with one sign. If this sign is negative the layer has a
curl besides: a positive one for a cap and a negative one for a cup.

## Main results

* `Canon.QuantumTrace.exists_capLayer`
* `Canon.QuantumTrace.exists_cupLayer`
-/

noncomputable section

open scoped Real
open Set Function Sum Complex Canon.PlanarMatching

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace Tangle

/-- The real part of a normal coordinate. -/
lemma frontNormalCoord_re (v w : E) :
    (frontNormalCoord v w).re = (v 0 * w 2 - v 2 * w 0) / (v 0 ^ 2 + v 2 ^ 2) := by
  simp [frontNormalCoord, div_ofReal_re, -ofReal_add, -ofReal_pow]

/-- The imaginary part of a normal coordinate. -/
lemma frontNormalCoord_im (v w : E) :
    (frontNormalCoord v w).im =
      (-w 1 * (v 0 ^ 2 + v 2 ^ 2) + (v 0 * w 0 + v 2 * w 2) * v 1) / (v 0 ^ 2 + v 2 ^ 2) := by
  simp [frontNormalCoord, div_ofReal_im, -ofReal_add, -ofReal_pow]

/-- The normal coordinate is linear in the vector. -/
lemma frontNormalCoord_add_smul (v w w' : E) (a b : ℝ) :
    frontNormalCoord v (a • w + b • w') =
      (a : ℂ) * frontNormalCoord v w + (b : ℂ) * frontNormalCoord v w' := by
  apply Complex.ext <;> simp [frontNormalCoord_re, frontNormalCoord_im] <;> ring

/-- The logarithms of a point off the real axis and of the negative of its inverse differ from
being opposite by a half turn. -/
lemma log_add_log_neg_inv {z : ℂ} (hz : z.im ≠ 0) :
    log z + log (-z⁻¹) = if z.im < 0 then -(π * I) else π * I := by
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  have harg : z.arg ≠ π := fun h => hz (arg_eq_pi_iff.1 h).2
  have hn : 0 < normSq z := normSq_pos.2 hz0
  have him : z⁻¹.im = -z.im / normSq z := inv_im z
  have hinv : log z⁻¹ = -log z := log_inv z harg
  have h1 : log (-z⁻¹) = (Real.log ‖z⁻¹‖ : ℂ) + (-z⁻¹).arg * I := by
    rw [← re_add_im (log (-z⁻¹)), log_re, log_im, norm_neg]
  have h2 : log z⁻¹ = (Real.log ‖z⁻¹‖ : ℂ) + z⁻¹.arg * I := by
    rw [← re_add_im (log z⁻¹), log_re, log_im]
  split_ifs with h
  · rw [arg_neg_eq_arg_sub_pi_of_im_pos (by rw [him]; exact div_pos (by linarith) hn)] at h1
    rw [h1]
    push_cast
    linear_combination hinv - h2
  · rw [arg_neg_eq_arg_add_pi_of_im_neg (by
      rw [him]; exact div_neg_of_neg_of_pos (by linarith [lt_of_le_of_ne (not_lt.1 h) hz.symm]) hn)]
      at h1
    rw [h1]
    push_cast
    linear_combination hinv - h2

/-- A path off the closed positive imaginary half axis from one open half plane to the other, drawn
towards `i` at both ends where it is off the imaginary axis, turns by a full turn. -/
theorem exists_log_of_blend {f : ℝ → ℂ} {s : ℝ → ℝ} {g : ℤ} (hg : g = 1 ∨ g = -1)
    (hf : ContinuousOn f (Icc 0 1)) (hs : ContinuousOn s (Icc 0 1)) (hs0 : s 0 = 1) (hs1 : s 1 = 1)
    (hoff : ∀ t ∈ Icc (0 : ℝ) 1, (f t).re ≠ 0 ∨ (f t).im < 0)
    (h0 : (g : ℝ) * (f 0).re < 0) (h1 : 0 < (g : ℝ) * (f 1).re)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) 1, s t ≠ 0 → (f t).re ≠ 0) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ L 0 = (π / 2 : ℝ) * I ∧
      L 1 = (π / 2 + (g : ℝ) * (2 * π) : ℝ) * I ∧
      ∀ t ∈ Icc (0 : ℝ) 1, exp (L t) = (1 - s t : ℝ) * f t + (s t : ℝ) * I := by
  set r : ℝ → ℂ := fun t => (1 - s t : ℝ) + (s t : ℝ) * (I / f t) with hrdef
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := fun t ht h => by
    rcases hoff t ht with h' | h' <;> simp [h] at h'
  have hIf : ∀ t ∈ Icc (0 : ℝ) 1, I * f t ∈ slitPlane := fun t ht => mem_slitPlane_iff.2 <| by
    rcases hoff t ht with h | h
    · exact .inr (by simpa using h)
    · exact .inl (by simpa using h)
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ slitPlane := fun t ht => mem_slitPlane_iff.2 <| by
    by_cases h : s t = 0
    · exact .inl (by simp [r, h])
    · refine .inr ?_
      have him : (r t).im = s t * ((f t).re / normSq (f t)) := by
        simp [r, div_eq_mul_inv, inv_re]
      rw [him]
      exact mul_ne_zero h (div_ne_zero (hsupp t ht h) (normSq_pos.2 (hne t ht)).ne')
  refine ⟨fun t => log (I * f t) + log (r t) + (π / 2 + (g : ℝ) * π : ℝ) * I, ?_, ?_, ?_, ?_⟩
  · exact (((continuousOn_const.mul hf).clog hIf).add
      (((continuous_ofReal.comp_continuousOn (continuousOn_const.sub hs)).add
        ((continuous_ofReal.comp_continuousOn hs).mul (continuousOn_const.div hf hne))).clog
          hr)).add continuousOn_const
  · have e : r 0 = -(I * f 0)⁻¹ := by simp [r, hs0, div_eq_mul_inv, mul_comm]
    have him : (I * f 0).im = (f 0).re := by simp
    have hre : (f 0).re ≠ 0 := fun h => by simp [h] at h0
    show log (I * f 0) + log (r 0) + _ = _
    rw [e, log_add_log_neg_inv (him ▸ hre), him]
    rcases hg with rfl | rfl <;> push_cast at h0 ⊢
    · rw [if_pos (by linarith)]; ring
    · rw [if_neg (by linarith)]; ring
  · have e : r 1 = -(I * f 1)⁻¹ := by simp [r, hs1, div_eq_mul_inv, mul_comm]
    have him : (I * f 1).im = (f 1).re := by simp
    have hre : (f 1).re ≠ 0 := fun h => by simp [h] at h1
    show log (I * f 1) + log (r 1) + _ = _
    rw [e, log_add_log_neg_inv (him ▸ hre), him]
    rcases hg with rfl | rfl <;> push_cast at h1 ⊢
    · rw [if_neg (by linarith)]; ring
    · rw [if_pos (by linarith)]; ring
  · intro t ht
    have hc : exp ((π / 2 + (g : ℝ) * π : ℝ) * I) = -I := by
      rcases hg with rfl | rfl <;> push_cast <;>
        simp [add_mul, exp_add, exp_neg, exp_pi_div_two_mul_I]
    rw [exp_add, exp_add, exp_log (slitPlane_ne_zero (hIf t ht)),
      exp_log (slitPlane_ne_zero (hr t ht)), hc]
    have hft := hne t ht
    simp only [r]
    field_simp
    linear_combination (-((1 - s t : ℝ) : ℂ) * f t - ((s t : ℝ) : ℂ) * I) * I_sq

end Tangle

namespace QuantumTrace

open Tangle

section

open scoped ContDiff

/-- A smooth weight equal to one within `η / 2` of both ends and zero beyond `η` of both. -/
def bothEndsWeight (η t : ℝ) : ℝ :=
  1 - Real.smoothTransition (2 * t / η - 1) * Real.smoothTransition (2 * (1 - t) / η - 1)

lemma bothEndsWeight_mem_Icc (η t : ℝ) : bothEndsWeight η t ∈ Icc (0 : ℝ) 1 := by
  have h0 := mul_nonneg (Real.smoothTransition.nonneg (2 * t / η - 1))
    (Real.smoothTransition.nonneg (2 * (1 - t) / η - 1))
  have h1 := mul_le_one₀ (Real.smoothTransition.le_one (2 * t / η - 1))
    (Real.smoothTransition.nonneg (2 * (1 - t) / η - 1)) (Real.smoothTransition.le_one _)
  constructor <;> simp only [bothEndsWeight] <;> linarith

lemma contDiff_bothEndsWeight (η : ℝ) : ContDiff ℝ ∞ (bothEndsWeight η) :=
  contDiff_const.sub ((Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const η).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (((contDiff_const.mul
      (contDiff_const.sub contDiff_id)).div_const η).sub contDiff_const)))

lemma bothEndsWeight_eq_one {η t : ℝ} (hη : 0 < η) (h : t ≤ η / 2 ∨ 1 - t ≤ η / 2) :
    bothEndsWeight η t = 1 := by
  rcases h with h | h
  · simp [bothEndsWeight, Real.smoothTransition.zero_of_nonpos (show 2 * t / η - 1 ≤ 0 by
      rw [sub_nonpos, div_le_one hη]; linarith)]
  · simp [bothEndsWeight, Real.smoothTransition.zero_of_nonpos (show 2 * (1 - t) / η - 1 ≤ 0 by
      rw [sub_nonpos, div_le_one hη]; linarith)]

lemma lt_of_bothEndsWeight_ne_zero {η t : ℝ} (hη : 0 < η) (h : bothEndsWeight η t ≠ 0) :
    t < η ∨ 1 - t < η := by
  by_contra hc
  push Not at hc
  refine h ?_
  simp [bothEndsWeight, Real.smoothTransition.one_of_one_le
      (show 1 ≤ 2 * t / η - 1 by rw [le_sub_iff_add_le, le_div_iff₀ hη]; linarith [hc.1]),
    Real.smoothTransition.one_of_one_le
      (show 1 ≤ 2 * (1 - t) / η - 1 by rw [le_sub_iff_add_le, le_div_iff₀ hη]; linarith [hc.2])]

/-- A mixture of the first coordinate direction and the line of sight misses a tangent that is not
level, or along which, where it is level, the two level coordinates change with one sign. -/
lemma linearIndependent_sightMixture {v : E} {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : v 2 ≠ 0 ∨ 0 < v 0 * v 1 ∨ b = 0 ∧ v 1 ≠ 0) :
    LinearIndependent ℝ ![v, !₂[a, -b, 0]] := by
  refine LinearIndependent.pair_iff.2 fun x y he => ?_
  have e0 := congrArg (fun u : E => u 0) he
  have e1 := congrArg (fun u : E => u 1) he
  have e2 := congrArg (fun u : E => u 2) he
  simp at e0 e1 e2
  have hx : x = 0 := by
    rcases e2 with hx | h2
    · exact hx
    rcases h with h | h | ⟨rfl, h⟩
    · exact absurd h2 h
    · by_contra hx
      have hsq : 0 < x * x := mul_self_pos.2 hx
      have e : x * x * (v 0 * v 1) = -(y * y * (a * b)) := by
        linear_combination (x * v 1) * e0 - (y * a) * e1
      nlinarith [mul_pos hsq h, mul_nonneg (mul_self_nonneg y) (mul_nonneg ha hb)]
    · exact (mul_eq_zero.1 (by linarith : x * v 1 = 0)).resolve_right h
  subst hx
  refine ⟨rfl, ?_⟩
  simp at e0 e1
  tauto

variable {n : ℕ} {i : Fin (n + 1)} {Q V : Fin n → ℝ → E} {g : ℝ → E}

/-- The velocity of a curve upside down. -/
lemma derivWithin_slabFlip (hg : ContDiffOn ℝ ∞ g (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (slabFlip ∘ g) (Icc 0 1) t = slabFlipLinear (derivWithin g (Icc 0 1) t) :=
  ((slabFlipLinear.hasFDerivAt.comp_hasDerivWithinAt t
    (hg.differentiableOn (by simp) t ht).hasDerivWithinAt).add_const _).derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)

/-- The normal coordinate of the field `U` at the velocity `v` has a logarithm from `i π / 2` that
rises by `k` turns. -/
def HasArcTurn (v U : ℝ → E) (k : ℤ) : Prop :=
  ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ L 0 = (π / 2 : ℝ) * I ∧
    L 1 = (π / 2 + k * (2 * π) : ℝ) * I ∧
    ∀ t ∈ Icc (0 : ℝ) 1, exp (L t) = frontNormalCoord (v t) (U t)

/-- The line of sight does not turn. -/
lemma hasArcTurn_sightVector {v : ℝ → E} (hv : ∀ t ∈ Icc (0 : ℝ) 1, frontProjection (v t) ≠ 0) :
    HasArcTurn v (fun _ => sightVector) 0 :=
  ⟨fun _ => (π / 2 : ℝ) * I, continuousOn_const, rfl, by simp, fun t ht => by
    simpa using (frontNormalCoord_angle (hv t ht) (π / 2) 0).symm⟩

/-- The first coordinate direction, drawn to the line of sight at the ends, turns once along an
arc whose two level coordinates change with opposite signs where it is level. -/
lemma hasArcTurn_horizontal {v : ℝ → E} {g : ℤ} (hg : g = 1 ∨ g = -1) {ρ : ℝ} (hρ : 0 < ρ)
    (hvc : ContinuousOn v (Icc 0 1)) (hv : ∀ t ∈ Icc (0 : ℝ) 1, frontProjection (v t) ≠ 0)
    (h0 : 0 < (g : ℝ) * v 0 2) (h1 : (g : ℝ) * v 1 2 < 0)
    (hside : ∀ t ∈ Icc (0 : ℝ) 1, v t 2 = 0 → v t 0 * v t 1 < 0) {s : ℝ → ℝ} (hs : Continuous s)
    (hs0 : s 0 = 1) (hs1 : s 1 = 1) (hsupp : ∀ t ∈ Icc (0 : ℝ) 1, s t ≠ 0 → v t 2 ≠ 0) :
    HasArcTurn v (fun t => (1 - s t) • !₂[ρ, 0, 0] + s t • sightVector) g := by
  set f : ℝ → ℂ := fun t => frontNormalCoord (v t) !₂[ρ, 0, 0]
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, 0 < v t 0 ^ 2 + v t 2 ^ 2 := fun t ht => by
    by_contra hc
    refine hv t ht (Prod.ext ?_ ?_) <;> simp [frontProjection_apply] <;>
      nlinarith [sq_nonneg (v t 0), sq_nonneg (v t 2)]
  have hre : ∀ t, (f t).re = -(v t 2 * ρ) / (v t 0 ^ 2 + v t 2 ^ 2) := fun t => by
    simp [f, frontNormalCoord_re]
  have him : ∀ t, (f t).im = v t 0 * ρ * v t 1 / (v t 0 ^ 2 + v t 2 ^ 2) := fun t => by
    simp [f, frontNormalCoord_im]
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hc : ∀ j, ContinuousOn (fun t => v t j) (Icc 0 1) := fun j =>
    (PiLp.continuous_apply 2 _ j).comp_continuousOn hvc
  have hfc : ContinuousOn f (Icc 0 1) := by
    have h1 := ((hc 2).mul (continuousOn_const (c := ρ))).neg.div
      (((hc 0).pow 2).add ((hc 2).pow 2)) fun t ht => (hD t ht).ne'
    have h2 := (((hc 0).mul (continuousOn_const (c := ρ))).mul (hc 1)).div
      (((hc 0).pow 2).add ((hc 2).pow 2)) fun t ht => (hD t ht).ne'
    refine ((continuous_ofReal.comp_continuousOn h1).add
      ((continuous_ofReal.comp_continuousOn h2).mul continuousOn_const (g := fun _ => I))).congr
        fun t _ => ?_
    refine (re_add_im (f t)).symm.trans ?_
    rw [hre, him]
    rfl
  obtain ⟨L, hL, hL0, hL1, hLe⟩ := exists_log_of_blend hg hfc hs.continuousOn hs0 hs1
    (fun t ht => by
      by_cases h : v t 2 = 0
      · refine .inr ?_
        rw [him]
        exact div_neg_of_neg_of_pos (by nlinarith [hside t ht h]) (hD t ht)
      · exact .inl (by rw [hre]; exact div_ne_zero (by simp [h, hρ.ne']) (hD t ht).ne'))
    (by rw [hre, ← mul_div_assoc]
        exact div_neg_of_neg_of_pos (by nlinarith) (hD 0 hI.1))
    (by rw [hre, ← mul_div_assoc]
        exact div_pos (by nlinarith) (hD 1 hI.2))
    fun t ht h => by rw [hre]; exact div_ne_zero (by simp [hsupp t ht h, hρ.ne']) (hD t ht).ne'
  refine ⟨L, hL, hL0, hL1, fun t ht => ?_⟩
  have hsight : frontNormalCoord (v t) sightVector = I := by
    simpa [exp_pi_div_two_mul_I] using frontNormalCoord_angle (hv t ht) (π / 2) 0
  rw [hLe t ht, frontNormalCoord_add_smul, hsight]

/-- An arc of a layer framed along the first coordinate, drawn to the line of sight near its ends,
keeps the class of its framing and turns as often as the sign at its level points says. -/
lemma exists_blendedField (h : IsCapLayer i Q g) {ρ : ℝ} (hρ : 0 < ρ) {k : ℤ} (hk : k = 0 ∨ k = 1)
    (hside : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin g (Icc 0 1) t 2 = 0 →
      0 < (1 - 2 * (k : ℝ)) *
        (derivWithin g (Icc 0 1) t 0 * derivWithin g (Icc 0 1) t 1)) :
    ∃ U : ℝ → E, ContDiff ℝ ∞ U ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
        ![derivWithin g (Icc 0 1) t, (1 - r) • !₂[ρ, 0, 0] + r • U t]) ∧
      (∀ t, slabFlipLinear (U t) = U t) ∧
      (∃ η > (0 : ℝ), ∀ b : Fin 2, ∀ t, slabEndParam b t ≤ η → U t = sightVector) ∧
      HasArcTurn (derivWithin g (Icc 0 1)) U k ∧
      HasArcTurn (fun t => slabFlipLinear (derivWithin g (Icc 0 1) t)) U (-k) := by
  set v := derivWithin g (Icc 0 1)
  have hmix : ∀ a b : ℝ, a • !₂[ρ, 0, 0] + b • sightVector = !₂[a * ρ, -b, 0] := fun a b => by
    ext j; fin_cases j <;> simp [sightVector]
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, frontProjection (slabFlipLinear (v t)) ≠ 0 := fun t ht h0 =>
    h.immersed t ht (by simpa [frontProjection_apply, Prod.ext_iff] using h0)
  rcases hk with rfl | rfl
  · refine ⟨fun _ => sightVector, contDiff_const, fun t ht r hr => ?_,
      fun _ => slabFlipLinear_sightVector, ⟨1, one_pos, fun _ _ _ => rfl⟩,
      hasArcTurn_sightVector h.immersed, by simpa using hasArcTurn_sightVector hv⟩
    rw [hmix]
    refine linearIndependent_sightMixture ?_ (by nlinarith [hr.2]) hr.1 ?_
    · by_cases h0 : r = 0
      · exact .inl (by simp [h0, hρ.ne'])
      · exact .inr h0
    · by_cases h2 : v t 2 = 0
      · exact .inr (.inl (by simpa using hside t ht h2))
      · exact .inl h2
  have hvc : ContinuousOn v (Icc 0 1) :=
    h.smooth.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one (by simp)
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hneg : ∀ t ∈ Icc (0 : ℝ) 1, v t 2 = 0 → v t 0 * v t 1 < 0 := fun t ht h2 => by
    have := hside t ht h2
    push_cast at this
    linarith
  have hv0 : 0 < v 0 2 := by simpa [endDir] using h.transverse 0
  have hv1 : v 1 2 < 0 := by
    have := h.transverse 1
    norm_num [endDir] at this
    exact this
  have hc2 : ContinuousOn (fun t => v t 2) (Icc 0 1) :=
    (PiLp.continuous_apply 2 _ 2).comp_continuousOn hvc
  obtain ⟨η₀, hη₀, hw0⟩ := Metric.mem_nhdsWithin_iff.1
    ((hc2 0 hI.1).tendsto.eventually_ne hv0.ne')
  obtain ⟨η₁, hη₁, hw1⟩ := Metric.mem_nhdsWithin_iff.1
    ((hc2 1 hI.2).tendsto.eventually_ne hv1.ne)
  set η := min η₀ η₁
  have hη : 0 < η := lt_min hη₀ hη₁
  set s := bothEndsWeight η
  have hsupp : ∀ t ∈ Icc (0 : ℝ) 1, s t ≠ 0 → v t 2 ≠ 0 := fun t ht hst => by
    rcases lt_of_bothEndsWeight_ne_zero hη hst with hlt | hlt
    · refine hw0 ⟨?_, ht⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact hlt.trans_le (min_le_left _ _)
    · refine hw1 ⟨?_, ht⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
      linarith [min_le_right η₀ η₁]
  have hs0 : s 0 = 1 := bothEndsWeight_eq_one hη (.inl (by linarith))
  have hs1 : s 1 = 1 := bothEndsWeight_eq_one hη (.inr (by linarith))
  refine ⟨fun t => (1 - s t) • !₂[ρ, 0, 0] + s t • sightVector,
    ((contDiff_const.sub (contDiff_bothEndsWeight η)).smul contDiff_const).add
      ((contDiff_bothEndsWeight η).smul contDiff_const), fun t ht r hr => ?_, fun t => ?_, ⟨η / 2,
      half_pos hη, fun b t hb => ?_⟩, ?_, ?_⟩
  · rw [show (1 - r) • !₂[ρ, 0, 0] + r • ((1 - s t) • !₂[ρ, 0, 0] + s t • sightVector) =
      (1 - r * s t) • !₂[ρ, 0, 0] + (r * s t) • sightVector by module, hmix]
    have hrs : r * s t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hr.1 (bothEndsWeight_mem_Icc η t).1,
      mul_le_one₀ hr.2 (bothEndsWeight_mem_Icc η t).1 (bothEndsWeight_mem_Icc η t).2⟩
    refine linearIndependent_sightMixture ?_ (by nlinarith [hrs.2]) hrs.1 ?_
    · by_cases h0 : r * s t = 0
      · exact .inl (by simp [h0, hρ.ne'])
      · exact .inr h0
    · by_cases h2 : v t 2 = 0
      · refine .inr (.inr ⟨?_, fun h1 => by simpa [h1] using hneg t ht h2⟩)
        by_cases hst : s t = 0
        · simp [hst]
        · exact absurd h2 (hsupp t ht hst)
      · exact .inl h2
  · simp only [hmix]
    ext j; fin_cases j <;> simp
  · have : s t = 1 := bothEndsWeight_eq_one hη (by
      fin_cases b <;> simp [slabEndParam, endDir] at hb
      · exact .inl hb
      · exact .inr (by linarith))
    simp [this]
  · exact hasArcTurn_horizontal (g := 1) (.inl rfl) hρ hvc h.immersed (by simpa using hv0)
      (by simpa using hv1) hneg (contDiff_bothEndsWeight η).continuous hs0 hs1 hsupp
  · exact hasArcTurn_horizontal (g := -1) (.inr rfl) hρ
      (slabFlipLinear.continuous.comp_continuousOn hvc) hv (by simpa using hv0) (by simpa using hv1)
      (fun t ht h2 => by simpa using hneg t ht (by simpa using h2))
      (contDiff_bothEndsWeight η).continuous hs0 hs1 fun t ht hst => by simpa using hsupp t ht hst

end

variable {n : ℕ} {i : Fin (n + 1)} {Q V : Fin n → ℝ → E} {g : ℝ → E} {R : Type*} [CommRing R]
  (ω : Rˣ)

/-- **A layer with a maximum.** Graphs and an arc with both ends on the bottom, framed along the
first coordinate, have the weights of a cap, and upside down those of a cup, with a curl if the
two level coordinates change with opposite signs where the arc is level. -/
theorem exists_capLayer (h : IsCapLayer i Q g) (hV : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (V j))
    (hV2 : ∀ j, ∀ b : Fin 2, V j ((b : ℕ) : ℝ) 2 = 0)
    (hVh : ∀ j, ∀ z ∈ Icc (0 : ℝ) 1,
      V j z 1 - V j z 2 * deriv (Q j) z 1 < V j z 0 - V j z 2 * deriv (Q j) z 0)
    {ρ : ℝ} (hρ : 0 < ρ) {k : ℤ} (hk : k = 0 ∨ k = 1)
    (hside : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin g (Icc 0 1) t 2 = 0 →
      0 < (1 - 2 * (k : ℝ)) *
        (derivWithin g (Icc 0 1) t 0 * derivWithin g (Icc 0 1) t 1)) :
    ∃ (e : Fin (n + 1) × Fin 2 ≃ Fin (n + 2) ⊕ Fin n) (γ W : Fin (n + 1) ⊕ Fin 0 → ℝ → E),
      IsSlabBand e γ W ∧
      slabFramedPoints γ W = (⋃ j, (fun z => (Q j z, V j z)) '' Icc 0 1) ∪
        (fun t => (g t, !₂[ρ, 0, 0])) '' Icc 0 1 ∧
      slabValue ω e (γ, W) = ((curlFactor ω ^ k : Rˣ) : R) •
        weightMatrix (cupWeight ω) (capWeight ω) (capAt i) ∧
      slabValue ω (e.trans (Equiv.sumComm _ _)) (flipCurve γ, flipField W) =
        ((curlFactor ω ^ (-k) : Rˣ) : R) •
          weightMatrix (cupWeight ω) (capWeight ω) (cupAt i) := by
  wlog hlr : g 0 0 < g 1 0 generalizing g
  · have hne : g 0 0 ≠ g 1 0 := fun he => zero_ne_one (α := ℝ) <|
      h.injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) <| Prod.ext he <| by
        simpa using (h.end_two 0).trans (h.end_two 1).symm
    obtain ⟨e, γ, W, hb, hpts, hval⟩ := this h.reverse (fun t ht h2 => by
      rw [h.derivWithin_comp_one_sub ht] at h2 ⊢
      simpa using hside _ ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by simpa using h2))
      (by simpa using lt_of_le_of_ne (not_lt.1 hlr) hne.symm)
    refine ⟨e, γ, W, hb, hpts.trans (congrArg _ ?_), hval⟩
    rw [← image_image (fun t => (g t, !₂[ρ, 0, 0])) (fun t => 1 - t) (Icc 0 1)]
    simp
  obtain ⟨U, hU, hUi, hUf, ⟨η, hη, hUs⟩, hturn, hturn'⟩ := exists_blendedField h hρ hk hside
  have hI : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  have hUb : ∀ b : Fin 2, U ((b : ℕ) : ℝ) = sightVector := fun b => hUs b _ (by simpa using hη.le)
  set Z : Fin n → ℝ → E := fun _ _ => sightVector
  have h₁ : IsSlabBand (capLayerEnds i) (layerPath Q g) (layerPath V fun _ => !₂[ρ, 0, 0]) :=
    h.isSlabBand hlr hV hV2 hVh contDiffOn_const
      (fun t ht => by simpa using hUi t ht 0 ⟨le_rfl, zero_le_one⟩) fun b => by simp [hρ]
  have h₂ : IsSlabBand (capLayerEnds i) (layerPath Q g) (layerPath Z U) :=
    h.isSlabBand hlr (fun _ => contDiff_const) (fun _ _ => by simp [Z, sightVector])
      (fun _ _ _ => by simp [Z, sightVector]) hU.contDiffOn
      (fun t ht => by simpa using hUi t ht 1 ⟨zero_le_one, le_rfl⟩) fun b => by
        simp [hUb, sightVector]
  have hhom : SlabHomotopic (capLayerEnds i) (layerPath Q g, layerPath V fun _ => !₂[ρ, 0, 0])
      (layerPath Q g, layerPath Z U) := by
    refine SlabHomotopic.of_fields h₁ h₂ ?_
    rintro (c | c) t ht r hr
    swap
    · exact c.elim0
    induction c using Fin.lastCases with
    | last => simpa [slabTimes] using hUi t ht r ⟨hr.1.le, hr.2.le⟩
    | cast j =>
      simp only [layerPath_graph, slabTimes, Sum.elim_inl]
      rw [(h.derivWithin_graph j ht).1]
      refine linearIndependent_graph (h.derivWithin_graph j ht).2 ?_
      simp [Z, sightVector]
      nlinarith [mul_lt_mul_of_pos_left (hVh j t ht) (sub_pos.2 hr.2), hr.1]
  have hsight : ∀ c (b : Fin 2), ∀ t ∈ Icc (0 : ℝ) 1, slabEndParam b t ≤ η →
      layerPath Z U (inl c) t = sightVector := fun c b t _ hb => by
    induction c using Fin.lastCases with
    | last => simpa using hUs b t hb
    | cast j => simp [Z]
  have hflip : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (flipCurve (layerPath Q g) (inl c)) (Icc 0 1) t =
        slabFlipLinear (derivWithin (layerPath Q g (inl c)) (Icc 0 1) t) := fun c t ht =>
    derivWithin_slabFlip (h₂.smooth (inl c)) ht
  have himm' : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
      frontProjection (derivWithin (flipCurve (layerPath Q g) (inl c)) (Icc 0 1) t) ≠ 0 :=
    fun c t ht h0 => h.front_immersed c ht (by
      rw [hflip c t ht] at h0
      simpa [frontProjection_apply, Prod.ext_iff] using h0)
  refine ⟨capLayerEnds i, layerPath Q g, _, h₁, slabFramedPoints_layerPath Q V g _, ?_, ?_⟩
  · rw [slabValue_eq_of_homotopic ω hhom, slabValue_eq_of_front ω h₂
      (fun c d s hs t ht e0 e2 => h.front_eq_imp c d hs ht e0 e2)
      (fun c t ht => h.front_immersed c ht) hη hsight (capAt i) (fun c => ?_) (Fin.lastCases k 0)
      fun c => ?_]
    · simp [Fin.sum_univ_castSucc]
    · induction c using Fin.lastCases with
      | last => simp [capAt, insertCap_partner_inl]
      | cast j => simp [capAt_partner_skip]
    · induction c using Fin.lastCases with
      | last => simpa [HasArcTurn] using hturn
      | cast j =>
        simpa [HasArcTurn, Z] using hasArcTurn_sightVector
          (v := derivWithin (Q j) (Icc 0 1)) fun t ht => by
            simpa using h.front_immersed j.castSucc ht
  · rw [slabValue_eq_of_homotopic ω hhom.flip, slabValue_eq_of_front ω h₂.flip
      (fun c d s hs t ht e0 e2 => h.front_eq_imp c d hs ht (by simpa [flipCurve] using e0)
        (by simpa [flipCurve] using e2)) himm' hη (fun c b t ht hb => by
          simp only [flipField, hsight c b t ht hb, slabFlipLinear_sightVector])
      (cupAt i) (fun c => ?_) (Fin.lastCases (-k) 0) fun c => ?_]
    · simp [Fin.sum_univ_castSucc]
    · induction c using Fin.lastCases with
      | last => simp [cupAt_partner_inr]
      | cast j =>
        have := congrArg (cupAt i).partner (cupAt_partner_inl i j)
        simpa using this.symm
    · induction c using Fin.lastCases with
      | last =>
        obtain ⟨L, hL, hL0, hL1, hLe⟩ := hturn'
        refine ⟨L, hL, hL0, by simpa using hL1, fun t ht => (hLe t ht).trans ?_⟩
        rw [hflip _ t ht]
        simp [flipField, hUf]
      | cast j =>
        obtain ⟨L, hL, hL0, hL1, hLe⟩ := hasArcTurn_sightVector (himm' j.castSucc)
        exact ⟨L, hL, hL0, by simpa using hL1, fun t ht => (hLe t ht).trans
          (by simp only [flipField, layerPath_graph, Z, slabFlipLinear_sightVector])⟩

/-- **A layer with a minimum.** Graphs and an arc with both ends on the top, framed along the
first coordinate, have the weights of a cup, with a negative curl if the two level coordinates
change with opposite signs where the arc is level. -/
theorem exists_cupLayer (h : IsCapLayer i (fun j z => slabFlip (Q j (1 - z))) (slabFlip ∘ g))
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Icc 0 1)) (hQ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Q j))
    (hV : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (V j)) (hV2 : ∀ j, ∀ b : Fin 2, V j ((b : ℕ) : ℝ) 2 = 0)
    (hVh : ∀ j, ∀ z ∈ Icc (0 : ℝ) 1,
      V j z 1 - V j z 2 * deriv (Q j) z 1 < V j z 0 - V j z 2 * deriv (Q j) z 0)
    {ρ : ℝ} (hρ : 0 < ρ) {k : ℤ} (hk : k = 0 ∨ k = 1)
    (hside : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin g (Icc 0 1) t 2 = 0 →
      0 < (1 - 2 * (k : ℝ)) *
        (derivWithin g (Icc 0 1) t 0 * derivWithin g (Icc 0 1) t 1)) :
    ∃ (e : Fin (n + 1) × Fin 2 ≃ Fin n ⊕ Fin (n + 2)) (γ W : Fin (n + 1) ⊕ Fin 0 → ℝ → E),
      IsSlabBand e γ W ∧
      slabFramedPoints γ W = (⋃ j, (fun z => (Q j z, V j z)) '' Icc 0 1) ∪
        (fun t => (g t, !₂[ρ, 0, 0])) '' Icc 0 1 ∧
      slabValue ω e (γ, W) = ((curlFactor ω ^ (-k) : Rˣ) : R) •
        weightMatrix (cupWeight ω) (capWeight ω) (cupAt i) := by
  have hd : ∀ j z, deriv (fun z => slabFlip (Q j (1 - z))) z =
      slabFlipLinear (-deriv (Q j) (1 - z)) := fun j z => by
    have h1 := ((hQ j).differentiable (by simp) (1 - z)).hasDerivAt.scomp z
      ((hasDerivAt_id z).const_sub 1)
    exact ((slabFlipLinear.hasFDerivAt.comp_hasDerivAt z h1).add_const _).deriv.trans (by simp)
  obtain ⟨e, γ, W, hb, hpts, -, hval⟩ := exists_capLayer ω h
    (V := fun j z => slabFlipLinear (V j (1 - z)))
    (fun j => slabFlipLinear.contDiff.comp ((hV j).comp (contDiff_const.sub contDiff_id)))
    (fun j b => by
      have h0 := hV2 j 0
      have h1 := hV2 j 1
      fin_cases b <;> simp at h0 h1 ⊢ <;> assumption)
    (fun j z hz => by
      have := hVh j (1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      rw [hd]
      simp
      linarith)
    hρ hk fun t ht h2 => by
      rw [derivWithin_slabFlip hg ht] at h2 ⊢
      simpa using hside t ht (by simpa using h2)
  refine ⟨_, _, _, hb.flip, ?_, hval⟩
  rw [slabFramedPoints_flip, hpts, image_union, image_iUnion]
  refine congrArg₂ (· ∪ ·) (iUnion_congr fun j => ?_) ?_
  · conv_rhs => rw [show Icc (0 : ℝ) 1 = (fun z => 1 - z) '' Icc 0 1 by simp, image_image]
    rw [image_image]
    refine image_congr fun z _ => ?_
    simp only [slabFlip_slabFlip, slabFlipLinear_slabFlipLinear]
  · rw [image_image]
    refine image_congr fun t _ => Prod.ext (slabFlip_slabFlip _) ?_
    ext j; fin_cases j <;> simp

end QuantumTrace

end Canon

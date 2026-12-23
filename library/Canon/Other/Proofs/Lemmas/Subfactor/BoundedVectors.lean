import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Analysis.CStarAlgebra.Module.Constructions

/-!
# Bounded vectors of a positive functional

Let `f` be a positive functional on a unital C⋆-algebra `A`, and let `V : A → H` be a linear map
into a Hilbert space with `⟪V a, V b⟫ = f (a⋆ b)`. A vector of the closed range of `V` whose
pairing with the products `V (a b)` is bounded by `C ‖V a‖ ‖V b‖` is a limit of images of
elements of norm at most `C`.

## Main results

* `Canon.BoundedVector.mem_closure_image_closedBall`
-/

open scoped ComplexOrder InnerProductSpace
open Filter Topology

namespace Canon.BoundedVector

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (V : A →ₗ[ℂ] H)
  (hV : ∀ a b, ⟪V a, V b⟫_ℂ = f (star a * b))

include hV

omit [StarOrderedRing A] in
/-- The squared norm of the image of an element. -/
theorem norm_sq_apply (a : A) : ‖V a‖ ^ 2 = (f (star a * a)).re := by
  rw [← hV, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

/-- A bounded vector pairs with each `V n` at most as much, up to an error, as some `V y` with
`‖y‖ ≤ C` does. -/
theorem re_inner_le_of_bounded {ξ : H} {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (h : ∀ a b : A, ‖⟪V (a * b), ξ⟫_ℂ‖ ≤ C * ‖V a‖ * ‖V b‖) (n : A) :
    ∃ y : A, ‖y‖ ≤ C ∧
      (⟪V n, ξ⟫_ℂ).re ≤ (⟪V n, V y⟫_ℂ).re + C * √ε * (f 1).re := by
  set b := star n * n with hb
  have hb0 : 0 ≤ b := star_mul_self_nonneg n
  have hbsa : IsSelfAdjoint b := IsSelfAdjoint.star_mul_self n
  have hspec : ∀ t ∈ spectrum ℝ b, 0 ≤ t := fun t ht => spectrum_nonneg_of_nonneg hb0 ht
  have hpos : ∀ t ∈ spectrum ℝ b, 0 < √(t + ε) := fun t ht =>
    Real.sqrt_pos.2 (by linarith [hspec t ht])
  set g : ℝ → ℝ := fun t => √(t + ε) with hg
  set v : ℝ → ℝ := fun t => √(√(t + ε)) with hv
  set u : ℝ → ℝ := fun t => (√(√(t + ε)))⁻¹ with hu
  set k : ℝ → ℝ := fun t => (√(t + ε))⁻¹ with hk
  have hgc : ContinuousOn g (spectrum ℝ b) := by fun_prop
  have hvc : ContinuousOn v (spectrum ℝ b) := by fun_prop
  have huc : ContinuousOn u (spectrum ℝ b) :=
    hvc.inv₀ fun t ht => (Real.sqrt_pos.2 (hpos t ht)).ne'
  have hkc : ContinuousOn k (spectrum ℝ b) := hgc.inv₀ fun t ht => (hpos t ht).ne'
  have hid : ContinuousOn (fun t : ℝ => t) (spectrum ℝ b) := continuousOn_id
  have hsand : ∀ p : ℝ → ℝ, ContinuousOn p (spectrum ℝ b) →
      cfc p b * b * cfc p b = cfc (fun t => p t * t * p t) b := fun p hp => by
    rw [cfc_mul (fun t => p t * t) p b (hp.mul hid) hp, cfc_mul p (fun t => t) b hp hid,
      cfc_id' ℝ b]
  -- the value of `f` at the regularised absolute value of `n`
  have hnu : star (n * cfc u b) * (n * cfc u b) = cfc (fun t => u t * t * u t) b := by
    have : star (cfc u b) = cfc u b := (cfc_predicate u b).star_eq
    rw [star_mul, this, mul_assoc, ← mul_assoc (star n), ← hb]
    rw [← mul_assoc, hsand u huc]
  have hvv : star (cfc v b) * cfc v b = cfc g b := by
    rw [(cfc_predicate v b).star_eq, ← cfc_mul v v b]
    exact cfc_congr fun t ht => Real.mul_self_sqrt (hpos t ht).le
  have huv : n * cfc u b * cfc v b = n := by
    rw [mul_assoc, ← cfc_mul u v b]
    have : cfc (fun t => u t * v t) b = 1 := by
      rw [← cfc_one ℝ b]
      exact cfc_congr fun t ht => inv_mul_cancel₀ (Real.sqrt_pos.2 (hpos t ht)).ne'
    rw [this, mul_one]
  have hle : (f (star (n * cfc u b) * (n * cfc u b))).re ≤ (f (cfc g b)).re := by
    rw [hnu]
    refine (Complex.le_def.1 (OrderHomClass.mono f (cfc_mono (a := b) fun t ht => ?_))).1
    have hr := Real.mul_self_sqrt (hpos t ht).le
    have hs := hpos t ht
    have hrt : √(t + ε) * √(t + ε) = t + ε := Real.mul_self_sqrt (by linarith [hspec t ht])
    simp only [hu, hg]
    rw [mul_right_comm, ← mul_inv, hr]
    rw [inv_mul_le_iff₀ hs, hrt]
    linarith
  have key : (⟪V n, ξ⟫_ℂ).re ≤ C * (f (cfc g b)).re := by
    refine (Complex.re_le_norm _).trans ?_
    have := h (n * cfc u b) (cfc v b)
    rw [huv] at this
    refine this.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h1 := norm_sq_apply f V hV (n * cfc u b)
    have h2 := norm_sq_apply f V hV (cfc v b)
    rw [hvv] at h2
    nlinarith [sq_nonneg (‖V (n * cfc u b)‖ - ‖V (cfc v b)‖)]
  refine ⟨(C : ℂ) • (n * cfc k b), ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
    refine mul_le_of_le_one_right hC ?_
    have hsq : ‖n * cfc k b‖ * ‖n * cfc k b‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, star_mul, (cfc_predicate k b).star_eq, mul_assoc,
        ← mul_assoc (star n), ← hb]
      rw [← mul_assoc, hsand k hkc]
      refine norm_cfc_le zero_le_one fun t ht => ?_
      have hs := hpos t ht
      have hrt : √(t + ε) * √(t + ε) = t + ε := Real.mul_self_sqrt (by linarith [hspec t ht])
      have h0 : 0 < t + ε := by linarith [hspec t ht]
      simp only [hk]
      rw [Real.norm_of_nonneg (by have := hspec t ht; positivity), mul_right_comm, ← mul_inv, hrt,
        inv_mul_le_iff₀ h0]
      linarith
    nlinarith [norm_nonneg (n * cfc k b)]
  · rw [map_smul, inner_smul_right, hV, ← mul_assoc, ← hb, Complex.re_ofReal_mul]
    refine key.trans ?_
    have hmono : cfc g b ≤ b * cfc k b + cfc (fun _ => √ε) b := by
      have hbk : b * cfc k b = cfc (fun t => t * k t) b := by
        rw [cfc_mul (fun t => t) k b hid hkc, cfc_id' ℝ b]
      rw [hbk, ← cfc_add b (fun t => t * k t) (fun _ => √ε)]
      refine cfc_mono fun t ht => ?_
      have hs := hpos t ht
      have hrt : √(t + ε) * √(t + ε) = t + ε := Real.mul_self_sqrt (by linarith [hspec t ht])
      have hse : √ε * √ε = ε := Real.mul_self_sqrt hε.le
      have hse' : √ε ≤ √(t + ε) := Real.sqrt_le_sqrt (by linarith [hspec t ht])
      simp only [hg, hk]
      rw [← div_eq_mul_inv, ← sub_le_iff_le_add, le_div_iff₀ hs]
      nlinarith [Real.sqrt_nonneg ε]
    have := (Complex.le_def.1 (OrderHomClass.mono f hmono)).1
    have hconst : cfc (fun _ : ℝ => √ε) b = (√ε : ℂ) • (1 : A) := by
      rw [cfc_const _ b, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
    rw [hconst, map_add, map_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul] at this
    nlinarith

variable [CompleteSpace H] in
/-- Bounded vectors lie in the closure of the image of a ball. -/
theorem mem_closure_image_closedBall {ξ : H} {C : ℝ} (hC : 0 ≤ C)
    (hξr : ξ ∈ closure (Set.range V))
    (h : ∀ a b : A, ‖⟪V (a * b), ξ⟫_ℂ‖ ≤ C * ‖V a‖ * ‖V b‖) :
    ξ ∈ closure (V '' Metric.closedBall 0 C) := by
  set K := closure (V '' Metric.closedBall 0 C)
  have hne : K.Nonempty := ⟨0, subset_closure ⟨0, by simpa using hC, map_zero _⟩⟩
  have hconv : Convex ℝ K := by
    refine Convex.closure ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s t hs ht hst
    refine ⟨(s : ℂ) • a + (t : ℂ) • b, ?_, by simp [Complex.coe_smul]⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at ha hb ⊢
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs,
      Real.norm_of_nonneg ht]
    nlinarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hb ht]
  let hI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  obtain ⟨w, hwK, hw⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne isClosed_closure.isComplete hconv ξ
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero hconv hwK).1 hw
  set d := ξ - w with hd
  by_contra hξ
  have hd0 : 0 < ‖d‖ := by
    rw [norm_pos_iff, hd, sub_ne_zero]
    exact fun he => hξ (he ▸ hwK)
  -- approximate `d` by an element of the algebra
  have hf1 : 0 ≤ (f 1).re := by
    have := norm_sq_apply f V hV 1
    simp only [star_one, mul_one] at this
    nlinarith [sq_nonneg ‖V 1‖]
  set M := ‖ξ‖ + C * ‖V 1‖ + 1
  have hdr : d ∈ closure (Set.range V) := by
    have hK : K ⊆ closure (Set.range V) := closure_mono (Set.image_subset_range _ _)
    exact (LinearMap.range V).topologicalClosure.sub_mem hξr (hK hwK)
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.1 hdr _
    (show 0 < ‖d‖ ^ 2 / (4 * M) by positivity)
  rw [dist_eq_norm] at hn
  set ε := (‖d‖ ^ 2 / (4 * (C * (f 1).re + 1))) ^ 2
  obtain ⟨y, hy, hle⟩ := re_inner_le_of_bounded f V hV hC
    (show 0 < ε by have : 0 ≤ C * (f 1).re := (by positivity); positivity) h n
  have hyK : V y ∈ K := subset_closure ⟨y, by simpa using hy, rfl⟩
  have h1 := hproj _ hyK
  rw [real_inner_eq_re_inner ℂ] at h1
  have hdd : (⟪d, d⟫_ℂ).re = ‖d‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) d
  have hy2 : ‖V y‖ ≤ C * ‖V 1‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, norm_sq_apply f V hV, norm_sq_apply f V hV, star_one, one_mul]
    have hle := (Complex.le_def.1 (OrderHomClass.mono f
      (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := y)))).1
    rw [IsScalarTower.algebraMap_apply ℝ ℂ A, Algebra.algebraMap_eq_smul_one, map_smul,
      smul_eq_mul, Complex.coe_algebraMap, Complex.re_ofReal_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by gcongr) hf1)
  have e1 : (⟪d - V n, ξ - V y⟫_ℂ).re ≤ ‖d‖ ^ 2 / 4 := by
    refine ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
    calc _ ≤ (‖d‖ ^ 2 / (4 * M)) * M := by
          refine mul_le_mul hn.le ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by positivity)
          linarith
      _ = _ := by
          have : 0 < M := by positivity
          field_simp
  have e2 : C * √ε * (f 1).re ≤ ‖d‖ ^ 2 / 4 := by
    have hnn : 0 ≤ C * (f 1).re := by positivity
    rw [Real.sqrt_sq (by positivity)]
    have := mul_le_mul_of_nonneg_right (le_of_lt (lt_add_one (C * (f 1).re)))
      (show 0 ≤ ‖d‖ ^ 2 / (4 * (C * (f 1).re + 1)) by positivity)
    calc _ = C * (f 1).re * (‖d‖ ^ 2 / (4 * (C * (f 1).re + 1))) := by ring
      _ ≤ (C * (f 1).re + 1) * (‖d‖ ^ 2 / (4 * (C * (f 1).re + 1))) := this
      _ = _ := by field_simp
  simp only [hd, inner_sub_left, inner_sub_right, Complex.sub_re, map_sub, RCLike.re_eq_complex_re]
    at h1 e1 hdd
  nlinarith

end Canon.BoundedVector

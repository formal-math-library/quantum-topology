import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts of injective maps of the circle, and their smoothing

An injective continuous map of the circle, followed by conjugation if need be, has an increasing
lift of degree one. Such a lift, smooth with positive derivative over an open set of the circle,
agrees near a compact part of this set with a smooth lift with positive derivative everywhere.

## Main results

* `Canon.exists_strictMono_lift`: the lift.
* `Canon.exists_smooth_lift_eq_near`: its smoothing.
-/

noncomputable section

open Complex Set Filter Metric Function MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate Convolution

namespace Canon

/-- An injective continuous map of the circle into itself has, up to conjugation, an increasing
lift of degree one. -/
theorem exists_strictMono_lift {h : ℂ → ℂ} (hc : ContinuousOn h (sphere 0 1))
    (hi : InjOn h (sphere 0 1)) (hm : MapsTo h (sphere 0 1) (sphere 0 1)) :
    ∃ L : ℝ → ℝ, Continuous L ∧ StrictMono L ∧ (∀ θ, L (θ + 2 * π) = L θ + 2 * π) ∧
      ((∀ θ : ℝ, h (exp (θ * I)) = exp (L θ * I)) ∨
        ∀ θ : ℝ, conj (h (exp (θ * I))) = exp (L θ * I)) := by
  have hs : ∀ θ : ℝ, exp (θ * I) ∈ sphere (0 : ℂ) 1 := fun θ => by simp [norm_exp]
  let γ : C(ℝ, Circle) := ⟨fun θ => ⟨h (exp (θ * I)), hm (hs θ)⟩,
    (hc.comp_continuous (by fun_prop) hs).subtype_mk _⟩
  obtain ⟨s, hs0⟩ := Circle.exp_surjective (γ 0)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts γ 0 s hs0
  have hL' : ∀ θ : ℝ, h (exp (θ * I)) = exp (L θ * I) := fun θ => by
    rw [← Circle.coe_exp]
    exact (congrArg Subtype.val (congrFun hL θ)).symm
  -- equal values force congruent arguments
  have hcong : ∀ {a b : ℝ} {n : ℤ}, L a = L b + n * (2 * π) → ∃ k : ℤ, a = b + k * (2 * π) := by
    intro a b n hab
    have : exp (a * I) = exp (b * I) := by
      refine hi (hs a) (hs b) ?_
      rw [hL', hL', exp_eq_exp_iff_exists_int]
      exact ⟨n, by rw [hab]; push_cast; ring⟩
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 this
    exact ⟨k, by simpa using congrArg im hk⟩
  obtain ⟨m, hm'⟩ : ∃ m : ℤ, ∀ θ, L (θ + 2 * π) = L θ + m * (2 * π) := by
    have h' : ∀ θ, ∃ m : ℤ, L (θ + 2 * π) = L θ + m * (2 * π) := fun θ => by
      refine Circle.exp_eq_exp.1 (Subtype.ext ?_)
      simp only [Circle.coe_exp, ← hL']
      congr 1
      push_cast
      rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
    choose M hM using h'
    have hMc : Continuous M := by
      rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
      have : (Int.cast ∘ M : ℝ → ℝ) = fun θ => (L (θ + 2 * π) - L θ) / (2 * π) := funext fun θ => by
        simp [hM θ, Real.pi_ne_zero]
      rw [this]
      fun_prop
    exact ⟨M 0, fun θ => (hM θ).trans
      (by rw [(PreconnectedSpace.constant inferInstance hMc : M θ = M 0)])⟩
  have hπ := Real.two_pi_pos
  have hshift : ∀ (θ : ℝ) (n : ℤ), L (θ + n * (2 * π)) = L θ + n * m * (2 * π) := by
    intro θ n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show θ + ((k + 1 : ℤ) : ℝ) * (2 * π) = θ + (k : ℤ) * (2 * π) + 2 * π by push_cast; ring,
        hm', ih]
      push_cast; ring
    | pred k ih =>
      have := hm' (θ + ((-k - 1 : ℤ) : ℝ) * (2 * π))
      rw [show θ + ((-k - 1 : ℤ) : ℝ) * (2 * π) + 2 * π = θ + (-k : ℤ) * (2 * π) by push_cast; ring,
        ih] at this
      push_cast at this ⊢
      linarith
  -- no whole turn fits strictly inside a period
  have hsmall : ∀ {a b : ℝ} {n : ℤ}, L a = L b + n * (2 * π) → |a - b| < 2 * π → a = b := by
    intro a b n hab hlt
    obtain ⟨k, hk⟩ := hcong hab
    have : |(k : ℝ)| < 1 := by
      rwa [hk, add_sub_cancel_left, abs_mul, abs_of_pos hπ,
        mul_lt_iff_lt_one_left hπ] at hlt
    have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    simp [hk, this]
  have hm0 : m ≠ 0 := fun h0 => by
    have h2 : L (2 * π) = L 0 := by simpa [h0] using hm' 0
    have hne : L π ≠ L 0 := fun e => by
      have := hsmall (n := 0) (by simpa using e)
        (by rw [sub_zero, abs_of_pos Real.pi_pos]; linarith)
      linarith [Real.pi_pos]
    set mid := (L 0 + L π) / 2 with hmid
    have hmidmem : mid ∈ uIcc (L 0) (L π) := by
      rcases le_total (L 0) (L π) with h | h
      · rw [uIcc_of_le h]; exact ⟨by linarith, by linarith⟩
      · rw [uIcc_of_ge h]; exact ⟨by linarith, by linarith⟩
    obtain ⟨a, ha, ha'⟩ := intermediate_value_uIcc L.continuous.continuousOn hmidmem
    obtain ⟨b, hb, hb'⟩ := intermediate_value_uIcc (a := π) (b := 2 * π) L.continuous.continuousOn
      (show mid ∈ uIcc (L π) (L (2 * π)) by rwa [h2, uIcc_comm])
    rw [uIcc_of_le Real.pi_pos.le] at ha
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hb
    rcases eq_or_ne a π with rfl | haπ
    · exact hne (by rw [hmid] at ha'; linarith)
    rcases eq_or_ne a 0 with rfl | ha0
    · exact hne (by rw [hmid] at ha'; linarith)
    have := hsmall (n := 0) (a := a) (b := b) (by simp [ha', hb']) (by
      rw [abs_sub_lt_iff]
      exact ⟨by linarith [ha.2, hb.1, Real.pi_pos], by
        linarith [(lt_of_le_of_ne ha.1 (Ne.symm ha0)), hb.2]⟩)
    exact haπ (le_antisymm ha.2 (this ▸ hb.1))
  have hLi : Injective L := fun a b hab => by
    obtain ⟨k, hk⟩ := hcong (n := 0) (a := a) (b := b) (by simp [hab])
    have hz := hshift b k
    rw [← hk, hab] at hz
    have : (k : ℝ) * m * (2 * π) = 0 := by linarith
    simp [hm0, Real.pi_ne_zero] at this
    simp [hk, this]
  have hone : ∀ M : ℝ → ℝ, Continuous M → StrictMono M → (j : ℤ) →
      (∀ θ, M (θ + 2 * π) = M θ + j * (2 * π)) →
      (∀ {a b : ℝ}, (∃ n : ℤ, M a = M b + n * (2 * π)) → |a - b| < 2 * π → a = b) → j = 1 := by
    intro M hMc hMm j hj hMs
    have h0 : M 0 < M (2 * π) := hMm hπ
    have h1 : M (2 * π) = M 0 + j * (2 * π) := by simpa using hj 0
    have hjpos : 1 ≤ j := by
      by_contra hlt
      have : (j : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 (by omega : ¬ (0 < j))
      nlinarith
    by_contra hne
    have h2 : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
    obtain ⟨a, ha, ha'⟩ := intermediate_value_Ioo hπ.le hMc.continuousOn
      (show M 0 + 2 * π ∈ Ioo (M 0) (M (2 * π)) from ⟨by linarith, by nlinarith⟩)
    have := hMs (a := a) (b := 0) ⟨1, by rw [ha']; simp⟩
      (by rw [sub_zero, abs_of_pos ha.1]; exact ha.2)
    exact ha.1.ne' this
  rcases L.continuous.strictMono_of_inj hLi with hmono | hanti
  · obtain rfl := hone L L.continuous hmono m hm' fun ⟨n, hn⟩ => hsmall hn
    exact ⟨L, L.continuous, hmono, fun θ => by simpa using hm' θ, .inl hL'⟩
  · have hj := hone (fun θ => -L θ) L.continuous.neg hanti.neg (-m)
      (fun θ => by rw [hm']; push_cast; ring)
      fun ⟨n, hn⟩ => hsmall (n := -n) (by push_cast; linarith)
    refine ⟨fun θ => -L θ, L.continuous.neg, hanti.neg, fun θ => ?_, .inr fun θ => ?_⟩
    · show -L (θ + 2 * π) = -L θ + 2 * π
      rw [hm', show m = -1 by omega]
      push_cast; ring
    · rw [hL', ← exp_conj]
      simp

/-- A continuous lift of degree one is onto. -/
lemma surjective_of_degree_one {L : ℝ → ℝ} (hc : Continuous L)
    (h1 : ∀ θ, L (θ + 2 * π) = L θ + 2 * π) : Surjective L := by
  have hp : Periodic (fun θ => L θ - θ) (2 * π) := fun θ => by simp only [h1]; ring
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (hp.isBounded_of_continuous Real.two_pi_pos.ne' (by fun_prop))
  have hC' : ∀ θ, |L θ - θ| ≤ C := fun θ => hC _ (mem_range_self θ)
  exact hc.surjective
    (tendsto_atTop_mono (fun θ => by simp only [id_eq]; linarith [(abs_le.1 (hC' θ)).1])
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -C))))
    (tendsto_atBot_mono (fun θ => by simp only [id_eq]; linarith [(abs_le.1 (hC' θ)).2])
      (tendsto_id.atBot_add (tendsto_const_nhds (x := C))))

/-- An increasing lift of degree one which is smooth with positive derivative over an open set of
the circle agrees near a compact part of this set with a smooth lift with positive derivative. -/
theorem exists_smooth_lift_eq_near {L : ℝ → ℝ} {A P : Set ℂ} (hLc : Continuous L)
    (hLm : Monotone L) (hL1 : ∀ θ, L (θ + 2 * π) = L θ + 2 * π) (hA : IsOpen A)
    (hsm : ∀ θ : ℝ, exp (θ * I) ∈ A → ContDiffAt ℝ ∞ L θ ∧ 0 < deriv L θ) (hP : IsCompact P)
    (hPA : P ⊆ A) :
    ∃ M : ℝ → ℝ, ContDiff ℝ ∞ M ∧ (∀ θ, 0 < deriv M θ) ∧ (∀ θ, M (θ + 2 * π) = M θ + 2 * π) ∧
      ∀ θ : ℝ, exp (θ * I) ∈ P → M =ᶠ[𝓝 θ] L := by
  have hπ := Real.two_pi_pos
  -- the cutoff, as a square
  obtain ⟨δ₀, hδ₀, hδA⟩ := hP.exists_cthickening_subset_open hA hPA
  obtain ⟨β₀, hβ1, hβ0, hβ01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := modelWithCornersSelf ℝ ℂ) (n := (⊤ : ℕ∞)) hP.isClosed (t := cthickening δ₀ P)
    ((self_subset_thickening hδ₀ P).trans
      (interior_maximal (thickening_subset_cthickening δ₀ P) isOpen_thickening))
  set e : ℝ → ℂ := fun θ => exp (θ * I)
  have hes : ContDiff ℝ ∞ e := (ofRealCLM.contDiff.mul contDiff_const).cexp
  have hep : Periodic e (2 * π) := fun θ => by
    simp only [e]
    push_cast
    rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
  set β : ℝ → ℝ := fun θ => β₀ (e θ)
  have hβs : ContDiff ℝ ∞ β := (contMDiff_iff_contDiff.1 β₀.contMDiff).comp hes
  have hβp : Periodic β (2 * π) := fun θ => congrArg β₀ (hep θ)
  have hβd : Periodic (deriv β) (2 * π) := fun θ => by
    rw [← deriv_comp_add_const, show (fun x => β (x + 2 * π)) = β from funext hβp]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hβd.isBounded_of_continuous hπ.ne'
      (hβs.continuous_deriv (by simp)))
  have hC' : ∀ θ, |deriv β θ| ≤ |C| := fun θ => (hC _ (mem_range_self θ)).trans (le_abs_self C)
  -- a lower bound for the slope where the cutoff lives
  have hderiv_shift : ∀ θ, deriv L (θ + 2 * π) = deriv L θ := fun θ => by
    rw [← deriv_comp_add_const,
      show (fun x => L (x + 2 * π)) = fun x => L x + 2 * π from funext hL1,
      deriv_add_const]
  obtain ⟨m, hm, hmL⟩ : ∃ m > 0, ∀ θ, e θ ∈ cthickening δ₀ P → m ≤ deriv L θ := by
    set J := Icc (0 : ℝ) (2 * π) ∩ e ⁻¹' cthickening δ₀ P
    have hJ : IsCompact J :=
      isCompact_Icc.inter_right (isClosed_cthickening.preimage hes.continuous)
    have hcont : ContinuousOn (deriv L) J := fun θ hθ => ContinuousAt.continuousWithinAt <| by
      have h1 := ((hsm θ (hδA hθ.2)).1.fderiv_right (m := 0) (by simp)).continuousAt
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt).comp h1
    obtain ⟨m, hm, hmJ⟩ : ∃ m > 0, ∀ θ ∈ J, m ≤ deriv L θ := by
      rcases J.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      · obtain ⟨θ₀, hθ₀, hmin⟩ := hJ.exists_isMinOn h hcont
        exact ⟨_, (hsm θ₀ (hδA hθ₀.2)).2, fun θ hθ => hmin hθ⟩
    refine ⟨m, hm, fun θ hθ => ?_⟩
    obtain ⟨θ', hθ', he⟩ := (show Periodic (fun θ => (e θ, deriv L θ)) (2 * π) from
      fun θ => Prod.ext (hep θ) (hderiv_shift θ)).exists_mem_Ico₀ hπ θ
    obtain ⟨he₁, he₂⟩ := Prod.ext_iff.1 he
    refine (hmJ θ' ⟨Ico_subset_Icc_self hθ', ?_⟩).trans_eq he₂.symm
    show e θ' ∈ cthickening δ₀ P
    exact (show e θ = e θ' from he₁) ▸ hθ
  -- the linear part of the lift
  have hdp : Periodic (fun θ => L θ - θ) (2 * π) := fun θ => by simp only [hL1]; ring
  obtain ⟨K, hK⟩ := isBounded_iff_forall_norm_le.1
    (hdp.isBounded_of_continuous hπ.ne' (by fun_prop))
  set K' := |K| + 2
  set η := min (1 / 2) (min (m / (8 * (|C| + 1) ^ 2 * K' ^ 2)) (m / (8 * (|C| + 1) * K')))
  have hη : 0 < η := by positivity
  obtain ⟨σ, hσ, huc⟩ : ∃ σ > 0, ∀ a b, dist a b < σ → dist (L a) (L b) ≤ η := by
    obtain ⟨σ, hσ, h⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := -1) (b := 2 * π + 1)).uniformContinuousOn_of_continuous
        hLc.continuousOn) η hη
    refine ⟨min σ 1, lt_min hσ one_pos, fun a b hab => ?_⟩
    rw [lt_min_iff, Real.dist_eq] at hab
    obtain ⟨n, hn, -⟩ := existsUnique_zsmul_near_of_pos' hπ a
    simp only [zsmul_eq_mul] at hn
    have hd : ∀ x, L (x - n * (2 * π)) = L x - n * (2 * π) := fun x => by
      have : L (x - n * (2 * π)) - (x - n * (2 * π)) = L x - x := hdp.sub_int_mul_eq n (x := x)
      linarith
    have := h (a - n * (2 * π)) ⟨by linarith [hn.1], by linarith [hn.2]⟩ (b - n * (2 * π))
      ⟨by linarith [hn.1, (abs_lt.1 hab.2).2], by linarith [hn.2, (abs_lt.1 hab.2).1]⟩
      (by rw [Real.dist_eq, sub_sub_sub_cancel_right]; exact hab.1)
    rw [hd, hd, Real.dist_eq, sub_sub_sub_cancel_right] at this
    rw [Real.dist_eq]
    exact this.le
  let φ : ContDiffBump (0 : ℝ) := ⟨σ / 4, σ / 2, by positivity, by linarith⟩
  set S : ℝ → ℝ := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] L with hSdef
  have hSs : ContDiff ℝ ∞ S :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hLc.locallyIntegrable
  have hSL : ∀ θ, |S θ - L θ| ≤ η := fun θ => by
    rw [← Real.dist_eq]
    exact φ.dist_normed_convolution_le hLc.aestronglyMeasurable fun x hx =>
      huc x θ ((mem_ball.1 hx).trans (show σ / 2 < σ by linarith))
  have hint : ∀ θ, Integrable (fun t => φ.normed volume t * L (θ - t)) := fun θ =>
    ((φ.continuous_normed (μ := volume)).mul (by fun_prop)).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.mul_right
  have hSint : ∀ θ, S θ = ∫ t, φ.normed volume t * L (θ - t) := fun θ => rfl
  have hSm : Monotone S := fun a b hab => by
    rw [hSint, hSint]
    exact integral_mono (hint a) (hint b) fun t =>
      mul_le_mul_of_nonneg_left (hLm (by linarith)) (φ.nonneg_normed t)
  have hint' : Integrable fun t => φ.normed volume t * (2 * π) :=
    ((φ.continuous_normed (μ := volume)).mul continuous_const).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.mul_right
  have hS1 : ∀ θ, S (θ + 2 * π) = S θ + 2 * π := fun θ => by
    rw [hSint, hSint]
    rw [show (fun t => φ.normed volume t * L (θ + 2 * π - t)) =
      fun t => φ.normed volume t * L (θ - t) + φ.normed volume t * (2 * π) by
        funext t; rw [← mul_add, ← hL1, sub_add_eq_add_sub],
      integral_add (hint θ) hint', integral_mul_const, φ.integral_normed, one_mul]
  set B : ℝ → ℝ := fun θ => (1 - η) * S θ + η * θ
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hBd : ∀ θ, η ≤ deriv B θ := fun θ => by
    have hd : HasDerivAt B ((1 - η) * deriv S θ + η) θ := by
      exact (((hSs.differentiable (by simp) θ).hasDerivAt.const_mul (1 - η)).add
        ((hasDerivAt_id θ).const_mul η)).congr_deriv (by simp)
    rw [hd.deriv]
    have := mul_nonneg (show (0 : ℝ) ≤ 1 - η by linarith) (hSm.deriv_nonneg (x := θ))
    linarith
  have hBs : ContDiff ℝ ∞ B := (contDiff_const.mul hSs).add (contDiff_const.mul contDiff_id)
  set ε := η * K'
  have hBL : ∀ θ, |L θ - B θ| ≤ ε := fun θ => by
    have h1 : |L θ - θ| ≤ |K| := (hK _ (mem_range_self θ)).trans (le_abs_self K)
    have h2 := abs_le.1 (hSL θ)
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    simp only [B, ε, K', abs_le]
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_left h3 hη.le, mul_le_mul_of_nonneg_left h4 hη.le]
  set M : ℝ → ℝ := fun θ => B θ + β θ ^ 2 * (L θ - B θ)
  have hMloc : ∀ θ, e θ ∉ cthickening δ₀ P → M =ᶠ[𝓝 θ] B := fun θ hθ =>
    (hes.continuous.continuousAt.eventually_mem
      (isClosed_cthickening.isOpen_compl.mem_nhds hθ)).mono fun x hx => by simp [M, β, hβ0 _ hx]
  have hMs : ∀ θ, ContDiffAt ℝ ∞ M θ := fun θ => by
    by_cases hθ : e θ ∈ A
    · exact hBs.contDiffAt.add ((hβs.contDiffAt.pow 2).mul ((hsm θ hθ).1.sub hBs.contDiffAt))
    · exact hBs.contDiffAt.congr_of_eventuallyEq (hMloc θ fun h => hθ (hδA h))
  refine ⟨M, contDiff_iff_contDiffAt.2 hMs, fun θ => ?_, fun θ => ?_, fun θ hθ => ?_⟩
  · by_cases hθ : e θ ∈ cthickening δ₀ P
    swap
    · rw [(hMloc θ hθ).deriv_eq]
      exact hη.trans_le (hBd θ)
    have hLd := hmL θ hθ
    have hd : HasDerivAt M (deriv B θ + ((2 : ℝ) * β θ * deriv β θ * (L θ - B θ) +
        β θ ^ 2 * (deriv L θ - deriv B θ))) θ := by
      have h1 := (hβs.differentiable (by simp) θ).hasDerivAt.pow 2
      have h2 := ((hsm θ (hδA hθ)).1.differentiableAt (by simp)).hasDerivAt.sub
        (hBs.differentiable (by simp) θ).hasDerivAt
      refine ((hBs.differentiable (by simp) θ).hasDerivAt.add (h1.mul h2)).congr_deriv ?_
      simp
    rw [hd.deriv]
    set b := β θ
    have hb : b ∈ Icc (0 : ℝ) 1 := hβ01 _
    have h1 : |deriv β θ * (L θ - B θ)| ≤ (|C| + 1) * ε := by
      rw [abs_mul]
      exact mul_le_mul (by linarith [hC' θ]) (hBL θ) (abs_nonneg _) (by positivity)
    have h2 := (abs_le.1 h1).1
    have hd1 : ((|C| + 1) * ε) ^ 2 ≤ η * m / 8 := by
      have hle : η ≤ m / (8 * (|C| + 1) ^ 2 * K' ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at hle
      simp only [ε]
      nlinarith
    have hd2 : (|C| + 1) * ε ≤ m / 8 := by
      have hle : η ≤ m / (8 * (|C| + 1) * K') := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at hle
      simp only [ε]
      nlinarith
    have hb2 : (0 : ℝ) ≤ b ^ 2 := sq_nonneg b
    have hb1 : b ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
    have hlow : b ^ 2 * m + (1 - b ^ 2) * η - 2 * b * ((|C| + 1) * ε) ≤
        deriv B θ + (2 * b * deriv β θ * (L θ - B θ) + b ^ 2 * (deriv L θ - deriv B θ)) := by
      nlinarith [mul_le_mul_of_nonneg_left hLd hb2,
        mul_le_mul_of_nonneg_left (hBd θ) (sub_nonneg.2 hb1),
        mul_le_mul_of_nonneg_left h2 hb.1]
    refine lt_of_lt_of_le ?_ hlow
    rcases le_or_gt (b ^ 2) (1 / 2) with hcase | hcase
    · nlinarith [sq_nonneg (b * m - (|C| + 1) * ε), mul_pos hη hm,
        mul_le_mul_of_nonneg_right hcase hη.le]
    · nlinarith [mul_lt_mul_of_pos_right hcase hm, hb.2,
        mul_nonneg (sub_nonneg.2 hb1) hη.le, mul_nonneg (sub_nonneg.2 hb.2) (show (0 : ℝ) ≤
          (|C| + 1) * ε by positivity)]
  · simp only [M, B, hS1, hL1, hβp θ]
    ring
  · filter_upwards [hes.continuous.continuousAt.eventually
      (eventually_nhdsSet_iff_forall.1 hβ1 _ hθ)]
      with x hx
    simp [M, β, hx]

end Canon

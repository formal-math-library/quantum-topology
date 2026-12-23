import Canon.Other.Proofs.Lemmas.Topology.ArchComplement
import Canon.Other.Proofs.Lemmas.Topology.PlaneWinding
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Winding round arches

A function on the product of a space with the interval that vanishes exactly on the arches over
disjoint planes and is one away from them: near an arch it is the height above the arch and, as
imaginary part, the first coordinate of the plane. Off the half disc under the arch this has a
continuous logarithm, so it winds once round each arch and not at all along the top.

## Main definitions

* `Canon.Arch.across`, `Canon.Arch.winding`.

## Main results

* `Canon.Arch.continuous_winding`, `Canon.Arch.winding_eq_zero_iff`;
* `Canon.Arch.increment_winding_circle`, `Canon.Arch.winding_top_mem_slitPlane`.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval Real

namespace Canon.Arch

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The height above an arch and the first coordinate of the plane. -/
def across (p : E2 × I) : ℂ :=
  (((p.2 : ℝ) - height (p.1 1) : ℝ) : ℂ) + ((p.1 0 : ℝ) : ℂ) * Complex.I

lemma re_across (p : E2 × I) : (across p).re = (p.2 : ℝ) - height (p.1 1) := by simp [across]

lemma im_across (p : E2 × I) : (across p).im = p.1 0 := by simp [across]

lemma continuous_across : Continuous across := by
  unfold across height; fun_prop

lemma across_eq_zero_iff {p : E2 × I} : across p = 0 ↔ p ∈ curve := by
  rw [Complex.ext_iff, re_across, im_across]
  simp [curve, sub_eq_zero, and_comm]

lemma across_mem_slitPlane {p : E2 × I} (h : p ∉ shadow) : across p ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, re_across, im_across]
  by_contra h'
  push Not at h'
  exact h ⟨h'.2, by linarith [h'.1]⟩

/-- One on the disc of radius two and zero off the disc of radius three. -/
def weightCut (x : E2) : ℝ := projIcc 0 1 zero_le_one (3 - ‖x‖)

lemma weightCut_eq_one {x : E2} (h : ‖x‖ ≤ 2) : weightCut x = 1 := by
  rw [weightCut, projIcc_of_right_le zero_le_one (by linarith : (1 : ℝ) ≤ 3 - ‖x‖)]

lemma weightCut_eq_zero {x : E2} (h : 3 ≤ ‖x‖) : weightCut x = 0 := by
  rw [weightCut, projIcc_of_le_left zero_le_one (by linarith : 3 - ‖x‖ ≤ (0 : ℝ))]

/-- The function `across` brought to one outside the disc of radius three. -/
def winder (p : E2 × I) : ℂ :=
  if across p = 0 then 0 else Complex.exp (weightCut p.1 * Complex.log (across p))

lemma winder_eq_zero_iff {p : E2 × I} : winder p = 0 ↔ p ∈ curve := by
  rw [winder, ← across_eq_zero_iff]
  split_ifs with h <;> simp [h, Complex.exp_ne_zero]

lemma winder_eq_across {p : E2 × I} (h : ‖p.1‖ ≤ 2) : winder p = across p := by
  rw [winder]
  split_ifs with h0
  · exact h0.symm
  · rw [weightCut_eq_one h, Complex.ofReal_one, one_mul, Complex.exp_log h0]

lemma norm_le_one_of_mem_shadow {p : E2 × I} (h : p ∈ shadow) : ‖p.1‖ ≤ 1 := by
  have h1 := (sq_le_one_iff_abs_le_one _).2
    (abs_le_one_of_height_nonneg (p.2.2.1.trans h.2))
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, h.1]
  simpa using h1

lemma winder_eq_one {p : E2 × I} (h : 3 ≤ ‖p.1‖) : winder p = 1 := by
  have : across p ≠ 0 := fun h0 ↦ by
    linarith [norm_le_one_of_mem_shadow (curve_subset_shadow (across_eq_zero_iff.1 h0))]
  rw [winder, if_neg this, weightCut_eq_zero h]
  simp

lemma continuous_winder : Continuous winder := by
  have hcut : Continuous fun p : E2 × I ↦ ((weightCut p.1 : ℝ) : ℂ) := by
    unfold weightCut; fun_prop
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  by_cases h : p ∈ shadow
  · refine continuous_across.continuousAt.congr (Filter.eventuallyEq_of_mem
      ((isOpen_lt (by fun_prop : Continuous fun q : E2 × I ↦ ‖q.1‖) continuous_const).mem_nhds
        (show ‖p.1‖ < 2 by linarith [norm_le_one_of_mem_shadow h]))
      fun q hq ↦ (winder_eq_across (le_of_lt hq)).symm)
  · have ho := isCompact_shadow.isClosed.isOpen_compl.mem_nhds h
    refine ContinuousAt.congr ((hcut.continuousAt.mul
      (continuous_across.continuousAt.clog (across_mem_slitPlane h))).cexp)
      (Filter.eventuallyEq_of_mem ho fun q hq ↦ ?_)
    rw [winder, if_neg (Complex.slitPlane_ne_zero (across_mem_slitPlane hq))]
    rfl

lemma winder_mem_slitPlane_of_re_pos {p : E2 × I} (h : 0 < (across p).re) :
    winder p ∈ Complex.slitPlane := by
  have hne : across p ≠ 0 := fun h0 ↦ by simp [h0] at h
  rw [winder, if_neg hne, Complex.mem_slitPlane_iff, Complex.exp_re]
  left
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  rw [Complex.im_ofReal_mul, Complex.log_im]
  have ha := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h))
  obtain ⟨h0, h1⟩ := (projIcc 0 1 zero_le_one (3 - ‖p.1‖)).2
  show weightCut p.1 * (across p).arg ∈ _
  rw [weightCut]
  exact ⟨by nlinarith [Real.pi_pos, ha.1], by nlinarith [Real.pi_pos, ha.2]⟩

variable {X : Type} [TopologicalSpace X] {n : ℕ} (κ : Fin n → E2 → X)

/-- The function winding round all the arches: `winder` in each plane and one elsewhere. -/
def winding (p : X × I) : ℂ :=
  Function.extend (fun q : Fin n × E2 ↦ κ q.1 q.2) (fun q ↦ winder (q.2, p.2)) (fun _ ↦ 1) p.1

variable {κ} (hκ : ∀ i, IsOpenEmbedding (κ i))
  (hd : Pairwise fun i j ↦ Disjoint (range (κ i)) (range (κ j)))

include hκ hd in
lemma winding_planted (i : Fin n) (p : E2 × I) : winding κ (planted κ i p) = winder p := by
  have hinj : Injective fun q : Fin n × E2 ↦ κ q.1 q.2 := by
    rintro ⟨j, x⟩ ⟨k, y⟩ (e : κ j x = κ k y)
    obtain rfl : j = k := by
      by_contra hne
      exact (hd hne).notMem_of_mem_left ⟨x, rfl⟩ ⟨y, e.symm⟩
    exact Prod.ext rfl ((hκ j).injective e)
  exact hinj.extend_apply _ _ (i, p.1)

omit [TopologicalSpace X] in
lemma winding_of_notMem {p : X × I} (h : ∀ i, p.1 ∉ range (κ i)) : winding κ p = 1 :=
  Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ h q.1 ⟨q.2, hq⟩

include hκ hd in
lemma winding_eq_zero_iff {p : X × I} : winding κ p = 0 ↔ p ∈ ⋃ i, planted κ i '' curve := by
  constructor
  · intro h
    by_cases hp : ∀ i, p.1 ∉ range (κ i)
    · simp [winding_of_notMem hp] at h
    · push Not at hp
      obtain ⟨i, x, hx⟩ := hp
      obtain ⟨a, s⟩ := p
      obtain rfl : κ i x = a := hx
      rw [show ((κ i x, s) : X × I) = planted κ i (x, s) from rfl, winding_planted hκ hd] at h
      exact mem_iUnion.2 ⟨i, _, winder_eq_zero_iff.1 h, rfl⟩
  · intro h
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
    rw [winding_planted hκ hd, winder_eq_zero_iff]
    exact hq

include hκ hd in
lemma continuous_winding [T2Space X] : Continuous (winding κ) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  by_cases hp : ∀ i, p.1 ∉ range (κ i)
  · set K : Set X := ⋃ i, κ i '' Metric.closedBall 0 3
    have hK : IsClosed (Prod.fst ⁻¹' K : Set (X × I)) :=
      ((isCompact_iUnion fun i ↦
        (isCompact_closedBall _ _).image (hκ i).continuous).isClosed).preimage continuous_fst
    have hpK : p ∉ (Prod.fst ⁻¹' K : Set (X × I)) := fun h ↦ by
      obtain ⟨i, x, -, hx⟩ := mem_iUnion.1 h
      exact hp i ⟨x, hx⟩
    refine (continuousAt_const (y := (1 : ℂ))).congr (Filter.eventuallyEq_of_mem
      (hK.isOpen_compl.mem_nhds hpK)
      fun q hq ↦ ?_)
    show (1 : ℂ) = winding κ q
    by_cases hq' : ∀ i, q.1 ∉ range (κ i)
    · exact (winding_of_notMem hq').symm
    · push Not at hq'
      obtain ⟨i, x, hx⟩ := hq'
      obtain ⟨a, s⟩ := q
      obtain rfl : κ i x = a := hx
      have hx3 : 3 ≤ ‖x‖ := by
        by_contra hlt
        have hmem : κ i x ∈ K :=
          mem_iUnion.2 ⟨i, ⟨x, mem_closedBall_zero_iff.2 (not_le.1 hlt).le, rfl⟩⟩
        exact hq hmem
      exact ((winding_planted hκ hd i (x, s)).trans (winder_eq_one (p := (x, s)) hx3)).symm
  · push Not at hp
    obtain ⟨i, x, hx⟩ := hp
    obtain ⟨a, s⟩ := p
    obtain rfl : κ i x = a := hx
    have hc : ContinuousAt (winding κ ∘ planted κ i) (x, s) :=
      continuous_winder.continuousAt.congr
        (Filter.Eventually.of_forall fun q ↦ (winding_planted hκ hd i q).symm)
    exact (isOpenEmbedding_planted hκ i).continuousAt_iff.1 hc

include hκ hd in
/-- Along the top the function stays off the negative real axis. -/
lemma winding_top_mem_slitPlane (x : X) : winding κ (x, 1) ∈ Complex.slitPlane := by
  by_cases hp : ∀ i, x ∉ range (κ i)
  · rw [winding_of_notMem (p := (x, 1)) hp]
    exact Complex.one_mem_slitPlane
  · push Not at hp
    obtain ⟨i, y, rfl⟩ := hp
    rw [show ((κ i y, 1) : X × I) = planted κ i (y, 1) from rfl, winding_planted hκ hd]
    refine winder_mem_slitPlane_of_re_pos ?_
    rw [re_across]
    have := height_le_half (y 1)
    show 0 < (1 : ℝ) - height (y 1)
    linarith

include hκ hd in
/-- The function winds once round the circle about each arch. -/
lemma increment_winding_circle (i : Fin n) (g : C(Circle, {z : ℂ // z ≠ 0}))
    (hg : ∀ z, (g z : ℂ) = winding κ (planted κ i (circlePoint z))) :
    CircleWinding.increment g = 2 * π * Complex.I := by
  have hval : ∀ z : Circle, (g z : ℂ) = ((radius : ℝ) : ℂ) * (Complex.I * z) := fun z ↦ by
    have hre := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
    rw [hg, winding_planted hκ hd, winder_eq_across]
    · apply Complex.ext <;>
        simp [re_across, im_across, coe_circlePoint] <;> simp [circlePoint, height, radius]
    · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_two, EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_two, circlePoint, radius]
      nlinarith
  have h1 : HasLogShift (fun t ↦ (g (Circle.exp (2 * π * t)) : ℂ)) 1 := by
    have hne : ((radius : ℝ) : ℂ) * Complex.I ≠ 0 := by simp [radius]
    convert (hasLogShift_exp 0 1).const_mul hne using 1
    funext t
    rw [hval, Circle.coe_exp, ← mul_assoc]
    congr 2
    push_cast
    ring
  simpa using CircleWinding.increment_eq_of_hasLogShift g h1

end Canon.Arch

end

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.Algebra.Support

/-!
# Shifts with given differentials at finitely many points

A bump long in one coordinate and narrow in the others, times another coordinate, has a given
multiple of that coordinate as differential at its centre, while its derivative along the first
coordinate is as small as wanted.  Such bumps in disjoint small balls about finitely many points
give a shift along a coordinate which is strictly increasing there.

## Main results

* `TangleGeneral.Higher.exists_shift_eq_smul_proj`: **a shift with given differentials.**
-/

open Set Metric
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A shift in a small closed ball about one point. -/
theorem exists_shift_closedBall {a b : ι} (hab : a ≠ b) (x : ι → ℝ) (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ W : (ι → ℝ) → ℝ, ContDiff ℝ ∞ W ∧ tsupport W ⊆ closedBall x ρ ∧
      (∀ y, -1 < fderiv ℝ W y (Pi.single a 1)) ∧ W x = 0 ∧
      fderiv ℝ W x = γ • (ContinuousLinearMap.proj b : (ι → ℝ) →L[ℝ] ℝ) := by
  let φ : ContDiffBump (0 : ι → ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let P : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj b
  let G : (ι → ℝ) → ℝ := fun v ↦ P v * φ v
  have hG : ContDiff ℝ ∞ G := P.contDiff.mul φ.contDiff
  have hGc : HasCompactSupport G := φ.hasCompactSupport.mul_left
  have hd₀ : fderiv ℝ G 0 = P := by
    have h : G =ᶠ[𝓝 0] P := φ.eventuallyEq_one.mono fun v hv ↦ by simp [G, hv]
    rw [h.fderiv_eq, P.fderiv]
  obtain ⟨C, hC⟩ : ∃ C, ∀ v, ‖fderiv ℝ G v‖ ≤ C := by
    obtain ⟨C, hC⟩ := ((hG.continuous_fderiv (by simp)).norm).bddAbove_range_of_hasCompactSupport
      (hGc.fderiv ℝ).norm
    exact ⟨C, fun v ↦ hC ⟨v, rfl⟩⟩
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨δ, hδ, hδρ, hsmall⟩ : ∃ δ, 0 < δ ∧ δ ≤ ρ ∧ δ * |γ| * C / ρ < 1 := by
    refine ⟨min ρ (ρ / (|γ| * C + 1)), lt_min hρ (by positivity), min_le_left _ _, ?_⟩
    rw [div_lt_one hρ]
    have hpos : 0 < |γ| * C + 1 := by positivity
    calc min ρ (ρ / (|γ| * C + 1)) * |γ| * C
        ≤ ρ / (|γ| * C + 1) * (|γ| * C) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ < ρ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
          nlinarith
  let c : ι → ℝ := fun i ↦ if i = a then ρ⁻¹ else δ⁻¹
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ c i • ContinuousLinearMap.proj i
  let W : (ι → ℝ) → ℝ := fun y ↦ (γ * δ) * G (L (y - x))
  have hL : ∀ u, ‖L u‖ ≤ 1 → ‖u‖ ≤ ρ := fun u hu ↦ by
    refine (pi_norm_le_iff_of_nonneg hρ.le).2 fun i ↦ ?_
    have h := (norm_le_pi_norm (L u) i).trans hu
    change ‖c i * u i‖ ≤ 1 at h
    rw [norm_mul] at h
    by_cases hi : i = a
    · rw [show c i = ρ⁻¹ from if_pos hi, norm_inv, Real.norm_of_nonneg hρ.le,
        inv_mul_le_one₀ hρ] at h
      exact h
    · rw [show c i = δ⁻¹ from if_neg hi, norm_inv, Real.norm_of_nonneg hδ.le,
        inv_mul_le_one₀ hδ] at h
      exact h.trans hδρ
  have hd : ∀ y, HasFDerivAt W ((γ * δ) • (fderiv ℝ G (L (y - x))).comp L) y := fun y ↦ by
    have h := ((hG.differentiable (by simp) (L (y - x))).hasFDerivAt.comp y
      (L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x))).const_mul (γ * δ)
    simpa [W, Function.comp_def, ContinuousLinearMap.comp_id] using h
  refine ⟨W, ?_, ?_, fun y ↦ ?_, by simp [W, G], ?_⟩
  · exact contDiff_const.mul (hG.comp (L.contDiff.comp (contDiff_id.sub contDiff_const)))
  · refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
    have hφ : φ (L (y - x)) ≠ 0 := fun h ↦ hy (show (γ * δ) * (P (L (y - x)) * φ (L (y - x))) = 0 by
      rw [h, mul_zero, mul_zero])
    rw [mem_closedBall, dist_eq_norm]
    refine hL _ (le_of_lt ?_)
    have h := φ.support_eq ▸ (show L (y - x) ∈ Function.support φ from hφ)
    simpa [φ] using h
  · rw [(hd y).fderiv]
    have he : L (Pi.single a 1) = ρ⁻¹ • Pi.single a 1 := funext fun i ↦ by
      by_cases hi : i = a
      · subst hi; simp [L, c]
      · simp [L, c, hi]
    have hn : ‖fderiv ℝ G (L (y - x)) (Pi.single a 1)‖ ≤ C := by
      refine ((fderiv ℝ G _).le_opNorm _).trans ?_
      rw [show ‖(Pi.single a (1 : ℝ) : ι → ℝ)‖ = 1 by rw [Pi.norm_single]; simp, mul_one]
      exact hC _
    set t := fderiv ℝ G (L (y - x)) (Pi.single a 1) with ht
    show -1 < (γ * δ) * fderiv ℝ G (L (y - x)) (L (Pi.single a 1))
    rw [he, map_smul, ← ht, smul_eq_mul]
    have : |(γ * δ) * (ρ⁻¹ * t)| < 1 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hδ, abs_inv, abs_of_pos hρ]
      refine lt_of_le_of_lt ?_ hsmall
      rw [div_eq_mul_inv]
      have : |t| ≤ C := hn
      calc |γ| * δ * (ρ⁻¹ * |t|) ≤ |γ| * δ * (ρ⁻¹ * C) := by gcongr
        _ = δ * |γ| * C * ρ⁻¹ := by ring
    linarith [neg_abs_le ((γ * δ) * (ρ⁻¹ * t))]
  · rw [(hd x).fderiv, sub_self, map_zero, hd₀]
    refine ContinuousLinearMap.ext fun u ↦ ?_
    show (γ * δ) * (c b * u b) = γ * u b
    rw [show c b = δ⁻¹ from if_neg hab.symm]
    field_simp

/-- **A shift with given differentials at finitely many points of an open set**: smooth with
compact support in the set, zero at the points, and with derivative above minus one along the
shifted coordinate. -/
theorem exists_shift_eq_smul_proj {O : Set (ι → ℝ)} (hO : IsOpen O) {F : Finset (ι → ℝ)}
    (hF : ↑F ⊆ O) {a b : ι} (hab : a ≠ b) (γ : (ι → ℝ) → ℝ) :
    ∃ W : (ι → ℝ) → ℝ, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ tsupport W ⊆ O ∧
      (∀ y, -1 < fderiv ℝ W y (Pi.single a 1)) ∧ ∀ x ∈ F, W x = 0 ∧
        fderiv ℝ W x = γ x • (ContinuousLinearMap.proj b : (ι → ℝ) →L[ℝ] ℝ) := by
  classical
  have hball : ∀ x : F, ∃ ρ > 0, closedBall (x : ι → ℝ) ρ ⊆ O ∧
      ∀ z ∈ F, z ≠ x → 2 * ρ < dist z x := fun x ↦ by
    obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds (hF x.2))
    have hsep : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ z ∈ F, z ≠ x → 2 * ρ < dist z x := by
      refine (Finset.eventually_all F).2 fun z _ ↦ ?_
      by_cases hz : z = x
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd hz h
      · have := (continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero (2 : ℝ))
        exact (this.eventually_lt_const (dist_pos.2 hz)).mono fun ρ h _ ↦ h
    obtain ⟨ρ, ⟨hρsep, hρr⟩, hρ⟩ :=
      (((hsep.and (eventually_le_nhds hr)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨ρ, hρ, (closedBall_subset_closedBall hρr).trans hrO, hρsep⟩
  choose ρ hρ hρO hsep using hball
  choose W hW hWs hWa hW₀ hWd using fun x : F ↦
    exists_shift_closedBall hab (x : ι → ℝ) (γ x) (hρ x)
  have hdisj : ∀ x z : F, ∀ y, y ∈ tsupport (W x) → y ∈ tsupport (W z) → x = z :=
      fun x z y hx hz ↦ by
    by_contra hne
    have hne' : (z : ι → ℝ) ≠ x := fun h ↦ hne (Subtype.ext h.symm)
    have h₁ := hsep x z z.2 hne'
    have h₂ := hsep z x x.2 (Ne.symm hne')
    have h₃ := dist_triangle_left (z : ι → ℝ) x y
    have h₄ := mem_closedBall.1 (hWs x hx)
    have h₅ := mem_closedBall.1 (hWs z hz)
    rw [dist_comm (x : ι → ℝ)] at h₂
    linarith
  have hd : ∀ y, fderiv ℝ (fun y ↦ ∑ x, W x y) y = ∑ x, fderiv ℝ (W x) y := fun y ↦
    fderiv_fun_sum fun x _ ↦ (hW x).differentiable (by simp) y
  have hdz : ∀ x y, y ∉ tsupport (W x) → fderiv ℝ (W x) y = 0 := fun x y h ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦ h (tsupport_fderiv_subset ℝ h')
  have hsupp : tsupport (fun y ↦ ∑ x, W x y) ⊆ ⋃ x, tsupport (W x) := by
    refine closure_minimal (fun y hy ↦ ?_) (isClosed_iUnion_of_finite fun _ ↦ isClosed_tsupport _)
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact mem_iUnion_of_mem x (subset_tsupport _ hx)
  refine ⟨fun y ↦ ∑ x, W x y, ContDiff.sum fun x _ ↦ hW x, ?_,
    hsupp.trans (iUnion_subset fun x ↦ (hWs x).trans (hρO x)), fun y ↦ ?_, fun p hp ↦ ?_⟩
  · exact (isCompact_iUnion fun x ↦ (isCompact_closedBall _ _).of_isClosed_subset
      (isClosed_tsupport _) (hWs x)).of_isClosed_subset (isClosed_tsupport _) hsupp
  · rw [hd]
    by_cases h : ∃ x, y ∈ tsupport (W x)
    · obtain ⟨x, hx⟩ := h
      rw [Finset.sum_eq_single x (fun z _ hz ↦ hdz z y fun h' ↦ hz (hdisj z x y h' hx))
        (fun h ↦ absurd (Finset.mem_univ x) h)]
      exact hWa x y
    · rw [Finset.sum_eq_zero fun x _ ↦ hdz x y fun h' ↦ h ⟨x, h'⟩]
      simp
  · have hne : ∀ z : F, z ≠ ⟨p, hp⟩ → p ∉ tsupport (W z) := fun z hz h ↦ by
      have h₁ := hsep z p hp fun h' ↦ hz (Subtype.ext h'.symm)
      have h₂ := mem_closedBall.1 (hWs z h)
      linarith [hρ z]
    constructor
    · show ∑ x, W x p = 0
      rw [Finset.sum_eq_single ⟨p, hp⟩ (fun z _ hz ↦ image_eq_zero_of_notMem_tsupport (hne z hz))
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      exact hW₀ ⟨p, hp⟩
    · rw [hd, Finset.sum_eq_single ⟨p, hp⟩ (fun z _ hz ↦ hdz z p (hne z hz))
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      exact hWd ⟨p, hp⟩

end TangleGeneral.Higher

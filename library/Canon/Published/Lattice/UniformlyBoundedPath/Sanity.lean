/-
Tests for time-dependent interactions that are bounded uniformly in time.
-/
import Canon.Published.Lattice.BoundedPath.Sanity
import Canon.Published.Lattice.UniformlyBoundedPath

/-!
# Tests for time-dependent interactions bounded uniformly in time

* A continuous path of self-adjoint interactions with finite norm is bounded uniformly in time; for
  an interaction that does not depend on time this is the norm at one time.
* The Ising chain in the transverse field `t`, for `t` between `0` and `1`, has the norm `4` for the
  function `(1 + r) ^ (-2)`.
* On the chain there are paths with bounded `F`-norms that are not bounded uniformly in time.
* A few paths on a single site.
-/

namespace Published.Lattice

namespace UniformlyBoundedPathSanity

open FurtherTheorems.AutomorphicEquivalence Quantum.Lattice Set BoundedPathSanity
open StandardForms.SpectralFlow
open StandardForms.SpectralFlow.Sanity (interactionNorm_singleton_le)
open scoped ENNReal

section General

variable {V : Type*} [MetricSpace V] [DecidableEq V] {d : V → ℕ} {F : ℝ → ℝ}
  {Φ : ℝ → ∀ X : Finset V, VolumeOp d X}

/-- Value. If all terms have their largest norms at one time, then the norm of the path is the
`F`-norm at this time. -/
theorem interactionNorm_Icc_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, ‖Φ t X‖₊ ≤ ‖Φ s X‖₊) :
    interactionNorm F (Icc 0 1) Φ = interactionNorm F {s} Φ := by
  refine le_antisymm ?_ (interactionNorm_singleton_le hs Φ)
  rw [interactionNorm_eq]
  refine iSup₂_mono fun x y => ENNReal.div_le_div_right (ENNReal.tsum_le_tsum fun Z => ?_) _
  exact iSup₂_le fun t ht => ENNReal.coe_le_coe.2 (h t ht Z)

/-- Property. A continuous path of self-adjoint interactions is bounded uniformly in time if its
norm is finite; the `F`-norms at single times are then bounded. -/
theorem isUniformlyBoundedPath_iff : IsUniformlyBoundedPath F Φ ↔ (∃ C, IsDecayFunction V F C) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ t X)) ∧
      (∀ X, ContinuousOn (fun t => Φ t X) (Icc 0 1)) ∧ interactionNorm F (Icc 0 1) Φ < ∞ := by
  refine ⟨fun h => ⟨h.exists_isDecayFunction, h.isSelfAdjoint, h.continuousOn,
    h.interactionNorm_Icc_lt_top⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3, lt_of_le_of_lt ?_ h4⟩, h4⟩⟩
  exact iSup₂_le fun t ht => interactionNorm_singleton_le ht Φ

/-- Property. An interaction that does not depend on time is bounded uniformly in time if its
`F`-norm is finite. -/
theorem isUniformlyBoundedPath_const {Φ : ∀ X : Finset V, VolumeOp d X} :
    IsUniformlyBoundedPath F (fun _ => Φ) ↔ (∃ C, IsDecayFunction V F C) ∧
      (∀ X, IsSelfAdjoint (Φ X)) ∧ interactionNorm F {()} (fun _ => Φ) < ∞ := by
  rw [isUniformlyBoundedPath_iff,
    StandardForms.SpectralFlow.Sanity.interactionNorm_const F ⟨0, by simp⟩]
  exact ⟨fun h => ⟨h.1, h.2.1 0 (by simp), h.2.2.2⟩,
    fun h => ⟨h.1, fun _ _ => h.2.1, fun _ => continuousOn_const, h.2.2⟩⟩

end General

section Chain

variable {F : ℝ → ℝ} {K : ℝ}

/-- The terms of the Ising chain are largest in the strongest field. -/
theorem nnnorm_ising_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (X : Finset ℤ) :
    ‖ising t X‖₊ ≤ ‖ising 1 X‖₊ := by
  by_cases h : X.card = 1
  · rw [nnnorm_ising_of_card h, nnnorm_ising_of_card h, ← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm,
      Real.norm_of_nonneg ht.1, norm_one]
    exact ht.2
  · rw [ising, ising, if_neg h, if_neg h]

/-- Example. For the function `(1 + r) ^ (-2)` the Ising chain in the transverse field `t`, for the
times `t` between `0` and `1`, has the norm `4`. -/
theorem interactionNorm_Icc_ising :
    interactionNorm (fun r => ((1 + r) ^ 2)⁻¹) (Icc 0 1) ising = 4 := by
  rw [interactionNorm_Icc_eq (s := 1) (by simp) fun t ht X => nnnorm_ising_le ht X,
    interactionNorm_ising, nnnorm_one, ENNReal.coe_one, max_eq_right]
  norm_num

/-- Example. The Ising chain in the transverse field `t`, for the times `t` between `0` and `1`, is
bounded uniformly in time for every `F`-function `F` of the chain. -/
theorem isUniformlyBoundedPath_ising (hF : IsDecayFunction ℤ F K) :
    IsUniformlyBoundedPath F ising := by
  have h := isBoundedPath_ising hF
  refine ⟨h, ?_⟩
  rw [interactionNorm_Icc_eq (s := 1) (by simp) fun t ht X => nnnorm_ising_le ht X]
  exact (le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ) 1) => interactionNorm F {t} ising) 1
    (by simp)).trans_lt h.interactionNorm_lt_top

/-- A family of pulses: the pulse `m` is largest at the time `2 ^ (-m - 1)`. -/
noncomputable def pulse (m : ℕ) (t : ℝ) : ℝ :=
  min 1 (2 ^ (m + 1) * t) - min 1 (2 ^ m * t)

theorem pulse_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ pulse m t := by
  refine sub_nonneg.2 (min_le_min_left _ (mul_le_mul_of_nonneg_right ?_ ht))
  exact pow_le_pow_right₀ one_le_two m.le_succ

theorem sum_pulse_le {t : ℝ} (ht : 0 ≤ t) (S : Finset ℕ) : ∑ m ∈ S, pulse m t ≤ 1 := by
  obtain ⟨N, hN⟩ := S.exists_nat_subset_range
  refine (Finset.sum_le_sum_of_subset_of_nonneg hN fun m _ _ => pulse_nonneg m ht).trans ?_
  unfold pulse
  rw [Finset.sum_range_sub fun m => min 1 (2 ^ m * t)]
  have : 0 ≤ min 1 (2 ^ 0 * t) := by simp [ht]
  linarith [min_le_left 1 (2 ^ N * t)]

theorem pulse_peak (m : ℕ) : pulse m (2 ^ (m + 1))⁻¹ = 1 / 2 := by
  rw [pulse, mul_inv_cancel₀ (by positivity), pow_succ, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (by positivity)]
  norm_num

/-- The interaction in which every finite set of sites has its own pulse. Its terms are multiples of
the identity, and the pulse of a set with diameter `r` has the strength `F r`. -/
noncomputable def pulses (F : ℝ → ℝ) (t : ℝ) (X : Finset ℤ) : VolumeOp (fun _ : ℤ => 2) X :=
  ((F (Metric.diam (X : Set ℤ)) * pulse (Encodable.encode X) t : ℝ) : ℂ) • 1

theorem nnnorm_pulses (hF : IsDecayFunction ℤ F K) {t : ℝ} (ht : 0 ≤ t) (X : Finset ℤ) :
    (‖pulses F t X‖₊ : ℝ≥0∞) = ENNReal.ofReal (F (Metric.diam (X : Set ℤ))) *
      ENNReal.ofReal (pulse (Encodable.encode X) t) := by
  have h := (hF.pos _ (Metric.diam_nonneg (s := (X : Set ℤ)))).le
  rw [pulses, nnnorm_smul, nnnorm_one, mul_one, Complex.nnnorm_real, ← ENNReal.ofReal_mul h]
  exact Real.enorm_eq_ofReal (mul_nonneg h (pulse_nonneg _ ht))

/-- Example. The pulses have bounded `F`-norms, because `∑ m, pulse m t ≤ 1` at every time `t`. -/
theorem isBoundedPath_pulses (hF : IsDecayFunction ℤ F K) : IsBoundedPath F (pulses F) where
  exists_isDecayFunction := ⟨K, hF⟩
  isSelfAdjoint t _ X := IsSelfAdjoint.smul (Complex.conj_ofReal _)
    (IsSelfAdjoint.one (VolumeOp (fun _ : ℤ => 2) X))
  continuousOn X := by
    unfold pulses pulse
    exact Continuous.continuousOn (by fun_prop)
  interactionNorm_lt_top := by
    refine (iSup₂_le fun t ht => (interactionNorm_eq F _ t).trans_le
      (iSup₂_le fun x y => ?_)).trans_lt ENNReal.one_lt_top
    refine ENNReal.div_le_of_le_mul ?_
    calc ∑' Z : {Z : Finset ℤ // x ∈ Z ∧ y ∈ Z}, (‖pulses F t Z‖₊ : ℝ≥0∞)
        ≤ ∑' Z : {Z : Finset ℤ // x ∈ Z ∧ y ∈ Z}, ENNReal.ofReal (F (dist x y)) *
            ENNReal.ofReal (pulse (Encodable.encode (Z : Finset ℤ)) t) := by
          refine ENNReal.tsum_le_tsum fun Z => ?_
          rw [nnnorm_pulses hF ht.1]
          gcongr
          exact hF.antitoneOn dist_nonneg Metric.diam_nonneg (Metric.dist_le_diam_of_mem
            (Z : Finset ℤ).finite_toSet.isBounded Z.2.1 Z.2.2)
      _ ≤ ENNReal.ofReal (F (dist x y)) * ∑' m, ENNReal.ofReal (pulse m t) := by
          rw [ENNReal.tsum_mul_left]
          gcongr
          exact ENNReal.tsum_comp_le_tsum_of_injective
            (Encodable.encode_injective.comp Subtype.val_injective)
            fun m => ENNReal.ofReal (pulse m t)
      _ ≤ ENNReal.ofReal (F (dist x y)) * 1 := by
          gcongr
          rw [ENNReal.tsum_eq_iSup_sum]
          refine iSup_le fun S => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => pulse_nonneg m ht.1, ENNReal.ofReal_le_one]
          exact sum_pulse_le ht.1 S
      _ = 1 * ENNReal.ofReal (F (dist x y)) := mul_comm _ _

/-- Non-example. The pulses are not bounded uniformly in time: two sites at distance `n` lie in
`n - 1` different sets with three elements and diameter `n`. -/
theorem not_isUniformlyBoundedPath_pulses (hF : IsDecayFunction ℤ F K) :
    ¬ IsUniformlyBoundedPath F (pulses F) := by
  intro h
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h.interactionNorm_Icc_lt_top.ne
  refine hn.not_ge ?_
  have hd : dist (0 : ℤ) (2 * n + 1) = 2 * n + 1 := by
    rw [Int.dist_eq, Int.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    push_cast
    rfl
  have hN : (0 : ℝ) ≤ 2 * n + 1 := by positivity
  let Z (k : Fin (2 * n)) : {Z : Finset ℤ // 0 ∈ Z ∧ (2 * n + 1 : ℤ) ∈ Z} :=
    ⟨{0, (k + 1 : ℤ), (2 * n + 1 : ℤ)}, by simp⟩
  have hZ : Function.Injective Z := by
    intro j k hjk
    have h1 : (j + 1 : ℤ) ∈ ((Z k : Finset ℤ)) := by rw [← hjk]; simp [Z]
    simp only [Z, Finset.mem_insert, Finset.mem_singleton] at h1
    exact Fin.ext (by omega)
  have hdiam (k : Fin (2 * n)) : Metric.diam ((Z k : Finset ℤ) : Set ℤ) ≤ 2 * n + 1 := by
    have hmem (x : ℤ) (hx : x ∈ (Z k : Finset ℤ)) : 0 ≤ x ∧ x ≤ 2 * n + 1 := by
      simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    refine Metric.diam_le_of_forall_dist_le hN fun x hx y hy => ?_
    have h1 := hmem x hx
    have h2 := hmem y hy
    rw [Int.dist_eq, abs_sub_le_iff]
    constructor <;> norm_cast <;> omega
  have hsup (k : Fin (2 * n)) : ENNReal.ofReal (F (2 * n + 1)) * ENNReal.ofReal (1 / 2) ≤
      ⨆ t ∈ Icc (0 : ℝ) 1, (‖pulses F t (Z k)‖₊ : ℝ≥0∞) := by
    have ht : (2 ^ (Encodable.encode (Z k : Finset ℤ) + 1))⁻¹ ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)⟩
    refine le_trans ?_ (le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ) 1) =>
      (‖pulses F t (Z k)‖₊ : ℝ≥0∞)) _ ht)
    rw [nnnorm_pulses hF ht.1, pulse_peak]
    gcongr
    exact hF.antitoneOn Metric.diam_nonneg hN (hdiam k)
  refine le_trans ?_ (le_iSup₂ (f := fun x y : ℤ => (∑' Z : {Z : Finset ℤ // x ∈ Z ∧ y ∈ Z},
    ⨆ t ∈ Icc (0 : ℝ) 1, (‖pulses F t Z‖₊ : ℝ≥0∞)) / ENNReal.ofReal (F (dist x y))) 0 (2 * n + 1))
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa [hd] using hF.pos _ hN))
    (Or.inl ENNReal.ofReal_ne_top), hd]
  calc (n : ℝ≥0∞) * ENNReal.ofReal (F (2 * n + 1))
      = ∑ _k : Fin (2 * n), ENNReal.ofReal (F (2 * n + 1)) * ENNReal.ofReal (1 / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
          ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, Nat.cast_mul, Nat.cast_ofNat,
          mul_comm _ 2⁻¹, mul_mul_mul_comm, ENNReal.mul_inv_cancel two_ne_zero (by simp), one_mul]
    _ ≤ ∑ k : Fin (2 * n), ⨆ t ∈ Icc (0 : ℝ) 1, (‖pulses F t (Z k)‖₊ : ℝ≥0∞) :=
        Finset.sum_le_sum fun k _ => hsup k
    _ ≤ _ := by
        rw [← tsum_fintype (L := .unconditional _)]
        exact ENNReal.tsum_comp_le_tsum_of_injective hZ
          fun Z : {Z : Finset ℤ // 0 ∈ Z ∧ (2 * n + 1 : ℤ) ∈ Z} =>
            ⨆ t ∈ Icc (0 : ℝ) 1, (‖pulses F t Z‖₊ : ℝ≥0∞)

/-- Non-example. Bounded `F`-norms at the single times are not enough. -/
theorem exists_isBoundedPath_not_isUniformlyBoundedPath :
    ∃ (F : ℝ → ℝ) (Φ : ℝ → ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X),
      IsBoundedPath F Φ ∧ ¬ IsUniformlyBoundedPath F Φ :=
  exists_isDecayFunction_int.elim fun _ hF =>
    ⟨_, _, isBoundedPath_pulses hF, not_isUniformlyBoundedPath_pulses hF⟩

end Chain

section Site

/-- Example. The multiple `t` of the identity on a single site is bounded uniformly in time. -/
theorem isUniformlyBoundedPath_site : IsUniformlyBoundedPath (V := Unit) (d := fun _ => 2)
    (fun _ => 1) fun t _ => (t : ℂ) • 1 := by
  refine ⟨isBoundedPath_site, ?_⟩
  rw [interactionNorm_Icc_eq (s := 1) (by simp) fun t ht X => ?_, interactionNorm_unit]
  · simp
  · rw [nnnorm_smul, nnnorm_smul, Complex.nnnorm_real, Complex.nnnorm_real, nnnorm_one]
    gcongr
    simpa [← NNReal.coe_le_coe, abs_of_nonneg ht.1] using ht.2

end Site

end UniformlyBoundedPathSanity

end Published.Lattice

import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.DilogExponent
import Canon.VolumeConjecture.Modularity.Proofs.Distribution
import Canon.VolumeConjecture.Modularity.Proofs.Reciprocity

/-!
# Expansions of the sums over progressions

As the level `M` grows, `progressionDilog c e M σ lam` is `(M / c) dilog lam` plus a series in
`M⁻¹` with coefficients holomorphic in `lam` on the strip, uniformly in `σ` and on compact sets.
The constant of the reciprocity, its value at `σ = lam = 0`, is
`log M / 2 - π i M / (12 c)` plus a series in `M⁻¹`.

## Main definitions

* `VolumeConjecture.ModularityAux.progressionCoeff`: the coefficients at `lam` in the strip.
* `VolumeConjecture.ModularityAux.endpointCoeff`: the coefficients of the constant.

## Main results

* `VolumeConjecture.ModularityAux.exists_norm_progressionDilog_sub_sum_le`
* `VolumeConjecture.ModularityAux.exists_norm_progressionDilog_zero_sub_sum_le`
-/

noncomputable section

open Complex Filter Set Metric Canon.QuantumDilog
open scoped Real

namespace VolumeConjecture.ModularityAux

open Expansion

variable {c : ℕ} {e : ℤ}

/-- The coefficients of the expansion of `progressionDilog` at a point of the strip. -/
def progressionCoeff (c : ℕ) (e σ : ℤ) (i : ℕ) (lam : ℂ) : ℂ :=
  ∑ g ∈ Finset.range c,
    translateCoeff (endpointShift c e σ g) dilog dilogCoeff i ((g + lam) / c)

/-- The coefficients of the expansion of the constant `progressionDilog c e M 0 0`. -/
def endpointCoeff (c : ℕ) (e : ℤ) (i : ℕ) : ℂ :=
  ∑ g ∈ Finset.Ico 1 c, translateCoeff (endpointShift c e 0 g) dilog dilogCoeff i (g / c) +
    if i = 0 then π * I / 4 else if i = 1 then -(π * I / 12) else 0

/-- The strip maps into itself under `lam ↦ (g + lam) / c`, `g < c`. -/
theorem mapsTo_progression {g : ℕ} (hg : g < c) :
    MapsTo (fun lam : ℂ => (g + lam) / c) {t : ℂ | 0 < t.re ∧ t.re < 1}
      {t : ℂ | 0 < t.re ∧ t.re < 1} := by
  intro t ht
  have hg' : (g : ℝ) + 1 ≤ c := by exact_mod_cast hg
  have hcR : (0 : ℝ) < c := lt_of_lt_of_le (by positivity) hg'
  simp only [mem_ofPred_eq, div_natCast_re, add_re, natCast_re] at ht ⊢
  exact ⟨div_pos (add_pos_of_nonneg_of_pos g.cast_nonneg ht.1) hcR,
    (div_lt_one hcR).2 (by linarith [ht.2])⟩

/-- The coefficients are holomorphic on the strip. -/
theorem differentiableOn_progressionCoeff (c : ℕ) (e σ : ℤ) (i : ℕ) :
    DifferentiableOn ℂ (progressionCoeff c e σ i) {t : ℂ | 0 < t.re ∧ t.re < 1} :=
  DifferentiableOn.fun_sum fun _ hg =>
    (differentiableOn_translateCoeff
      ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const))
      differentiableOn_dilog differentiableOn_dilogCoeff _ i).comp
      (by fun_prop) (mapsTo_progression (Finset.mem_range.1 hg))

/-- The expansion of `levelDilog L (w + s / L)` on compact subsets of the strip. -/
theorem exists_norm_levelDilog_translate_sub_sum_le {Z : Set ℂ} (hZ : IsCompact Z)
    (hZs : Z ⊆ {t : ℂ | 0 < t.re ∧ t.re < 1}) (s : ℂ) (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ w ∈ Z,
      ‖levelDilog L (w + s / L) - L * dilog w -
          ∑ i ∈ Finset.range (m + 1), translateCoeff s dilog dilogCoeff i w / (L : ℂ) ^ i‖ ≤
        C / L ^ (m + 1) := by
  have hopen : IsOpen {t : ℂ | 0 < t.re ∧ t.re < 1} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  obtain ⟨R, hR, hsub⟩ := hZ.exists_cthickening_subset_open hopen hZs
  obtain ⟨δ, B, hδ, hs⟩ := exists_substrip hsub hZ.cthickening
  obtain ⟨C, hC⟩ := exists_norm_levelDilog_sub_sum_le hδ B m
  obtain ⟨C', L₁, hL₁, hT⟩ := exists_norm_translate_sub_sum_le hopen differentiableOn_dilog
    differentiableOn_dilogCoeff hZ hZs s m
  refine ⟨C + C', max (max 1 L₁) (‖s‖ / R), fun L hL w hw => ?_⟩
  have h1 : 1 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL0 : 0 < L := one_pos.trans_le h1
  have hw' : w + s / L ∈ cthickening R Z := by
    refine mem_cthickening_of_dist_le _ w R Z hw ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_div, norm_real, Real.norm_eq_abs,
      abs_of_pos hL0, div_le_iff₀ hL0, ← div_le_iff₀' hR]
    exact (le_max_right _ _).trans hL
  obtain ⟨hs1, hs2, hs3⟩ := hs _ hw'
  rw [add_div, sub_sub]
  refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le_of_le (hC L h1 _ hs1 hs2 hs3)
    (hT L (((le_max_right _ _).trans (le_max_left _ _)).trans hL) w hw))
  ring

/-- The displacement depends only on the residue of `σ`. -/
theorem endpointShift_emod (c : ℕ) (e σ : ℤ) (g : ℕ) :
    endpointShift c e (σ % c) g = endpointShift c e σ g := by
  rw [endpointShift, endpointShift, Int.emod_add_emod]

/-- **Expansion of the sums over progressions.** -/
theorem exists_norm_progressionDilog_sub_sum_le (hc : 0 < c) (e : ℤ) {Z : Set ℂ}
    (hZ : IsCompact Z) (hZs : Z ⊆ {t : ℂ | 0 < t.re ∧ t.re < 1}) (m : ℕ) :
    ∃ C M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ (σ : ℤ), ∀ lam ∈ Z,
      ‖progressionDilog c e M σ lam - (M / c : ℝ) * dilog lam -
          ∑ i ∈ Finset.range (m + 1), progressionCoeff c e σ i lam / (M : ℂ) ^ i‖ ≤
        C / M ^ (m + 1) := by
  have hg : ∀ (r g : ℕ), ∃ C L₀ : ℝ, g < c → ∀ L : ℝ, L₀ ≤ L → ∀ lam ∈ Z,
      ‖levelDilog L ((g + lam) / c + endpointShift c e r g / L) - L * dilog ((g + lam) / c) -
          ∑ i ∈ Finset.range (m + 1),
            translateCoeff (endpointShift c e r g) dilog dilogCoeff i ((g + lam) / c) /
              (L : ℂ) ^ i‖ ≤ C / L ^ (m + 1) := fun r g => by
    by_cases hg : g < c
    · obtain ⟨C, L₀, hC⟩ := exists_norm_levelDilog_translate_sub_sum_le
        (hZ.image (f := fun lam : ℂ => (g + lam) / c) (by fun_prop))
        ((image_mono hZs).trans (mapsTo_progression hg).image_subset)
        (endpointShift c e r g : ℂ) m
      exact ⟨C, L₀, fun _ L hL lam hlam => hC L hL _ (mem_image_of_mem _ hlam)⟩
    · exact ⟨0, 0, fun h => absurd h hg⟩
  choose C L₀ hC using hg
  refine ⟨∑ r ∈ Finset.range c, ∑ g ∈ Finset.range c, |C r g|,
    max 1 (∑ r ∈ Finset.range c, ∑ g ∈ Finset.range c, |L₀ r g|), fun M hM σ lam hlam => ?_⟩
  have hM0 : 0 < M := one_pos.trans_le ((le_max_left _ _).trans hM)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = σ % c :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg σ (Int.natCast_ne_zero.2 hc.ne'))⟩
  have hrc : r ∈ Finset.range c := Finset.mem_range.2 <| by
    have := Int.emod_lt_of_pos σ (Int.natCast_pos.2 hc); omega
  have hshift : ∀ g, endpointShift c e σ g = endpointShift c e r g := fun g => by
    rw [hr, endpointShift_emod]
  obtain ⟨ht0, ht1⟩ := hZs hlam
  have hsum : (M / c : ℝ) * dilog lam = ∑ g ∈ Finset.range c, (M : ℂ) * dilog ((g + lam) / c) := by
    rw [← Finset.mul_sum, sum_dilog_progression hc ht0 ht1]
    push_cast
    ring
  simp only [progressionDilog, progressionCoeff, hsum, Finset.sum_div, hshift]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le_of_le _ fun g hg =>
      hC r g (Finset.mem_range.1 hg) M ?_ lam hlam) ?_
  · refine le_trans ?_ ((le_max_right _ _).trans hM)
    refine (le_abs_self _).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => abs_nonneg _)
      hrc)
    exact Finset.single_le_sum (f := fun y => |L₀ r y|) (fun y _ => abs_nonneg _) hg
  · refine le_trans ?_ (Finset.single_le_sum (f := fun x => ∑ g ∈ Finset.range c,
      |C x g| / M ^ (m + 1)) (fun x _ => by positivity) hrc)
    exact Finset.sum_le_sum fun g _ => div_le_div_of_nonneg_right (le_abs_self _) (by positivity)

/-- The classical dilogarithms at the interior points `g / c`. -/
theorem sum_dilog_natCast_div (hc : 0 < c) :
    ∑ g ∈ Finset.Ico 1 c, dilog (g / c) = π * I / 12 * (1 - 1 / c) := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
  have hrefl : ∑ g ∈ Finset.Ico 1 c, dilog ((c - g : ℕ) / c) =
      ∑ g ∈ Finset.Ico 1 c, dilog (g / c) := by
    refine Finset.sum_nbij' (fun g => c - g) (fun g => c - g) ?_ ?_ ?_ ?_ fun g _ => rfl <;>
      intro g hg <;> simp only [Finset.mem_Ico] at hg ⊢ <;> omega
  have hpoly : ∀ n : ℕ, ∑ g ∈ Finset.range n, ((2 * (g / c : ℂ) - 1) ^ 2 / 2 - 1 / 6) =
      (2 * n * (n - 1) * (2 * n - 1) / (6 * c ^ 2) - n * (n - 1) / c + n / 2 - n / 6 : ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  have h2 : 2 * ∑ g ∈ Finset.Ico 1 c, dilog (g / c) =
      ∑ g ∈ Finset.Ico 1 c, -(π * I / 2 * ((2 * (g / c : ℂ) - 1) ^ 2 / 2 - 1 / 6)) := by
    nth_rw 1 [two_mul]
    nth_rw 2 [← hrefl]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    simp only [Finset.mem_Ico] at hg
    have hgc : (g : ℝ) < c := by exact_mod_cast hg.2
    have hg0 : (0 : ℝ) < g := by exact_mod_cast hg.1
    have hre : ((g : ℂ) / c).re = (g : ℝ) / c := by simp [div_natCast_re]
    rw [show (((c - g : ℕ) : ℂ)) / c = 1 - g / c by rw [Nat.cast_sub hg.2.le]; field_simp,
      dilog_add_dilog_one_sub (hre ▸ div_pos hg0 hcR) (hre ▸ (div_lt_one hcR).2 hgc)]
  have h3 : ∑ g ∈ Finset.Ico 1 c, ((2 * (g / c : ℂ) - 1) ^ 2 / 2 - 1 / 6) =
      ∑ g ∈ Finset.range c, ((2 * (g / c : ℂ) - 1) ^ 2 / 2 - 1 / 6) - 1 / 3 := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hc]
    norm_num
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, h3, hpoly] at h2
  refine mul_left_cancel₀ two_ne_zero (h2.trans ?_)
  field_simp
  ring

/-- **Expansion of the constant of the reciprocity.** -/
theorem exists_norm_progressionDilog_zero_sub_sum_le (hc : 0 < c) (e : ℤ) (m : ℕ) :
    ∃ C M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
      ‖progressionDilog c e M 0 0 - ((Real.log M / 2 : ℝ) - π * I * M / (12 * c)) -
          ∑ i ∈ Finset.range (m + 1), endpointCoeff c e i / (M : ℂ) ^ i‖ ≤ C / M ^ (m + 1) := by
  have hg : ∀ g : ℕ, ∃ C L₀ : ℝ, g ∈ Finset.Ico 1 c → ∀ L : ℝ, L₀ ≤ L →
      ‖levelDilog L (g / c + endpointShift c e 0 g / L) - L * dilog (g / c) -
          ∑ i ∈ Finset.range (m + 1),
            translateCoeff (endpointShift c e 0 g) dilog dilogCoeff i (g / c) / (L : ℂ) ^ i‖ ≤
        C / L ^ (m + 1) := fun g => by
    by_cases hg : g ∈ Finset.Ico 1 c
    · have hmem : (g : ℂ) / c ∈ {t : ℂ | 0 < t.re ∧ t.re < 1} := by
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hg
        have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
        rw [mem_ofPred_eq, show ((g : ℂ) / c).re = (g : ℝ) / c by simp [div_natCast_re]]
        exact ⟨div_pos (by exact_mod_cast h1) hcR, (div_lt_one hcR).2 (by exact_mod_cast h2)⟩
      obtain ⟨C, L₀, hC⟩ := exists_norm_levelDilog_translate_sub_sum_le
        (isCompact_singleton (x := (g : ℂ) / c)) (singleton_subset_iff.2 hmem)
        (endpointShift c e 0 g : ℂ) m
      exact ⟨C, L₀, fun _ L hL => hC L hL _ rfl⟩
    · exact ⟨0, 0, fun h => absurd h hg⟩
  choose C L₀ hC using hg
  refine ⟨(∑ g ∈ Finset.Ico 1 c, |C g|) + π, max 1 (∑ g ∈ Finset.Ico 1 c, |L₀ g|), fun M hM => ?_⟩
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  have hM0 : 0 < M := one_pos.trans_le hM1
  have hMC : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM0.ne'
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  set rest : ℕ → ℂ := fun i => if i = 0 then π * I / 4 else if i = 1 then -(π * I / 12) else 0
    with hrest
  have hlast : ‖(π * I / 4 - π * I / (12 * M) : ℂ) -
      ∑ i ∈ Finset.range (m + 1), rest i / (M : ℂ) ^ i‖ ≤ π / M ^ (m + 1) := by
    rcases m with - | m
    · simp only [hrest, zero_add, Finset.sum_range_one, if_true, pow_zero, div_one,
        sub_sub_cancel_left,
        norm_neg, norm_div, norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one,
        abs_of_pos Real.pi_pos, abs_of_pos hM0, pow_one]
      norm_num
      rw [div_le_div_iff₀ (by positivity) hM0]
      nlinarith [Real.pi_pos]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp [hrest]
      rw [show (π : ℂ) * I / 4 - π * I / (12 * M) - (-(π * I / 12) / M + π * I / 4) = 0 by
        field_simp; ring, norm_zero]
      positivity
  have hfirst : levelDilog M ((((0 : ℕ) : ℂ) + 0) / c + endpointShift c e 0 0 / M) =
      (Real.log M / 2 : ℝ) - π * I * M / 12 + π * I / 4 - π * I / (12 * M) := by
    rw [← levelDilog_endpoint hM1]
    congr 1
    simp [endpointShift]
    ring
  have hstrip := sum_dilog_natCast_div hc
  rw [progressionDilog, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hc, hfirst]
  simp only [zero_add, add_zero, endpointCoeff, add_div, Finset.sum_add_distrib, Finset.sum_div]
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le_of_le (norm_sum_le_of_le _ fun g hg =>
    (hC g hg M ?_).trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))) hlast)
  · simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hstrip]
    field_simp
    ring
  · exact ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun y => |L₀ y|) (fun y _ => abs_nonneg _) hg)).trans
        ((le_max_right _ _).trans hM)

end VolumeConjecture.ModularityAux

end

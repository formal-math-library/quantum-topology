import Canon.Other.Proofs.QuantumInvariant.HabiroRing
import Canon.VolumeConjecture.Modularity.Proofs.LevelShift

/-!
# Reciprocity for q-Pochhammer products at a cusp

Let `a e - b c = 1`, `0 < c`, `M = c x + e ≥ 1` and `ω = exp (-2 π i (a x + b) / M)`.  The points
`j / (c M) - j a / c` of the product `∏ (1 - ω ^ j)` fall into `c` progressions of step `1 / M`,
so a product of length `r` is a quotient of exponentials of sums of `c` quantum dilogarithms of
level `M`, times the product of length `⌊r / M⌋` at `exp (-2 π i x)`, which collects the
crossings of an integer.

## Main definitions

* `VolumeConjecture.ModularityAux.cuspRoot`: the root `ω`, in terms of `M`.
* `VolumeConjecture.ModularityAux.progressionDilog`: the sum over the `c` progressions.

## Main results

* `VolumeConjecture.ModularityAux.qPochhammer_mul_exp_progressionDilog`: the reciprocity.
-/

noncomputable section

open Complex Finset
open scoped Real

namespace VolumeConjecture.ModularityAux

open Canon (qPochhammer)
open Expansion

/-- The root `exp (2 π i (1 / (c M) - a / c))`. -/
def cuspRoot (a : ℤ) (c : ℕ) (M : ℝ) : ℂ := exp (2 * π * I * (1 / (c * M) - a / c))

/-- The displacement, in units of `1/M`, of the `g`-th progression from `(g + lam) / c`. -/
def endpointShift (c : ℕ) (e σ : ℤ) (g : ℕ) : ℝ := 1 / 2 - (((σ + e * g) % c : ℤ) : ℝ) / c

/-- The sum of the quantum dilogarithms of level `M` over the `c` progressions. -/
def progressionDilog (c : ℕ) (e : ℤ) (M : ℝ) (σ : ℤ) (lam : ℂ) : ℂ :=
  ∑ g ∈ range c, levelDilog M ((g + lam) / c + endpointShift c e σ g / M)

variable {a b e : ℤ} {c : ℕ} {x M : ℝ}

/-- The root is `exp (-2 π i γ x)`. -/
theorem cuspRoot_eq (hc : 0 < c) (hdet : a * e - b * c = 1) (hM : (c : ℝ) * x + e ≠ 0) :
    cuspRoot a c (c * x + e) = exp (-(2 * π * I * (((a * x + b) / (c * x + e) : ℝ) : ℂ))) := by
  generalize hD : (c : ℝ) * x + e = D at hM ⊢
  have h : (a * x + b) / D = (a : ℝ) / c - 1 / (c * D) := by
    have h1 : (a : ℝ) * e - b * c = 1 := by exact_mod_cast hdet
    have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
    field_simp
    linear_combination (a : ℝ) * hD - h1
  rw [cuspRoot, h]
  push_cast
  ring_nf

/-- A point of a progression that passes `(g + lam) / c` gives the matching power of the root. -/
theorem exp_progression_point (hc : 0 < c) (hae : (c : ℤ) ∣ a * e - 1) {j : ℕ} {G : ℤ}
    (hG : (c : ℤ) ∣ j + e * G) :
    exp (2 * π * I * ((G + j / M) / c : ℂ)) = cuspRoot a c M ^ j := by
  obtain ⟨k, hk⟩ : (c : ℤ) ∣ G + a * j := by
    rw [show G + a * j = a * (j + e * G) - (a * e - 1) * G by ring]
    exact dvd_sub (hG.mul_left a) (hae.mul_right G)
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  rw [cuspRoot, ← exp_nat_mul, exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  rw [show (G : ℂ) = c * k - a * j by
    rw [eq_sub_iff_add_eq]; exact_mod_cast hk]
  by_cases hM : (M : ℂ) = 0
  · rw [hM]; field_simp; ring
  · field_simp; ring

/-- The displacement of a progression lies in `(-1/2, 1/2]`. -/
theorem neg_half_lt_endpointShift (hc : 0 < c) (e σ : ℤ) (g : ℕ) :
    -(1 / 2) < endpointShift c e σ g ∧ endpointShift c e σ g ≤ 1 / 2 := by
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
  have h1 := Int.emod_nonneg (σ + e * g) (Int.natCast_ne_zero.2 hc.ne')
  have h2 := Int.emod_lt_of_pos (σ + e * g) (Int.natCast_pos.2 hc)
  have h1' : (0 : ℝ) ≤ (((σ + e * g) % c : ℤ) : ℝ) := by exact_mod_cast h1
  have h2' : (((σ + e * g) % c : ℤ) : ℝ) < c := by exact_mod_cast h2
  rw [endpointShift]
  constructor
  · linarith [(div_lt_one hcR).2 h2']
  · linarith [div_nonneg h1' hcR.le]

/-- One step of the product moves exactly one progression by `1/M`. -/
theorem progressionDilog_sub_succ (hc : 0 < c) (hae : (c : ℤ) ∣ a * e - 1) (hM : 1 ≤ M) (σ : ℤ)
    {lam : ℝ} (h0 : 0 ≤ lam + 1 / M) (h1 : lam + 1 / M < 1) {g : ℕ} (hg : g < c)
    (hdvd : (c : ℤ) ∣ σ + 1 + e * g)
    (hne : exp (2 * π * I * ((g + (lam + 1 / M)) / c : ℂ)) ≠ 1) :
    progressionDilog c e M σ lam - progressionDilog c e M (σ + 1) ((lam + 1 / M : ℝ) : ℂ) =
      log (1 - exp (2 * π * I * ((g + (lam + 1 / M)) / c : ℂ))) := by
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hM0 : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 (zero_lt_one.trans_le hM).ne'
  have hcast : (g : ℂ) + (lam + 1 / M) = (((g : ℝ) + (lam + 1 / M) : ℝ) : ℂ) := by push_cast; rfl
  have hpos : 0 < (g : ℝ) + (lam + 1 / M) := by
    refine lt_of_le_of_ne (add_nonneg g.cast_nonneg h0) fun h => hne ?_
    rw [hcast, ← h]
    simp
  have hlt : (g : ℝ) + (lam + 1 / M) < c := by
    have : (g : ℝ) + 1 ≤ c := by exact_mod_cast hg
    linarith
  have hz0 : (σ + 1 + e * g) % c = 0 := Int.emod_eq_zero_of_dvd hdvd
  have hstep : ∀ x : ℤ, (x + 1) % c ≠ 0 → (x + 1) % c = x % c + 1 := fun x hx => by
    have h1 := Int.emod_nonneg x (Int.natCast_ne_zero.2 hc.ne')
    have h2 := Int.emod_lt_of_pos x (Int.natCast_pos.2 hc)
    rcases (show x % c + 1 = c ∨ x % c + 1 < c by omega) with h | h
    · exact absurd (by rw [← Int.emod_add_emod, h, Int.emod_self]) hx
    · rw [← Int.emod_add_emod, Int.emod_eq_of_lt (by omega) h]
  have hlast : (σ + e * g) % c = c - 1 := by
    have h1 := Int.emod_nonneg (σ + e * g) (Int.natCast_ne_zero.2 hc.ne')
    have h2 := Int.emod_lt_of_pos (σ + e * g) (Int.natCast_pos.2 hc)
    rcases (show (σ + e * g) % c + 1 = c ∨ (σ + e * g) % c + 1 < c by omega) with h | h
    · omega
    · rw [show σ + 1 + e * g = σ + e * g + 1 by ring, ← Int.emod_add_emod,
        Int.emod_eq_of_lt (by omega) h] at hz0
      omega
  rw [progressionDilog, progressionDilog, ← sum_sub_distrib, sum_eq_single g]
  · rw [← levelDilog_sub_of_mem_strip hM]
    · congr 1 <;> congr 1
      · rw [endpointShift, hlast]
        push_cast
        field_simp
        ring
      · rw [endpointShift, hz0]
        push_cast
        field_simp
        ring
    · rw [hcast, div_natCast_re, ofReal_re]
      exact div_pos hpos hcR
    · rw [hcast, div_natCast_re, ofReal_re]
      exact (div_lt_one hcR).2 hlt
  · intro g' hg' hne'
    have hne0 : (σ + 1 + e * g') % c ≠ 0 := fun h => hne' <| by
      have h3 : (c : ℤ) ∣ (g' : ℤ) - g := by
        rw [show (g' : ℤ) - g = a * ((σ + 1 + e * g') - (σ + 1 + e * g)) -
          (a * e - 1) * (g' - g) by ring]
        exact dvd_sub ((dvd_sub (Int.dvd_of_emod_eq_zero h) hdvd).mul_left a) (hae.mul_right _)
      have h4 := Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.2 ⟨by
        have := mem_range.1 hg'; omega, by have := mem_range.1 hg'; omega⟩)
      omega
    rw [show σ + 1 + e * g' = σ + e * g' + 1 by ring] at hne0
    rw [sub_eq_zero]
    congr 1
    simp only [endpointShift, show σ + 1 + e * g' = σ + e * g' + 1 by ring, hstep _ hne0]
    push_cast
    field_simp
    ring
  · exact fun h => absurd (mem_range.2 hg) h

/-- Moving the window of the progressions by one is one dual difference equation. -/
theorem progressionDilog_sub_window (hc : 0 < c) (hM : 1 ≤ M) (σ : ℤ) {lam : ℝ}
    (h : |lam / c + endpointShift c e σ 0 / M| < 1 / (2 * M)) :
    progressionDilog c e M σ lam - progressionDilog c e M (σ + e) ((lam + 1 : ℝ) : ℂ) =
      log (1 - exp (2 * π * I * (M * (lam / c + endpointShift c e σ 0 / M) + 1 / 2 : ℂ))) := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hsum : progressionDilog c e M (σ + e) ((lam + 1 : ℝ) : ℂ) =
      ∑ g ∈ range c, levelDilog M (((g + 1 : ℕ) + lam) / c + endpointShift c e σ (g + 1) / M) := by
    refine sum_congr rfl fun g _ => ?_
    simp only [endpointShift]
    push_cast
    ring_nf
  rw [progressionDilog, hsum, ← sum_sub_distrib,
    sum_range_sub' (fun g => levelDilog M ((g + lam) / c + endpointShift c e σ g / M)),
    show ((c : ℂ) + lam) / c + endpointShift c e σ c / M =
      (lam / c + endpointShift c e σ 0 / M : ℂ) + 1 by
        simp [endpointShift, add_div, hcC]; ring]
  simp only [CharP.cast_eq_zero, zero_add]
  refine levelDilog_sub_levelDilog_add_one hM ?_
  rwa [show (lam : ℂ) / c + endpointShift c e σ 0 / M =
    ((lam / c + endpointShift c e σ 0 / M : ℝ) : ℂ) by push_cast; rfl, ofReal_re]

/-- One step of the product, at a window `[-K, c - K)` of the progressions. -/
theorem exp_progressionDilog_step (hc : 0 < c) (hae : (c : ℤ) ∣ a * e - 1) (hM : 1 ≤ M) {r K : ℕ}
    (hω : cuspRoot a c M ^ (r + 1) ≠ 1) (hK : (K : ℝ) ≤ r / M + 1 / M)
    (hK' : (r : ℝ) / M + 1 / M < K + 1) :
    exp (progressionDilog c e M (r - e * K) ((r / M - K : ℝ) : ℂ)) =
      (1 - cuspRoot a c M ^ (r + 1)) * exp (progressionDilog c e M ((r + 1 : ℕ) - e * K)
        ((((r + 1 : ℕ) : ℝ) / M - K : ℝ) : ℂ)) := by
  have hdiv : ((r + 1 : ℕ) : ℝ) / M = r / M + 1 / M := by push_cast; ring
  set σ : ℤ := r - e * K
  set lam : ℝ := r / M - K with hlam
  set g := ((-(a * (σ + 1))) % c).toNat
  have hgz : (g : ℤ) = (-(a * (σ + 1))) % c :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hc.ne'))
  have hg : g < c := by
    have := Int.emod_lt_of_pos (-(a * (σ + 1))) (Int.natCast_pos.2 hc); omega
  have hdvd : (c : ℤ) ∣ σ + 1 + e * g := by
    rw [hgz, Int.emod_def, show σ + 1 + e * (-(a * (σ + 1)) - c * (-(a * (σ + 1)) / c)) =
      (1 - a * e) * (σ + 1) - c * (e * (-(a * (σ + 1)) / c)) by ring]
    exact dvd_sub (((dvd_neg.2 hae).trans (by rw [neg_sub])).mul_right _) (dvd_mul_right _ _)
  have hpoint : exp (2 * π * I * ((g + (lam + 1 / M)) / c : ℂ)) = cuspRoot a c M ^ (r + 1) := by
    rw [← exp_progression_point (M := M) hc hae (G := (g : ℤ) - K)
      (show (c : ℤ) ∣ ((r + 1 : ℕ) : ℤ) + e * ((g : ℤ) - K) by
        convert hdvd using 1; push_cast; simp only [σ]; ring)]
    simp only [hlam]
    push_cast
    ring_nf
  have hstep := progressionDilog_sub_succ hc hae hM σ (lam := lam) (by linarith) (by linarith)
    hg hdvd (hpoint ▸ hω)
  rw [hpoint] at hstep
  rw [sub_eq_iff_eq_add] at hstep
  rw [hstep, exp_add, exp_log (sub_ne_zero.2 hω.symm), hdiv, hlam,
    show σ + 1 = ((r + 1 : ℕ) : ℤ) - e * K by push_cast; ring,
    show r / M - K + 1 / M = r / M + 1 / M - K by ring]

/-- A step of the window of the progressions gives one factor at `exp (-2 π i x)`. -/
theorem exp_progressionDilog_window (hc : 0 < c) (hae : (c : ℤ) ∣ a * e - 1)
    (hMx : M = c * x + e) (hM : 1 ≤ M) {r L : ℕ} (hω : cuspRoot a c M ^ (r + 1) ≠ 1)
    (hlt : (r : ℝ) / M < L + 1) (hle : (L : ℝ) + 1 ≤ r / M + 1 / M) :
    exp (progressionDilog c e M (r - e * (L + 1 : ℕ)) ((r / M - (L + 1 : ℕ) : ℝ) : ℂ)) =
      (1 - exp (-(2 * π * I * x)) ^ (L + 1)) *
        exp (progressionDilog c e M (r - e * L) ((r / M - L : ℝ) : ℂ)) := by
  have hM0 : (0 : ℝ) < M := zero_lt_one.trans_le hM
  have hMC : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM0.ne'
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  obtain ⟨L', heq⟩ : ∃ L', L' = L + 1 := ⟨_, rfl⟩
  rw [← heq]
  set σ : ℤ := r - e * L'
  set lam : ℝ := r / M - L' with hlam
  set t : ℝ := lam / c + endpointShift c e σ 0 / M with ht
  obtain ⟨hsh, hsh'⟩ := neg_half_lt_endpointShift hc e σ 0
  set ρ := (σ + e * (0 : ℕ)) % c with hρ
  have hneg : lam < 0 := by rw [hlam, heq]; push_cast; linarith
  have htub : t < 1 / (2 * M) := by
    have h1 := div_neg_of_neg_of_pos hneg hcR
    have h2 := div_le_div_of_nonneg_right hsh' hM0.le
    rw [show (1 : ℝ) / (2 * M) = 1 / 2 / M by ring, ht]
    linarith
  have htlb : -(1 / (2 * M)) < t := by
    have hρc : ρ + 1 ≤ c := Int.emod_lt_of_pos _ (Int.natCast_pos.2 hc)
    have hρR : (ρ : ℝ) + 1 ≤ c := by exact_mod_cast hρc
    have h1 : 0 ≤ lam + 1 / M := by rw [hlam, heq]; push_cast; linarith
    have hexp : t + 1 / (2 * M) = ((lam + 1 / M) + ((c : ℝ) - 1 - ρ) / M) / c := by
      rw [ht, endpointShift, ← hρ]; field_simp; ring
    have h2 : 0 ≤ ((c : ℝ) - 1 - ρ) / M := div_nonneg (by linarith) hM0.le
    refine lt_of_not_ge fun h => hω ?_
    have h3 : (lam + 1 / M) + ((c : ℝ) - 1 - ρ) / M ≤ 0 := by
      by_contra! h4; linarith [div_pos h4 hcR]
    have h4 : (ρ : ℝ) = c - 1 := by
      have : ((c : ℝ) - 1 - ρ) / M = 0 := by linarith
      rw [div_eq_zero_iff, or_iff_left hM0.ne'] at this
      linarith
    have h5 : ρ = (c : ℤ) - 1 := by exact_mod_cast h4
    have h6 : (c : ℤ) ∣ σ + 1 := by
      refine Int.dvd_of_emod_eq_zero ?_
      rw [← Int.emod_add_emod, show σ % c = ρ by simp [hρ], h5, sub_add_cancel, Int.emod_self]
    rw [← exp_progression_point (M := M) hc hae (j := r + 1) (G := -(L' : ℤ))
      (by convert h6 using 1; push_cast; simp only [σ]; ring)]
    rw [show ((-(L' : ℤ) : ℤ) : ℂ) + ((r + 1 : ℕ) : ℂ) / M = ((lam + 1 / M : ℝ) : ℂ) by
      simp only [hlam]; push_cast; ring, show lam + 1 / M = 0 by linarith]
    simp
  have hwin := progressionDilog_sub_window hc hM σ (abs_lt.2 ⟨htlb, htub⟩)
  have hfac : exp (2 * π * I * (M * (lam / c + endpointShift c e σ 0 / M) + 1 / 2 : ℂ)) =
      exp (-(2 * π * I * x)) ^ (L + 1) := by
    rw [← exp_nat_mul, exp_eq_exp_iff_exists_int]
    obtain ⟨k, hk⟩ : (c : ℤ) ∣ σ - ρ := by
      rw [hρ, Nat.cast_zero, mul_zero, add_zero, Int.emod_def, sub_sub_cancel]
      exact dvd_mul_right _ _
    refine ⟨k + 1, ?_⟩
    have hkC : ((r : ℂ) - e * L') - ρ = c * k := by exact_mod_cast hk
    have hMC' : (M : ℂ) = c * x + e := by rw [hMx]; push_cast; rfl
    simp only [hlam, endpointShift, ← hρ]
    push_cast [heq] at hkC ⊢
    field_simp
    rw [hMC'] at hMC ⊢
    field_simp
    linear_combination (2 : ℂ) * hkC
  rw [hfac, sub_eq_iff_eq_add] at hwin
  have hslit := slitPlane_ne_zero (Canon.QuantumDilog.one_sub_exp_mem_slitPlane
    (M * (lam / c + endpointShift c e σ 0 / M) + 1 / 2 : ℂ) ?_ ?_)
  rotate_left
  · rw [show (M * (lam / c + endpointShift c e σ 0 / M) + 1 / 2 : ℂ) = ((M * t + 1 / 2 : ℝ) : ℂ)
      by rw [ht]; push_cast; rfl, ofReal_re]
    nlinarith [mul_lt_mul_of_pos_left htlb hM0, show M * (1 / (2 * M)) = 1 / 2 by field_simp]
  · rw [show (M * (lam / c + endpointShift c e σ 0 / M) + 1 / 2 : ℂ) = ((M * t + 1 / 2 : ℝ) : ℂ)
      by rw [ht]; push_cast; rfl, ofReal_re]
    nlinarith [mul_lt_mul_of_pos_left htub hM0, show M * (1 / (2 * M)) = 1 / 2 by field_simp]
  rw [hfac] at hslit
  have hσ : σ + e = (r : ℤ) - e * L := by simp only [σ, heq]; push_cast; ring
  have hlam1 : lam + 1 = r / M - L := by rw [hlam, heq]; push_cast; ring
  rw [hwin, exp_add, exp_log hslit, hσ, hlam1, heq]

/-- **Reciprocity for q-Pochhammer products.** -/
theorem qPochhammer_mul_exp_progressionDilog (hc : 0 < c) (hdet : a * e - b * c = 1)
    (hMx : M = c * x + e) (hM : 1 ≤ M) {r : ℕ}
    (hr : ∀ j ∈ Icc 1 r, cuspRoot a c M ^ j ≠ 1) :
    qPochhammer (cuspRoot a c M) r *
        exp (progressionDilog c e M (r - e * ⌊(r : ℝ) / M⌋₊)
          (((r : ℝ) / M - ⌊(r : ℝ) / M⌋₊ : ℝ) : ℂ)) =
      qPochhammer (exp (-(2 * π * I * x))) ⌊(r : ℝ) / M⌋₊ *
        exp (progressionDilog c e M 0 0) := by
  have hae : (c : ℤ) ∣ a * e - 1 := ⟨b, by linear_combination hdet⟩
  have hM0 : (0 : ℝ) < M := zero_lt_one.trans_le hM
  induction r with
  | zero => simp [qPochhammer]
  | succ r ih =>
    have ih' := ih fun j hj => hr j (Icc_subset_Icc_right r.le_succ hj)
    have hω : cuspRoot a c M ^ (r + 1) ≠ 1 := hr _ (mem_Icc.2 ⟨by omega, le_rfl⟩)
    set L := ⌊(r : ℝ) / M⌋₊ with hL
    set L' := ⌊((r + 1 : ℕ) : ℝ) / M⌋₊ with hL'
    have hdiv : ((r + 1 : ℕ) : ℝ) / M = r / M + 1 / M := by push_cast; ring
    have hLle : (L : ℝ) ≤ r / M := Nat.floor_le (by positivity)
    have hLlt : (r : ℝ) / M < L + 1 := Nat.lt_floor_add_one _
    have hL'le : (L' : ℝ) ≤ r / M + 1 / M := hdiv ▸ Nat.floor_le (by positivity)
    have hL'lt : (r : ℝ) / M + 1 / M < L' + 1 := hdiv ▸ Nat.lt_floor_add_one _
    have hinv : 1 / M ≤ 1 := (div_le_one hM0).2 hM
    have hcases : L' = L ∨ L' = L + 1 := by
      have h1 : L ≤ L' := Nat.floor_le_floor (by rw [hdiv]; linarith [one_div_pos.2 hM0])
      have h2 : L' < L + 2 := by
        rw [hL', Nat.floor_lt (by positivity), hdiv]; push_cast; linarith
      omega
    rw [qPochhammer, prod_range_succ, ← qPochhammer, mul_assoc,
      ← exp_progressionDilog_step hc hae hM hω hL'le hL'lt]
    rcases hcases with heq | heq
    · rw [heq]; exact ih'
    have hprod : qPochhammer (exp (-(2 * π * I * x))) L' =
        qPochhammer (exp (-(2 * π * I * x))) L * (1 - exp (-(2 * π * I * x)) ^ (L + 1)) := by
      rw [heq, qPochhammer, prod_range_succ, ← qPochhammer]
    rw [hprod, heq, exp_progressionDilog_window hc hae hMx hM hω hLlt
      (by rw [heq] at hL'le; exact_mod_cast hL'le)]
    linear_combination (1 - exp (-(2 * π * I * x)) ^ (L + 1)) * ih'

end VolumeConjecture.ModularityAux

end

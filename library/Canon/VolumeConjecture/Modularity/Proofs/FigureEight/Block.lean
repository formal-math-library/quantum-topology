/-
The middle of a block of summands of the figure-eight knot at a cusp.
-/
import Canon.Lemmas.Analysis.Asymptotics.GaussianWindow.Laplace
import Canon.Lemmas.VolumeConjecture.FigureEightExpansion.Unique
import Canon.VolumeConjecture.Modularity.Proofs.FigureEight.Exponent

/-!
# The middle of a block

With `M = c x + e` the summands of the figure-eight knot at `γ x` fall into blocks of length `M`,
each a multiple of `∑ exp G`.  The indices of one residue modulo `c` make a lattice of step `c / M`
in `λ`, so Laplace's method gives `e ^ (M ς / c) M ^ (3/2)` times a series in `1/M` for every
block, uniformly in the block, with a positive leading coefficient.

## Main results

* `exists_blockSum_expansion`: the expansion of the middle of a block.
-/

noncomputable section

open Finset Real Filter

namespace VolumeConjecture.ModularityAux.FigureEight

open FigureEightExpansion GaussianWindow

variable {c : ℕ} {e : ℤ} {M δ : ℝ} {L : ℕ}

/-- The indices `r` with `δ ≤ r / M - L ≤ 1 - δ`. -/
def blockRange (M : ℝ) (L : ℕ) (δ : ℝ) : Finset ℕ :=
  Finset.Icc ⌈((L : ℝ) + δ) * M⌉₊ ⌊((L : ℝ) + 1 - δ) * M⌋₊

/-- The sum of `exp G` over the middle of the block `L`. -/
def blockSum (c : ℕ) (e : ℤ) (M δ : ℝ) (L : ℕ) : ℝ :=
  ∑ r ∈ blockRange M L δ, Real.exp (exponent c e M (r - e * L) ((r : ℝ) / M - L))

/-- The growth `e ^ (M ς / c) M ^ (3/2)`. -/
def growth (c : ℕ) (M : ℝ) : ℝ := Real.exp (M / c * rate) * (M * √M)

/-- The shift of the lattice of the residue `ρ` in the block `L`. -/
def blockShift (c : ℕ) (e : ℤ) (M : ℝ) (L : ℕ) (ρ : ℤ) : ℝ := (L * M - ρ - e * L) / c

/-- The condition on an index to lie in the Gaussian window. -/
def InWindow (c : ℕ) (M : ℝ) (L r : ℕ) : Prop :=
  √((c : ℝ) / M) * ((((r : ℝ) / M - L) - 5 / 6) / √((c : ℝ) / M)) ^ 4 ≤ 1

/-- Membership of the middle of a block. -/
theorem mem_blockRange (hM : 0 < M) (hδ : δ ≤ 1) {r : ℕ} :
    r ∈ blockRange M L δ ↔ δ ≤ (r : ℝ) / M - L ∧ (r : ℝ) / M - L ≤ 1 - δ := by
  have h : 0 ≤ ((L : ℝ) + 1 - δ) * M :=
    mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) L]) hM.le
  rw [blockRange, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff h, le_sub_iff_add_le',
    sub_le_iff_le_add', le_div_iff₀ hM, div_le_iff₀ hM, ← add_sub_assoc]

/-- The middle of a block has at most `M + 1` indices. -/
theorem card_blockRange_le (hM : 0 < M) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    ((blockRange M L δ).card : ℝ) ≤ M + 1 := by
  have hb : 0 ≤ ((L : ℝ) + 1 - δ) * M :=
    mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) L]) hM.le
  rw [blockRange, Nat.card_Icc]
  rcases le_or_gt ⌈((L : ℝ) + δ) * M⌉₊ (⌊((L : ℝ) + 1 - δ) * M⌋₊ + 1) with h | h
  · rw [Nat.cast_sub h]
    push_cast
    nlinarith [Nat.le_ceil (((L : ℝ) + δ) * M), Nat.floor_le hb]
  · rw [Nat.sub_eq_zero_of_le h.le]
    push_cast
    linarith

/-- A coefficient of the exponent is bounded on the middle of a block, uniformly in the residue. -/
theorem exists_amplitudeTower_bound (hc : 0 < c) (e : ℤ) (hδ : 0 < δ) (i : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (σ : ℤ) (lam : ℝ), δ ≤ lam → lam ≤ 1 - δ →
      |amplitudeTower c e σ i 0 lam| ≤ B := by
  have h : ∀ ρ : ℕ, ∃ B : ℝ, ∀ lam ∈ Set.Icc δ (1 - δ), |amplitudeTower c e ρ i 0 lam| ≤ B :=
    fun ρ => isCompact_Icc.exists_bound_of_continuousOn fun y hy =>
      (hasDerivAt_amplitudeTower c e ρ i 0 (by linarith [hy.1]) (by linarith [hy.2])).continuousAt
        |>.continuousWithinAt
  choose B hB using h
  refine ⟨∑ ρ ∈ range c, |B ρ|, sum_nonneg fun _ _ => abs_nonneg _, fun σ lam h0 h1 => ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, (ρ : ℤ) = σ % c :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg σ (Int.natCast_ne_zero.2 hc.ne'))⟩
  have hρc : ρ ∈ range c := mem_range.2 <| by
    have := Int.emod_lt_of_pos σ (Int.natCast_pos.2 hc); omega
  rw [amplitudeTower, ← amplitude_emod, ← hρ]
  exact ((hB ρ lam ⟨h0, h1⟩).trans (le_abs_self _)).trans
    (single_le_sum (f := fun ρ => |B ρ|) (fun _ _ => abs_nonneg _) hρc)

/-- The sample point of an index. -/
theorem shiftedPoint_blockShift (hc : 0 < c) (hM : 0 < M) (ρ j : ℤ) :
    shiftedPoint √((c : ℝ) / M) (blockShift c e M L ρ + 5 / 6 / ((c : ℝ) / M)) j =
      ((((ρ + e * L + c * j : ℤ) : ℝ) / M - L) - 5 / 6) / √((c : ℝ) / M) := by
  have hh : (0 : ℝ) < c / M := by positivity
  rw [eq_div_iff (Real.sqrt_pos.2 hh).ne', shiftedPoint, mul_right_comm,
    Real.mul_self_sqrt hh.le, blockShift]
  push_cast
  field_simp
  ring

/-- The scaled argument of an index. -/
theorem step_mul_sub_blockShift (hc : 0 < c) (hM : 0 < M) (ρ j : ℤ) :
    (c : ℝ) / M * ((j : ℝ) - blockShift c e M L ρ) =
      ((ρ + e * L + c * j : ℤ) : ℝ) / M - L := by
  rw [blockShift]
  push_cast
  field_simp
  ring

open Classical in
/-- The indices in the window fall into one lattice for each residue. -/
theorem sum_inWindow (hc : 0 < c) (hM : (c : ℝ) ≤ M) (hh : √((c : ℝ) / M) < (1 / 12) ^ 4)
    (hδ : δ ≤ 1 / 12) (f : ℕ → ℝ) :
    ∑ r ∈ (blockRange M L δ).filter (InWindow c M L), f r =
      ∑ ρ ∈ range c, ∑ j ∈ shiftedWindow √((c : ℝ) / M)
        (blockShift c e M L ρ + 5 / 6 / ((c : ℝ) / M)), f (ρ + e * L + c * j).toNat := by
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
  have hM0 : 0 < M := hcR.trans_le hM
  have hη : 0 < √((c : ℝ) / M) := Real.sqrt_pos.2 (by positivity)
  have hη1 : √((c : ℝ) / M) ≤ 1 := Real.sqrt_le_one.2 ((div_le_one hM0).2 hM)
  set g : ℕ → ℕ := fun r => (((r : ℤ) - e * L) % c).toNat with hg
  have hgz : ∀ r : ℕ, (g r : ℤ) = ((r : ℤ) - e * L) % c := fun r =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hc.ne'))
  have hmaps : ∀ r ∈ (blockRange M L δ).filter (InWindow c M L), g r ∈ range c := fun r _ =>
    mem_range.2 (by
      have := Int.emod_lt_of_pos ((r : ℤ) - e * L) (Int.natCast_pos.2 hc)
      have := hgz r
      omega)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun ρ hρ => ?_
  have hρc := mem_range.1 hρ
  set s := blockShift c e M L ρ + 5 / 6 / ((c : ℝ) / M) with hs
  have key : ∀ j ∈ shiftedWindow √((c : ℝ) / M) s, 0 ≤ (ρ : ℤ) + e * L + c * j ∧
      (((ρ : ℤ) + e * L + c * j).toNat ∈ blockRange M L δ ∧
        InWindow c M L ((ρ : ℤ) + e * L + c * j).toNat) := by
    intro j hj
    rw [mem_shiftedWindow hη hη1, hs, shiftedPoint_blockShift hc hM0] at hj
    set n : ℤ := (ρ : ℤ) + e * L + c * j with hn
    obtain ⟨h1, h2⟩ := abs_le.1 (abs_mul_le_of_window hη hη1 (by norm_num : (0 : ℝ) < 1 / 12) hh hj)
    rw [mul_div_cancel₀ _ hη.ne'] at h1 h2
    have hn0 : 0 ≤ n := by
      have : 0 ≤ (n : ℝ) / M := by linarith [Nat.cast_nonneg (α := ℝ) L]
      rw [le_div_iff₀ hM0, zero_mul] at this
      exact_mod_cast this
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast congrArg (fun m : ℤ => (m : ℝ)) (Int.toNat_of_nonneg hn0)
    refine ⟨hn0, (mem_blockRange hM0 (by linarith)).2 ?_, ?_⟩
    · rw [hcast]; exact ⟨by linarith, by linarith⟩
    · rw [InWindow, hcast]; exact hj
  refine sum_nbij' (fun r : ℕ => ((r : ℤ) - e * L - ρ) / c)
    (fun j => ((ρ : ℤ) + e * L + c * j).toNat) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter] at hr
    have hdiv : (c : ℤ) * (((r : ℤ) - e * L - ρ) / c) = (r : ℤ) - e * L - ρ := by
      refine Int.mul_ediv_cancel' ?_
      rw [← hr.2, hgz, Int.emod_def, sub_sub_cancel]
      exact dvd_mul_right _ _
    rw [mem_shiftedWindow hη hη1, hs, shiftedPoint_blockShift hc hM0, hdiv,
      show (ρ : ℤ) + e * L + ((r : ℤ) - e * L - ρ) = r by ring]
    simpa [InWindow] using hr.1.2
  · intro j hj
    obtain ⟨h0, h1, h2⟩ := key j hj
    refine mem_filter.2 ⟨mem_filter.2 ⟨h1, h2⟩, ?_⟩
    have h := hgz ((ρ : ℤ) + e * L + c * j).toNat
    rw [Int.toNat_of_nonneg h0, show (ρ : ℤ) + e * L + c * j - e * L = ρ + c * j by ring,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)] at h
    exact_mod_cast h
  · intro r hr
    simp only [mem_filter] at hr
    have hdiv : (c : ℤ) * (((r : ℤ) - e * L - ρ) / c) = (r : ℤ) - e * L - ρ := by
      refine Int.mul_ediv_cancel' ?_
      rw [← hr.2, hgz, Int.emod_def, sub_sub_cancel]
      exact dvd_mul_right _ _
    rw [hdiv, show (ρ : ℤ) + e * L + ((r : ℤ) - e * L - ρ) = r by ring, Int.toNat_natCast]
  · intro j hj
    rw [Int.toNat_of_nonneg (key j hj).1,
      show (ρ : ℤ) + e * L + c * j - e * L - ρ = c * j by ring,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 hc.ne')]
  · intro r hr
    simp only [mem_filter] at hr
    have hdiv : (c : ℤ) * (((r : ℤ) - e * L - ρ) / c) = (r : ℤ) - e * L - ρ := by
      refine Int.mul_ediv_cancel' ?_
      rw [← hr.2, hgz, Int.emod_def, sub_sub_cancel]
      exact dvd_mul_right _ _
    rw [hdiv, show (ρ : ℤ) + e * L + ((r : ℤ) - e * L - ρ) = r by ring, Int.toNat_natCast]

/-- The summand `exp G`, less its growth, at a point of the block. -/
def mainTerm (c : ℕ) (e : ℤ) (M : ℝ) (K : ℕ) (σ : ℤ) (lam : ℝ) : ℝ :=
  Real.exp ((phase lam - rate) / ((c : ℝ) / M) +
    ∑ i ∈ range (K + 1), ((c : ℝ) / M) ^ i * amplitudeTower c e σ i 0 lam)

/-- The relation of a summand to its growth. -/
theorem exp_exponent_eq (hc : 0 < c) (hM : 0 < M) (K : ℕ) (σ : ℤ) (lam : ℝ) :
    Real.exp (exponent c e M σ lam) = growth c M * (√M)⁻¹ * (mainTerm c e M K σ lam *
      Real.exp (exponent c e M σ lam - (Real.log M + M / c * phase lam +
        ∑ i ∈ range (K + 1), ((c : ℝ) / M) ^ i * amplitudeTower c e σ i 0 lam))) := by
  have hs := (Real.sqrt_pos.2 hM).ne'
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  rw [growth, mainTerm, show Real.exp (M / c * rate) * (M * √M) * (√M)⁻¹ =
    Real.exp (M / c * rate) * M by field_simp]
  nth_rw 3 [← Real.exp_log hM]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

open Classical in
/-- Laplace's method on the lattices of all residues. -/
theorem exists_windowTerms_expansion (hc : 0 < c) (e : ℤ) (hδ : δ ≤ 1 / 12) (K : ℕ) :
    ∃ (d : ℕ → ℝ) (C M₀ : ℝ), 0 < d 0 ∧ ∀ M : ℝ, M₀ ≤ M → ∀ L : ℕ,
      |(√M)⁻¹ * ∑ r ∈ (blockRange M L δ).filter (InWindow c M L),
          mainTerm c e M K (r - e * L) ((r : ℝ) / M - L) -
        ∑ i ∈ range (K + 1), d i * M⁻¹ ^ i| ≤ C * M⁻¹ ^ (K + 1) := by
  have hc1 : FigureEightExpansion.tower 1 (5 / 6) = 0 := by
    show iteratedDeriv 0 logSin _ = 0
    rw [iteratedDeriv_zero, logSin_five_sixths]
  have hF : ∀ j, ∀ x ∈ Set.Icc (5 / 6 - 1 / 12 : ℝ) (5 / 6 + 1 / 12),
      HasDerivAt (fun x => 2 * FigureEightExpansion.tower j x) (2 * FigureEightExpansion.tower (j + 1) x) x := fun j x hx =>
    (hasDerivAt_tower_of_mem j x ⟨by linarith [hx.1], by linarith [hx.2]⟩).const_mul 2
  have hB : ∀ (ρ : ℤ) (i j : ℕ), ∀ x ∈ Set.Icc (5 / 6 - 1 / 12 : ℝ) (5 / 6 + 1 / 12),
      HasDerivAt (amplitudeTower c e ρ i j) (amplitudeTower c e ρ i (j + 1) x) x :=
    fun ρ i j x hx =>
      hasDerivAt_amplitudeTower c e ρ i j (by linarith [hx.1]) (by linarith [hx.2])
  have hlap := fun ρ : ℕ => exists_laplaceSum_expansion (F := fun j x => 2 * FigureEightExpansion.tower j x)
    (B := amplitudeTower c e ρ) gauss_pos (by norm_num : (0 : ℝ) < 1 / 12) hF (hB ρ)
    (show 2 * FigureEightExpansion.tower 1 (5 / 6) = 0 by rw [hc1, mul_zero])
    (show 2 * FigureEightExpansion.tower 2 (5 / 6) = -(2 * gauss) by rw [tower_two_five_sixths, gauss, mul_neg]) K
  choose d C h₁ hd0 hh₁ hd using hlap
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
  have hsc : 0 < √(c : ℝ) := Real.sqrt_pos.2 hcR
  obtain ⟨μ, hμ, hμρ⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ ρ ∈ range c, μ ≤ h₁ ρ := by
    refine ⟨(insert 1 ((range c).image h₁)).min' (insert_nonempty _ _), ?_, fun ρ hρ =>
      min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ hρ))⟩
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · norm_num
    · obtain ⟨ρ, -, rfl⟩ := mem_image.1 hy
      exact hh₁ ρ
  refine ⟨fun i => (c : ℝ) ^ i / √c * ∑ ρ ∈ range c, d ρ i,
    (c : ℝ) ^ (K + 1) / √c * ∑ ρ ∈ range c, C ρ,
    max ((c : ℝ) / μ + 1) ((c : ℝ) / ((1 / 12) ^ 8) + 1), ?_, fun M hM L => ?_⟩
  · simp only [pow_zero]
    refine mul_pos (by positivity) (sum_pos (fun ρ _ => ?_) (nonempty_range_iff.2 hc.ne'))
    rw [hd0 ρ]
    exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 (div_pos Real.pi_pos gauss_pos))
  have hM1 := (le_max_left _ _).trans hM
  have hM2 := (le_max_right _ _).trans hM
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM1
  set h : ℝ := (c : ℝ) / M with hh
  have hh0 : 0 < h := by positivity
  have hhμ : h < μ := by
    rw [hh, div_lt_iff₀ hM0, ← div_lt_iff₀' hμ]; linarith
  have hh8 : h < (1 / 12 : ℝ) ^ 8 := by
    rw [hh, div_lt_iff₀ hM0, ← div_lt_iff₀' (by positivity)]; linarith
  have hcM : (c : ℝ) ≤ M := ((div_le_one hM0).1 (hh8.le.trans (by norm_num)))
  have hsmall : √h < (1 / 12 : ℝ) ^ 4 := by
    rw [Real.sqrt_lt' (by positivity), ← pow_mul]; exact hh8
  have hsum := sum_inWindow (e := e) (L := L) hc hcM hsmall hδ
    (fun r => mainTerm c e M K (r - e * L) ((r : ℝ) / M - L))
  have hwin : ∀ ρ ∈ range c, ∀ j ∈ shiftedWindow √h (blockShift c e M L ρ + 5 / 6 / h),
      mainTerm c e M K (((ρ + e * L + c * j : ℤ).toNat : ℤ) - e * L)
          ((((ρ + e * L + c * j : ℤ).toNat : ℕ) : ℝ) / M - L) =
        Real.exp ((2 * FigureEightExpansion.tower 0 (h * (j - blockShift c e M L ρ)) - 2 * FigureEightExpansion.tower 0 (5 / 6)) / h +
          ∑ i ∈ range (K + 1), h ^ i *
            amplitudeTower c e ρ i 0 (h * (j - blockShift c e M L ρ))) := by
    intro ρ hρ j hj
    rw [mem_shiftedWindow (Real.sqrt_pos.2 hh0)
      (hsmall.le.trans (by norm_num)), hh, shiftedPoint_blockShift hc hM0] at hj
    set n : ℤ := (ρ : ℤ) + e * L + c * j with hn
    obtain ⟨h1, -⟩ := abs_le.1 (abs_mul_le_of_window (Real.sqrt_pos.2 hh0)
      (hsmall.le.trans (by norm_num)) (by norm_num : (0 : ℝ) < 1 / 12) hsmall hj)
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.2 hh0).ne'] at h1
    have hn0 : 0 ≤ n := by
      have : 0 ≤ (n : ℝ) / M := by linarith [Nat.cast_nonneg (α := ℝ) L]
      rw [le_div_iff₀ hM0, zero_mul] at this
      exact_mod_cast this
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast congrArg (fun m : ℤ => (m : ℝ)) (Int.toNat_of_nonneg hn0)
    have hamp : ∀ i y, amplitudeTower c e (ρ + c * j) i 0 y = amplitudeTower c e ρ i 0 y := by
      intro i y
      rw [amplitudeTower, amplitudeTower, ← amplitude_emod, Int.add_mul_emod_self_left,
        amplitude_emod]
    rw [hh, step_mul_sub_blockShift hc hM0, hcast, Int.toNat_of_nonneg hn0,
      show n - e * L = ρ + c * j by rw [hn]; ring, mainTerm]
    simp only [hamp, phase, rate, ← hn]
  have e1 : (√M)⁻¹ = √h / √c := by
    rw [hh, Real.sqrt_div hcR.le]; field_simp
  rw [hsum, sum_congr rfl fun ρ hρ => sum_congr rfl (hwin ρ hρ), e1, div_mul_eq_mul_div,
    mul_sum]
  have hpow : ∀ i, M⁻¹ ^ i = h ^ i / (c : ℝ) ^ i := fun i => by
    rw [hh, ← div_pow]; congr 1; field_simp
  have e2 : ∑ i ∈ range (K + 1), (c : ℝ) ^ i / √c * (∑ ρ ∈ range c, d ρ i) * M⁻¹ ^ i =
      (∑ ρ ∈ range c, ∑ i ∈ range (K + 1), d ρ i * h ^ i) / √c := by
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [hpow, ← sum_mul]
    field_simp
  rw [e2, ← sub_div, abs_div, abs_of_pos hsc, ← sum_sub_distrib, hpow]
  calc _ ≤ (∑ ρ ∈ range c, C ρ * h ^ (K + 1)) / √c :=
        div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ρ hρ =>
          hd ρ h (blockShift c e M L ρ) hh0 (hhμ.trans_le (hμρ ρ hρ)))) hsc.le
    _ = _ := by rw [← sum_mul]; field_simp

/-- The expansion of the middle of a block, to one order. -/
theorem exists_blockSum_sub_le (hc : 0 < c) (e : ℤ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 12) (K : ℕ) :
    ∃ (d : ℕ → ℝ) (C M₀ : ℝ), 0 < d 0 ∧ ∀ M : ℝ, M₀ ≤ M → ∀ L : ℕ,
      |blockSum c e M δ L / growth c M - ∑ i ∈ range (K + 1), d i * M⁻¹ ^ i| ≤
        C * M⁻¹ ^ (K + 1) := by
  classical
  obtain ⟨κ, hκ, hphase⟩ := exists_phase_le
  obtain ⟨d, C₀, M₀, hd0, hd⟩ := exists_windowTerms_expansion hc e hδ' K
  obtain ⟨C₁, M₁, hM₁, hexp⟩ := exists_abs_exponent_sub_le hc e hδ K
  choose B hB0 hB using fun i => exists_amplitudeTower_bound (δ := δ) hc e hδ i
  obtain ⟨D, hD, hdec⟩ := exists_weight_decay hκ 1 (4 * (2 * (K + 2)))
  set A := Real.exp ((∑ i ∈ range (K + 1), B i) + 1) * D with hA
  have hA0 : 0 ≤ A := by positivity
  set W := (∑ i ∈ range (K + 1), |d i|) + |C₀| with hW
  refine ⟨d, |C₀| + 2 * |C₁| * W + 2 * A * (c : ℝ) ^ (K + 2),
    max (max M₀ M₁) (max (c : ℝ) (|C₁| + 1)), hd0, fun M hM L => ?_⟩
  have hMc : (c : ℝ) ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hMC : |C₁| + 1 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hMM₁ : M₁ ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have hM1 : 1 ≤ M := hM₁.trans hMM₁
  have hM0 : 0 < M := one_pos.trans_le hM1
  have hq1 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
  set h : ℝ := (c : ℝ) / M with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := (div_le_one hM0).2 hMc
  have hη := Real.sqrt_pos.2 hh0
  have hη1 : √h ≤ 1 := Real.sqrt_le_one.2 hh1
  set P : ℕ → ℝ := fun r => mainTerm c e M K (r - e * L) ((r : ℝ) / M - L) with hP
  set E : ℕ → ℝ := fun r => exponent c e M (r - e * L) ((r : ℝ) / M - L) -
    (Real.log M + M / c * phase ((r : ℝ) / M - L) + ∑ i ∈ range (K + 1), ((c : ℝ) / M) ^ i *
      amplitudeTower c e (r - e * L) i 0 ((r : ℝ) / M - L)) with hE
  have hP0 : ∀ r, 0 < P r := fun r => Real.exp_pos _
  have hpowle : C₁ / M ^ (K + 1) ≤ |C₁| * M⁻¹ ^ (K + 1) := by
    rw [inv_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
  have hsmall : |C₁| * M⁻¹ ^ (K + 1) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity) hq1 (by omega))
      (abs_nonneg _)).trans ?_
    rw [← div_eq_mul_inv, div_le_one hM0]
    linarith
  have hEle : ∀ r ∈ blockRange M L δ, |E r| ≤ |C₁| * M⁻¹ ^ (K + 1) := by
    intro r hr
    obtain ⟨h1, h2⟩ := (mem_blockRange hM0 (by linarith)).1 hr
    exact (hexp M hMM₁ _ _ h1 h2).trans hpowle
  have htot : blockSum c e M δ L / growth c M =
      (√M)⁻¹ * ∑ r ∈ blockRange M L δ, P r * Real.exp (E r) := by
    have hg : growth c M ≠ 0 := by rw [growth]; positivity
    rw [blockSum, sum_congr rfl fun r _ => exp_exponent_eq hc hM0 K _ _, ← mul_sum, mul_assoc,
      mul_div_cancel_left₀ _ hg]
  have hwin := hd M (((le_max_left _ _).trans (le_max_left _ _)).trans hM) L
  set S := (blockRange M L δ).filter (InWindow c M L) with hS
  set T := (blockRange M L δ).filter (fun r => ¬InWindow c M L r) with hT
  have hwin' : |(√M)⁻¹ * ∑ r ∈ S, P r - ∑ i ∈ range (K + 1), d i * M⁻¹ ^ i| ≤
      C₀ * M⁻¹ ^ (K + 1) := by
    exact hwin
  have hW' : (√M)⁻¹ * ∑ r ∈ S, P r ≤ W := by
    have h1 : |∑ i ∈ range (K + 1), d i * M⁻¹ ^ i| ≤ ∑ i ∈ range (K + 1), |d i| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ M⁻¹ ^ i)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by positivity) hq1)
    have h2 : C₀ * M⁻¹ ^ (K + 1) ≤ |C₀| :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by positivity) hq1))
    rw [hW]
    linarith [(abs_le.1 hwin').2, (abs_le.1 h1).2]
  have hin : |(√M)⁻¹ * ∑ r ∈ S, P r * Real.exp (E r) - (√M)⁻¹ * ∑ r ∈ S, P r| ≤
      2 * |C₁| * W * M⁻¹ ^ (K + 1) := by
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < (√M)⁻¹)]
    calc _ ≤ (√M)⁻¹ * ∑ r ∈ S, P r * (2 * (|C₁| * M⁻¹ ^ (K + 1))) := by
          refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun r hr => ?_)) (by positivity)
          rw [← mul_sub_one, abs_mul, abs_of_pos (hP0 r)]
          have hr' := hEle r (mem_filter.1 hr).1
          exact mul_le_mul_of_nonneg_left ((Real.abs_exp_sub_one_le (hr'.trans hsmall)).trans
            (by linarith)) (hP0 r).le
      _ = (√M)⁻¹ * (∑ r ∈ S, P r) * (2 * (|C₁| * M⁻¹ ^ (K + 1))) := by rw [← sum_mul]; ring
      _ ≤ W * (2 * (|C₁| * M⁻¹ ^ (K + 1))) := mul_le_mul_of_nonneg_right hW' (by positivity)
      _ = _ := by ring
  have hterm : ∀ r ∈ T, P r * Real.exp (E r) ≤ A * h ^ (K + 2) := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
    obtain ⟨h1, h2⟩ := (mem_blockRange hM0 (by linarith)).1 hr1
    set t := (((r : ℝ) / M - L) - 5 / 6) / √h with ht
    have hw : 1 ≤ √h * (1 + |t|) ^ 4 := by
      refine (not_le.1 hr2).le.trans (mul_le_mul_of_nonneg_left ?_ hη.le)
      rw [← Even.pow_abs (show Even 4 by decide) t]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 4
    have hsum : ∑ i ∈ range (K + 1), h ^ i *
        amplitudeTower c e (r - e * L) i 0 ((r : ℝ) / M - L) ≤ ∑ i ∈ range (K + 1), B i := by
      refine sum_le_sum fun i _ => le_trans (le_abs_self _) ?_
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ i)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hh0.le hh1)).trans
        (hB i _ _ h1 h2)
    have hE1 : E r ≤ 1 := (le_abs_self _).trans ((hEle r hr1).trans hsmall)
    have hph : (phase ((r : ℝ) / M - L) - rate) / h ≤ -κ * t ^ 2 := by
      rw [ht, div_pow, Real.sq_sqrt hh0.le, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (by linarith [hphase ((r : ℝ) / M - L) (by linarith) (by linarith)]) hh0.le
    have hgauss : Real.exp (-κ * t ^ 2) ≤ D * h ^ (K + 2) := by
      have hd := hdec t
      rw [weight, Polynomial.eval_one, one_mul, abs_of_pos (Real.exp_pos _)] at hd
      calc Real.exp (-κ * t ^ 2)
          ≤ Real.exp (-κ * t ^ 2) * (√h * (1 + |t|) ^ 4) ^ (2 * (K + 2)) :=
            le_mul_of_one_le_right (Real.exp_nonneg _) (one_le_pow₀ hw)
        _ = Real.exp (-κ * t ^ 2) * (1 + |t|) ^ (4 * (2 * (K + 2))) * h ^ (K + 2) := by
            rw [mul_pow, pow_mul √h, Real.sq_sqrt hh0.le, ← pow_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)
    rw [hA, mul_assoc]
    calc P r * Real.exp (E r)
        ≤ Real.exp ((∑ i ∈ range (K + 1), B i) + 1) * Real.exp (-κ * t ^ 2) := by
          rw [hP]
          dsimp only [mainTerm]
          rw [← hh, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hgauss (Real.exp_nonneg _)
  have hout : |(√M)⁻¹ * ∑ r ∈ T, P r * Real.exp (E r)| ≤
      2 * A * (c : ℝ) ^ (K + 2) * M⁻¹ ^ (K + 1) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (√M)⁻¹),
      abs_of_nonneg (sum_nonneg fun r _ => mul_nonneg (hP0 r).le (Real.exp_pos _).le)]
    calc _ ≤ 1 * ((M + 1) * (A * h ^ (K + 2))) := by
          refine mul_le_mul (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hM1))
            ((sum_le_card_nsmul _ _ _ hterm).trans ?_)
            (sum_nonneg fun r _ => mul_nonneg (hP0 r).le (Real.exp_pos _).le) zero_le_one
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            ((Nat.cast_le.2 (card_filter_le _ _)).trans
              (card_blockRange_le hM0 hδ.le (by linarith))) (by positivity)
      _ ≤ 2 * M * (A * h ^ (K + 2)) := by rw [one_mul]; gcongr; linarith
      _ = _ := by rw [hh, div_pow, inv_pow, pow_succ M (K + 1)]; field_simp
  rw [htot, ← sum_filter_add_sum_filter_not (blockRange M L δ) (InWindow c M L), mul_add, add_mul,
    add_mul]
  have hC0 : C₀ * M⁻¹ ^ (K + 1) ≤ |C₀| * M⁻¹ ^ (K + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  rw [abs_le] at hwin' hin hout ⊢
  constructor <;> linarith [hwin'.1, hwin'.2, hin.1, hin.2, hout.1, hout.2]

/-- **Expansion of the middle of a block**, with coefficients that serve every order and every
block. -/
theorem exists_blockSum_expansion (hc : 0 < c) (e : ℤ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 12) :
    ∃ φ : ℕ → ℝ, 0 < φ 0 ∧ ∀ m : ℕ, ∃ C M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ L : ℕ,
      |blockSum c e M δ L / growth c M - ∑ i ∈ range m, φ i * M⁻¹ ^ i| ≤ C * M⁻¹ ^ m := by
  choose d C M₀ hd0 hd using exists_blockSum_sub_le (e := e) hc hδ hδ'
  have htr : ∀ m : ℕ, ∀ M : ℝ, max (M₀ m) 1 ≤ M → ∀ L : ℕ,
      |blockSum c e M δ L / growth c M - ∑ i ∈ range m, d m i * M⁻¹ ^ i| ≤
        (|C m| + |d m m|) * M⁻¹ ^ m := by
    intro m M hM L
    have h := hd m M ((le_max_left _ _).trans hM) L
    have hq0 : 0 ≤ M⁻¹ := inv_nonneg.2 (zero_le_one.trans ((le_max_right _ _).trans hM))
    have hq1 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ((le_max_right _ _).trans hM)
    have h1 : C m * M⁻¹ ^ (m + 1) ≤ |C m| * M⁻¹ ^ m :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (Nat.le_succ m)) (abs_nonneg _))
    have h2 : |d m m * M⁻¹ ^ m| = |d m m| * M⁻¹ ^ m := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hq0 m)]
    rw [sum_range_succ, ← sub_sub] at h
    rw [add_mul, ← h2]
    rw [abs_le] at h ⊢
    constructor <;> linarith [abs_le.1 (le_refl |d m m * M⁻¹ ^ m|)]
  have hev : ∀ m, ∀ᶠ N : ℕ in atTop,
      |blockSum c e N δ 0 / growth c N - ∑ i ∈ range m, d m i * ((N : ℝ)⁻¹) ^ i| ≤
        (|C m| + |d m m|) * ((N : ℝ)⁻¹) ^ m := fun m =>
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (M₀ m) 1)).mono fun N hN => htr m N hN 0
  obtain ⟨φ, hφ⟩ := exists_coefficients (s := fun N : ℕ => blockSum c e N δ 0 / growth c N)
    fun m => ⟨d m, _, hev m⟩
  have heq : ∀ m, ∀ i < m, φ i = d m i := by
    intro m i hi
    obtain ⟨C', hC'⟩ := hφ m
    refine sub_eq_zero.1 (eq_zero_of_bound m (fun i => φ i - d m i)
      (C' + (|C m| + |d m m|)) ?_ i hi)
    filter_upwards [hC', hev m] with N h1 h2
    simp only [sub_mul, sum_sub_distrib]
    rw [abs_le] at h1 h2 ⊢
    rw [add_mul]
    constructor <;> linarith
  refine ⟨φ, by rw [heq 1 0 one_pos]; exact hd0 1, fun m => ⟨|C m| + |d m m|, max (M₀ m) 1, fun M hM L => ?_⟩⟩
  rw [sum_congr rfl fun i hi => by rw [heq m i (mem_range.1 hi)]]
  exact htr m M hM L

end VolumeConjecture.ModularityAux.FigureEight

end

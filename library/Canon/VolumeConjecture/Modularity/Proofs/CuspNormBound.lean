/-
The bound of the summands at a cusp by the real value, continued with period one.
-/
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.VolumeConjecture.Modularity.Proofs.LevelDilogBound
import Canon.VolumeConjecture.Modularity.Proofs.Splitting.Sum

/-!
# The summands at a cusp are bounded by the real value

On the closed range of its arguments a quantum dilogarithm of level `L` has real part
`L Λ (π u) / π` up to `o(L)`: inside by the first order bound, at the two ends by one step of the
difference equation, at a point no closer than a multiple of `1 / L` to a singular point.  By the
multiplication formula the sums over progressions have real part `(M / c) Λ (π λ) / π` up to
`o(M)`, so every summand at the root of a cusp is at most the exponential of `M / c` times the
real value at the fractional parts of the indices in units of `M`, up to `o(M)`.

## Main results

* `VolumeConjecture.ModularityAux.exists_abs_re_levelDilog_sub_le`
* `VolumeConjecture.ModularityAux.exists_abs_re_progressionDilog_sub_le`
* `VolumeConjecture.ModularityAux.exists_norm_summandAt_cusp_le`: the bound of the summands.
-/

noncomputable section

open Complex Finset Filter Topology Canon Canon.QuantumDilog
open VolumeConjecture.Expansion
open Canon.FiveTwo (re_dilog_real)
open scoped Real

namespace VolumeConjecture.ModularityAux

/-- `Λ (π x) / π` has period one. -/
theorem lobachevsky_pi_mul_add_intCast (x : ℝ) (m : ℤ) :
    lobachevsky (π * (x + m)) = lobachevsky (π * x) := by
  rw [show π * (x + m) = π * x + m * π by ring]
  exact (show Function.Periodic lobachevsky π from lobachevsky_add_pi).int_mul m _

/-- `Λ (π x) / π` is uniformly continuous on the line. -/
theorem exists_forall_abs_lobachevsky_pi_mul_sub_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, |x - y| < δ →
      |lobachevsky (π * x) / π - lobachevsky (π * y) / π| < ε := by
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous
      (f := fun t => lobachevsky (π * t) / π)
      ((continuous_lobachevsky.comp (continuous_const.mul continuous_id)).div_const π).continuousOn)
    ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun x y hxy => ?_⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 (hxy.trans_le (min_le_right δ 1))
  have f0 := Int.floor_le x
  have f1 := Int.lt_floor_add_one x
  have h := hunif (x - ⌊x⌋) ⟨by linarith, by linarith⟩ (y - ⌊x⌋) ⟨by linarith, by linarith⟩
    (by rw [Real.dist_eq, sub_sub_sub_cancel_right]; exact hxy.trans_le (min_le_left δ 1))
  rw [Real.dist_eq, ← lobachevsky_pi_mul_add_intCast (x - ⌊x⌋) ⌊x⌋,
    ← lobachevsky_pi_mul_add_intCast (y - ⌊x⌋) ⌊x⌋] at h
  simpa using h

/-- Inside the range the real part of the quantum dilogarithm is the classical one up to `π / 8`. -/
theorem abs_re_levelDilog_sub_le {L v : ℝ} (hL : 1 ≤ L) (h0 : 1 / (2 * L) ≤ v)
    (h1 : v ≤ 1 - 1 / (2 * L)) :
    |(levelDilog L (v : ℂ)).re - L * (lobachevsky (π * v) / π)| ≤ π / 8 := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hl : 0 < 1 / (2 * L) := by positivity
  have hv0 : 0 < v := hl.trans_le h0
  have hv1 : v < 1 := by linarith
  have hre : (dilog (v : ℂ)).re = lobachevsky (π * v) / π := by
    rw [← re_dilog_real hv0 hv1, dilog_half]
    simp
  have hsin : 1 ≤ L * Real.sin (π * v) := by
    have key : ∀ w : ℝ, 1 / (2 * L) ≤ w → w ≤ 1 / 2 → 1 ≤ L * Real.sin (π * w) := fun w hw hw' => by
      have h : 2 / π * (π * w) ≤ Real.sin (π * w) :=
        Real.mul_le_sin (mul_nonneg Real.pi_pos.le (hl.le.trans hw)) (by nlinarith [Real.pi_pos])
      rw [show 2 / π * (π * w) = 2 * w by field_simp] at h
      rw [div_le_iff₀ (by positivity)] at hw
      nlinarith
    rcases le_total v (1 / 2) with h | h
    · exact key v h0 h
    · rw [← Real.sin_pi_sub, show π - π * v = π * (1 - v) by ring]
      exact key _ (by linarith) (by linarith)
  have h := (Complex.abs_re_le_norm _).trans
    (norm_levelDilog_sub_mul_dilog_le hL (t := (v : ℂ)) (by simpa using hv0) (by simpa using hv1))
  simp only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hre, mul_zero, neg_zero,
    Real.exp_zero, mul_one] at h
  refine h.trans (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) ?_)
  linarith

/-- The logarithm of a chord no shorter than `1 / B`. -/
theorem abs_log_one_sub_exp_le {B t : ℝ} (hB : 0 < B) (h0 : 1 / B ≤ t) (h1 : t ≤ 1 - 1 / B) :
    |(Complex.log (1 - exp (2 * π * I * (t : ℂ)))).re| ≤ 1 + Real.log B := by
  rw [log_re, norm_one_sub_exp_two_pi_mul]
  have hB0 : 0 < 1 / B := by positivity
  have hB1 : 1 ≤ B := by
    have : 1 / B ≤ 1 := by linarith
    rwa [div_le_one hB] at this
  have hlo : 1 / B ≤ 2 * Real.sin (π * t) := by
    have key : ∀ w : ℝ, 1 / B ≤ w → w ≤ 1 / 2 → 1 / B ≤ 2 * Real.sin (π * w) := fun w hw hw' => by
      have h : 2 / π * (π * w) ≤ Real.sin (π * w) :=
        Real.mul_le_sin (mul_nonneg Real.pi_pos.le (hB0.le.trans hw)) (by nlinarith [Real.pi_pos])
      rw [show 2 / π * (π * w) = 2 * w by field_simp] at h
      linarith
    rcases le_total t (1 / 2) with h | h
    · exact key t h0 h
    · rw [← Real.sin_pi_sub, show π - π * t = π * (1 - t) by ring]
      exact key _ (by linarith) (by linarith)
  rw [abs_of_pos (hB0.trans_le hlo)]
  have h2 := Real.log_le_log hB0 hlo
  rw [one_div, Real.log_inv] at h2
  have h3 := log_abs_two_mul_sin_le_log_two (π * t)
  rw [abs_of_pos (hB0.trans_le hlo)] at h3
  have h4 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  exact abs_le.2 ⟨by linarith, by linarith [Real.log_nonneg hB1]⟩

/-- **The real part of the quantum dilogarithm up to the ends of its range**, at points no closer
than `1 / (A L)` to the singular ones. -/
theorem exists_abs_re_levelDilog_sub_le {A : ℝ} (hA : 0 < A) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∀ u : ℝ, -(1 / (2 * L)) + 1 / (A * L) ≤ u →
      u ≤ 1 + 1 / (2 * L) - 1 / (A * L) →
        |(levelDilog L (u : ℂ)).re - L * (lobachevsky (π * u) / π)| ≤ ε * L := by
  obtain ⟨δ, hδ, hunif⟩ := exists_forall_abs_lobachevsky_pi_mul_sub_lt (half_pos hε)
  have hlog : Tendsto (fun L : ℝ => (π / 8 + 1 + Real.log A) / L + Real.log L / L) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := π / 8 + 1 + Real.log A)).div_atTop tendsto_id).add
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (hlog.eventually_lt_const (half_pos hε))
  refine ⟨max (max L₀ (π / (8 * ε))) (max 2 (max (1 / δ + 1) (2 / A))), fun L hL u hlo hhi => ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨⟨hL1, hLπ⟩, hL2, hLδ, hLA⟩ := hL
  have hL0 : 0 < L := by linarith
  have hπε : π / 8 ≤ ε * L := by
    rw [div_le_iff₀ (by positivity)] at hLπ
    linarith
  have hAL : 0 < A * L := mul_pos hA hL0
  have hAL0 : 0 < 1 / (A * L) := one_div_pos.2 hAL
  have hstep : 1 / L < δ := by
    rw [div_lt_iff₀ hL0]
    have : 1 / δ < L := by linarith
    rw [div_lt_iff₀ hδ] at this
    linarith
  have hhalf : 2 * (1 / (2 * L)) = 1 / L := by field_simp
  have hinv : 1 / L ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hL2
  have hA2 : 1 / (A * L) ≤ 1 / 2 := by
    refine one_div_le_one_div_of_le two_pos ?_
    rw [div_le_iff₀ hA] at hLA
    linarith
  -- one step of the difference equation from a point inside
  have side : ∀ v w t : ℝ, (w = v + 1 / L ∨ v = w + 1 / L) → t = (v + w) / 2 →
      1 / (A * L) ≤ t → t ≤ 1 - 1 / (A * L) → 1 / (2 * L) ≤ v → v ≤ 1 - 1 / (2 * L) →
        |(levelDilog L (w : ℂ)).re - L * (lobachevsky (π * w) / π)| ≤ ε * L := by
    intro v w t hvw ht ht0 ht1 hv0 hv1
    have h := levelDilog_sub_of_mem_strip (by linarith : 1 ≤ L) (t := (t : ℂ))
      (by rw [ofReal_re]; linarith) (by rw [ofReal_re]; linarith)
    rw [show (t : ℂ) - 1 / (2 * (L : ℂ)) = ((t - 1 / (2 * L) : ℝ) : ℂ) by push_cast; rfl,
      show (t : ℂ) + 1 / (2 * (L : ℂ)) = ((t + 1 / (2 * L) : ℝ) : ℂ) by push_cast; rfl] at h
    have hend := abs_log_one_sub_exp_le (B := A * L) hAL ht0 ht1
    rw [← h, sub_re] at hend
    have hd : |(levelDilog L (w : ℂ)).re - (levelDilog L (v : ℂ)).re| ≤ 1 + Real.log (A * L) := by
      rcases hvw with hw | hv
      · rwa [show t - 1 / (2 * L) = v by linarith, show t + 1 / (2 * L) = w by linarith,
          abs_sub_comm] at hend
      · rwa [show t - 1 / (2 * L) = w by linarith, show t + 1 / (2 * L) = v by linarith] at hend
    have hclose : |v - w| < δ := by
      rcases hvw with hw | hv
      · rw [hw, show v - (v + 1 / L) = -(1 / L) by ring, abs_neg, abs_of_pos (by positivity)]
        exact hstep
      · rw [hv, show w + 1 / L - w = 1 / L by ring, abs_of_pos (by positivity)]
        exact hstep
    have hu := mul_le_mul_of_nonneg_left (hunif v w hclose).le hL0.le
    rw [← abs_of_pos hL0, ← abs_mul, abs_of_pos hL0, mul_sub] at hu
    have hmid := abs_re_levelDilog_sub_le (by linarith : 1 ≤ L) hv0 hv1
    have hsmall := hL₀ L hL1
    rw [← add_div, div_lt_iff₀ hL0] at hsmall
    rw [Real.log_mul hA.ne' hL0.ne'] at hd
    rw [abs_le] at hd hu hmid ⊢
    constructor <;> linarith
  rcases lt_or_ge u (1 / (2 * L)) with h | h
  · exact side (u + 1 / L) u (u + 1 / (2 * L)) (Or.inr rfl) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  rcases le_or_gt u (1 - 1 / (2 * L)) with h' | h'
  · exact (abs_re_levelDilog_sub_le (by linarith) h h').trans hπε
  · exact side (u - 1 / L) u (u - 1 / (2 * L)) (Or.inl (by ring)) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)

variable {c : ℕ} {q : ℕ}

/-- The multiplication formula over the progressions. -/
theorem sum_lobachevsky_progression (hc : 0 < c) (lam : ℝ) :
    ∑ g ∈ range c, lobachevsky (π * ((g + lam) / c)) / π = lobachevsky (π * lam) / π / c := by
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have h : lobachevsky ((c : ℝ) * (π * lam / c)) =
      c * ∑ g ∈ range c, lobachevsky (π * lam / c + g * π / c) :=
    Hyperbolic.lobachevsky_nat_mul c _
  rw [mul_div_cancel₀ _ hcR] at h
  rw [h, mul_div_assoc, mul_div_cancel_left₀ _ hcR, ← sum_div]
  exact congrArg (· / π) (sum_congr rfl fun g _ => congrArg lobachevsky (by ring))

/-- **The real part of a sum over progressions**, uniform in the residue and in
`λ ∈ [0, 1 - 1 / (q M)]`. -/
theorem exists_abs_re_progressionDilog_sub_le (hc : 0 < c) (hq : 0 < q) (e : ℤ) {ε : ℝ}
    (hε : 0 < ε) : ∃ M₀ : ℝ, ∀ M, M₀ ≤ M → ∀ (σ : ℤ) (lam : ℝ), 0 ≤ lam →
      lam ≤ 1 - 1 / (q * M) →
        |(progressionDilog c e M σ lam).re - M / c * (lobachevsky (π * lam) / π)| ≤ ε * M := by
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq
  set e₁ := ε / (2 * c) with he₁
  obtain ⟨L₀, hL₀⟩ := exists_abs_re_levelDilog_sub_le (A := c * q) (by positivity)
    (by positivity : 0 < e₁)
  obtain ⟨δ, hδ, hunif⟩ := exists_forall_abs_lobachevsky_pi_mul_sub_lt (by positivity : 0 < e₁)
  refine ⟨max L₀ (1 / δ + 1), fun M hM σ lam h0 h1 => ?_⟩
  obtain ⟨hML, hMδ⟩ := max_le_iff.1 hM
  have hδ0 : 0 < 1 / δ := one_div_pos.2 hδ
  have hM0 : 0 < M := by linarith
  rw [progressionDilog, re_sum,
    show M / c * (lobachevsky (π * lam) / π) =
      ∑ g ∈ range c, M * (lobachevsky (π * ((g + lam) / c)) / π) by
        rw [← mul_sum, sum_lobachevsky_progression hc]; ring,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (ε * M / c) fun g hg => ?_).trans
    (le_of_eq (by rw [card_range, nsmul_eq_mul, mul_div_cancel₀ _ hcR.ne'])))
  have hg' : (g : ℝ) + 1 ≤ c := by exact_mod_cast mem_range.1 hg
  set s := endpointShift c e σ g with hs
  have hs2 : s ≤ 1 / 2 := (neg_half_lt_endpointShift hc e σ g).2
  have hs1 : 1 / c - 1 / 2 ≤ s := by
    have hm : ((σ + e * g) % c) + 1 ≤ (c : ℤ) :=
      Int.emod_lt_of_pos _ (Int.natCast_pos.2 hc)
    have hm' : ((((σ + e * g) % c : ℤ) : ℝ) + 1) / c ≤ 1 :=
      (div_le_one hcR).2 (by exact_mod_cast hm)
    rw [add_div] at hm'
    rw [hs, endpointShift]
    linarith
  set w := ((g : ℝ) + lam) / c with hw
  set u := w + s / M with hu
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 - 1 / ((c * q : ℝ) * M) := by
    rw [hw, div_le_iff₀ hcR, sub_mul, show 1 / ((c * q : ℝ) * M) * c = 1 / (q * M) by field_simp]
    linarith
  have hlo : -(1 / (2 * M)) + 1 / ((c * q : ℝ) * M) ≤ u := by
    have h2 := div_le_div_of_nonneg_right hs1 hM0.le
    have h3 : 1 / ((c * q : ℝ) * M) ≤ 1 / c / M := by
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hcR.le hq1) hM0.le)
    rw [sub_div, show 1 / 2 / M = 1 / (2 * M) by ring] at h2
    linarith
  have hhi : u ≤ 1 + 1 / (2 * M) - 1 / ((c * q : ℝ) * M) := by
    have h2 := div_le_div_of_nonneg_right hs2 hM0.le
    rw [show 1 / 2 / M = 1 / (2 * M) by ring] at h2
    linarith
  have hlevel := hL₀ M hML u hlo hhi
  have hclose : |u - w| < δ := by
    rw [hu, add_sub_cancel_left, abs_div, abs_of_pos hM0, div_lt_iff₀ hM0]
    have hsa : |s| < 1 := abs_lt.2 ⟨by linarith [one_div_pos.2 hcR], by linarith⟩
    have : 1 / δ < M := by linarith
    rw [div_lt_iff₀ hδ] at this
    linarith
  have hcont := mul_le_mul_of_nonneg_left (hunif u w hclose).le hM0.le
  rw [← abs_of_pos hM0, ← abs_mul, abs_of_pos hM0, mul_sub] at hcont
  rw [show ((g : ℂ) + lam) / c + (endpointShift c e σ g : ℂ) / M = ((u : ℝ) : ℂ) by
    rw [hu, hw, hs]; push_cast; rfl]
  have he : ε * M / c = 2 * (e₁ * M) := by rw [he₁]; field_simp
  rw [he]
  rw [abs_le] at hlevel hcont ⊢
  constructor <;> linarith

variable {n : ℕ} {D : DilogData n} {a b e : ℤ}

/-- An index of a symbol in units of `M` is its argument at the fractional parts of the indices,
up to the offset and an integer. -/
theorem lobachevsky_index_div_eq (T : DilogTerm n) {M : ℝ} {N : ℕ} (hM : M ≠ 0)
    (hN : (N : ℝ) = q * M) (k : Fin n → ℤ) :
    lobachevsky (π * ((T.index N k : ℤ) / M)) =
      lobachevsky (π * (T.realArg (boxFract M k) + T.offset / M)) := by
  rw [show ((T.index N k : ℤ) : ℝ) / M = T.realArg (boxFract M k) + T.offset / M +
      ((∑ i, T.coeff i * ⌊(k i : ℝ) / M⌋ + T.atN * q - T.atN : ℤ) : ℝ) by
    simp only [DilogTerm.index, DilogTerm.realArg, boxFract, Int.fract]
    push_cast
    rw [hN]
    simp only [mul_sub, sum_sub_distrib, add_div, sum_div, mul_div_assoc]
    field_simp
    ring, lobachevsky_pi_mul_add_intCast]

/-- **Every summand at a cusp** is at most the exponential of `M / c` times the real value at the
fractional parts of the indices in units of `M`, up to `o(M)`, for bounded denominators. -/
theorem exists_norm_summandAt_cusp_le (hc : 0 < c) (hdet : a * e - b * c = 1) (hq : 0 < q) {ε : ℝ}
    (hε : 0 < ε) : ∃ M₀ : ℝ, ∀ (x M : ℝ) (N : ℕ) (k : Fin n → ℤ), M₀ ≤ M → M = c * x + e →
      (N : ℝ) = q * M → IsPrimitiveRoot (cuspRoot a c M) N →
      IsPrimitiveRoot (exp (-(2 * π * I * x))) q → k ∈ D.indices N →
        ‖summandAt D N k (cuspRoot a c M)‖ ≤
          Real.exp (M / c * (D.realValue (boxFract M k) + ε)) := by
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
  set S := ∑ j, |((D.term j).sign : ℝ)| with hS
  have hS0 : 0 ≤ S := sum_nonneg fun j _ => abs_nonneg _
  set d := ∑ j, |((D.term j).offset : ℝ)| with hd
  have hd0 : 0 ≤ d := sum_nonneg fun j _ => abs_nonneg _
  set S' := q * ∑ j, (D.term j).sign.natAbs with hS'
  set η := ε / (3 * (S + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨M₁, hM₁⟩ := exists_abs_re_progressionDilog_sub_le hc hq e
    (show 0 < η / (2 * c) by positivity)
  obtain ⟨δ, hδ, hunif⟩ := exists_forall_abs_lobachevsky_pi_mul_sub_lt hη0
  refine ⟨max (max 1 M₁) (max ((d + 1) / δ) (3 * c * S' / ε)), fun x M N k hM hMx hN hω hz hk => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨⟨hM1, hM1'⟩, hMd, hMS⟩ := hM
  have hM0 : 0 < M := one_pos.trans_le hM1
  have hqM : 0 < (q : ℝ) * M := mul_pos (Nat.cast_pos.2 hq) hM0
  refine (norm_summandAt_cusp_le hc hdet hMx hM1 hN hω hz hq hk).trans ?_
  have h2 : (2 : ℝ) ^ S' ≤ Real.exp S' := by
    rw [← mul_one (S' : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ zero_le_two
      (le_trans (by norm_num) (Real.add_one_le_exp (1 : ℝ))) _
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hterm : ∀ j, ((D.term j).sign : ℝ) * (progressionDilog c e M 0 0 -
      progressionDilog c e M
        ((D.term j).index N k - e * ⌊(((D.term j).index N k : ℤ) : ℝ) / M⌋₊)
        ((((((D.term j).index N k : ℤ) : ℝ) / M -
          ⌊(((D.term j).index N k : ℤ) : ℝ) / M⌋₊) : ℝ) : ℂ)).re ≤
      -(M / c * (((D.term j).sign : ℝ) *
        (lobachevsky (π * (D.term j).realArg (boxFract M k)) / π))) +
        |((D.term j).sign : ℝ)| * (2 * (η * (M / c))) := fun j => by
    obtain ⟨hr0, hr1⟩ := (mem_filter.1 hk).2 j
    set r := (D.term j).index N k with hr
    set L := ⌊(r : ℝ) / M⌋₊ with hL
    set lam := (r : ℝ) / M - L with hlam
    have hlam0 : 0 ≤ lam := sub_nonneg.2 (Nat.floor_le (div_nonneg (Int.cast_nonneg hr0) hM0.le))
    have hlam1 : lam ≤ 1 - 1 / (q * M) := by
      have h := Nat.lt_floor_add_one ((r : ℝ) / M)
      rw [← hL, div_lt_iff₀ hM0] at h
      have h' : r * q < ((L : ℤ) + 1) * N := by
        have h'' := mul_lt_mul_of_pos_right h (Nat.cast_pos.2 hq : (0 : ℝ) < q)
        rw [mul_assoc, mul_comm M, ← hN] at h''
        exact_mod_cast h''
      have h'' : (r : ℝ) * q + 1 ≤ ((L : ℝ) + 1) * N := by exact_mod_cast Int.add_one_le_iff.2 h'
      rw [hN] at h''
      rw [hlam, le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add,
        show (r : ℝ) / M + 1 / (q * M) = (r * q + 1) / (q * M) by field_simp,
        div_le_iff₀ hqM]
      linarith
    have hval : lobachevsky (π * lam) =
        lobachevsky (π * ((D.term j).realArg (boxFract M k) + (D.term j).offset / M)) := by
      rw [← lobachevsky_index_div_eq (D.term j) hM0.ne' hN k, hlam, ← hr,
        show (r : ℝ) / M - (L : ℕ) = (r : ℝ) / M + ((-(L : ℤ) : ℤ) : ℝ) by push_cast; ring,
        lobachevsky_pi_mul_add_intCast]
    have hclose : |(D.term j).realArg (boxFract M k) + (D.term j).offset / M -
        (D.term j).realArg (boxFract M k)| < δ := by
      rw [add_sub_cancel_left, abs_div, abs_of_pos hM0, div_lt_iff₀ hM0]
      have h := single_le_sum (f := fun j => |((D.term j).offset : ℝ)|)
        (fun _ _ => abs_nonneg _) (mem_univ j)
      rw [div_le_iff₀ hδ] at hMd
      linarith
    have hcont := mul_le_mul_of_nonneg_left (hunif _ _ hclose).le (div_pos hM0 hcR).le
    rw [← abs_of_pos (div_pos hM0 hcR), ← abs_mul, abs_of_pos (div_pos hM0 hcR), mul_sub,
      ← hval] at hcont
    have h00 := hM₁ M hM1' 0 0 le_rfl
      (sub_nonneg.2 ((div_le_one hqM).2 (one_le_mul_of_one_le_of_one_le
        (Nat.one_le_cast.2 hq) hM1)))
    rw [mul_zero, show lobachevsky 0 = 0 by simp [lobachevsky], zero_div, mul_zero, sub_zero,
      ofReal_zero] at h00
    have hlm := hM₁ M hM1' (r - e * L) lam hlam0 hlam1
    rw [show η / (2 * c) * M = η * (M / c) / 2 by ring] at h00 hlm
    have key : |(progressionDilog c e M 0 0 - progressionDilog c e M (r - e * L) (lam : ℂ)).re +
        M / c * (lobachevsky (π * (D.term j).realArg (boxFract M k)) / π)| ≤
          2 * (η * (M / c)) := by
      rw [sub_re]
      rw [abs_le] at hcont h00 hlm ⊢
      constructor <;> linarith
    have h := (le_abs_self _).trans_eq (abs_mul ((D.term j).sign : ℝ)
      ((progressionDilog c e M 0 0 - progressionDilog c e M (r - e * L) (lam : ℂ)).re +
        M / c * (lobachevsky (π * (D.term j).realArg (boxFract M k)) / π)))
    linarith [mul_le_mul_of_nonneg_left key (abs_nonneg ((D.term j).sign : ℝ))]
  refine (add_le_add_right (sum_le_sum fun j _ => hterm j) _).trans ?_
  rw [sum_add_distrib, sum_neg_distrib, ← mul_sum, ← sum_mul, ← hS, DilogData.realValue, mul_add,
    mul_neg]
  have hT : 0 ≤ M / c := (div_pos hM0 hcR).le
  have h3 : (S' : ℝ) ≤ M / c * (ε / 3) := by
    rw [div_le_iff₀ hε] at hMS
    rw [div_mul_eq_mul_div, le_div_iff₀ hcR]
    linarith
  have h4 : S * η ≤ ε / 3 := by
    rw [hη, show S * (ε / (3 * (S + 1))) = ε / 3 * (S / (S + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 (by linarith))
  nlinarith [mul_le_mul_of_nonneg_right h4 hT]

end VolumeConjecture.ModularityAux

end

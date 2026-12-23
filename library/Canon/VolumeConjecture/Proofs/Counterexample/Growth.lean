import Canon.Lemmas.ColoredJones.DeformedRoot
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.VolumeConjecture.Proofs.Counterexample.Products

/-!
# The exponential saving off the diagonal

The sum of the squares of the products of sines grows like `exp (λ N)` with `λ` the growth rate of
the figure-eight knot, and the squares away from the index `5 N / 6` are exponentially smaller.
So the value of the figure-eight polynomial for a colour that is not near `N / 2` modulo `N` is
exponentially smaller than the value for the colour `N`.

## Main definitions

* `ConjectureProofs.VolumeConjecture.Cable.rate`: the growth rate of the figure-eight knot.
* `ConjectureProofs.VolumeConjecture.Cable.shortSum`: the value of a figure-eight polynomial.

## Main results

* `ConjectureProofs.VolumeConjecture.Cable.tendsto_log_diagSum`: the growth of `diagSum`.
* `ConjectureProofs.VolumeConjecture.Cable.exists_abs_shortSum_le`: the saving away from the
  middle.
-/

open Finset Real Filter Topology

noncomputable section

namespace ConjectureProofs.VolumeConjecture.Cable

/-- The growth rate of the values of the figure-eight knot. -/
def rate : ℝ :=
  6 * Hyperbolic.lobachevsky (π / 3) / (2 * π)

/-- The value of the figure-eight polynomial of a colour at distance `x` from the multiples
of `N`. -/
def shortSum (N x : ℕ) : ℝ :=
  ∑ n ∈ range x, ∏ i ∈ range n, cosDiff N x (i + 1)

/-- The rate is positive. -/
theorem rate_pos : 0 < rate := by
  have h := Hyperbolic.three_mul_lobachevsky_pi_div_three_bounds.1
  exact div_pos (by linarith) (by positivity)

/-- Habiro's sum at `q = exp (2πi/N)` is the sum of the squares of the products of sines. -/
theorem figureEightSum_one_eq_diagSum (N : ℕ) :
    _root_.VolumeConjecture.figureEightSum 1 N = diagSum N := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sineProd, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [_root_.VolumeConjecture.figureEightFactor, sine, mul_one, cos_two_pi, mul_pow,
    sin_sq_eq_half_sub, show 2 * π * ((i + 1 : ℕ) : ℝ) / N = 2 * (π * ((i + 1 : ℕ) : ℝ) / N) by
      ring]
  ring

/-- The sum of the squares of the products of sines grows at the rate of the figure-eight knot. -/
theorem tendsto_log_diagSum :
    Tendsto (fun N : ℕ => Real.log (diagSum N) / N) atTop (𝓝 rate) := by
  refine (ColoredJones.eventually_ne_zero_and_tendsto_ofLink_figureEight_one
    (Knot.Link.IsotopicB.refl _)).2.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have e : (2 * π * Complex.I / N / 4 : ℂ) =
      2 * π * Complex.I / (((N : ℝ) / 1 : ℝ) : ℂ) / 4 := by
    push_cast
    rw [div_one]
  simp only [e]
  rw [_root_.VolumeConjecture.eval₂_ofLink_figureEight (Knot.Link.IsotopicB.refl _) one_ne_zero hN,
    Complex.norm_real, figureEightSum_one_eq_diagSum, Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans_le (one_le_diagSum (Nat.pos_of_ne_zero hN)))]

/-- Eventually the sum is above every exponential of smaller rate. -/
theorem eventually_exp_le_diagSum {c : ℝ} (hc : c < rate) :
    ∀ᶠ N : ℕ in atTop, exp (c * N) ≤ diagSum N := by
  filter_upwards [tendsto_log_diagSum.eventually (eventually_ge_nhds hc),
    eventually_gt_atTop 0] with N h hN
  have h0 := zero_lt_one.trans_le (one_le_diagSum hN)
  calc exp (c * N) ≤ exp (Real.log (diagSum N)) :=
        exp_le_exp.2 ((le_div_iff₀ (by exact_mod_cast hN)).1 h)
    _ = diagSum N := exp_log h0

variable {N : ℕ}

/-- A lower bound for the factors in an interval around the middle. -/
theorem two_mul_sin_le_sine {θ : ℝ} {m : ℕ} (h0 : 0 ≤ θ) (hπ : θ ≤ π / 2)
    (h1 : θ * N ≤ π * m) (h2 : π * m ≤ (π - θ) * N) (hN : 0 < N) : 2 * sin θ ≤ sine N m := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have a1 : θ ≤ π * m / N := (le_div_iff₀ hN').2 h1
  have a2 : π * m / N ≤ π - θ := (div_le_iff₀ hN').2 h2
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rcases le_total (π * m / N) (π / 2) with h | h
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h a1
  · rw [← sin_pi_sub (π * m / N)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)

/-- An upper bound for the factors near the two ends. -/
theorem sine_le_two_mul_sin {θ : ℝ} {m : ℕ} (hπ : θ ≤ π / 2) (hm : m ≤ N)
    (h : π * m ≤ θ * N ∨ (π - θ) * N ≤ π * m) (hN : 0 < N) : sine N m ≤ 2 * sin θ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : (0 : ℝ) ≤ π * m / N := by positivity
  have h1 : π * m / N ≤ π := by
    rw [div_le_iff₀ hN']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) pi_pos.le
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rcases h with h | h
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hπ ((div_le_iff₀ hN').2 h)
  · rw [← sin_pi_sub (π * m / N)]
    have := (le_div_iff₀ hN').2 h
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hπ (by linarith)

/-- Factors above `c` make the products grow. -/
theorem sineProd_mul_pow_le {c : ℝ} (hc : 0 ≤ c) {t u : ℕ} (htu : t ≤ u) (hu : u < N)
    (h : ∀ m, t < m → m ≤ u → c ≤ sine N m) : sineProd N t * c ^ (u - t) ≤ sineProd N u := by
  induction u, htu using Nat.le_induction with
  | base => simp
  | succ u hu' ih =>
    rw [Nat.sub_add_comm hu', pow_succ, ← mul_assoc, sineProd_succ]
    exact mul_le_mul (ih (by omega) fun m h1 h2 => h m h1 (by omega))
      (h (u + 1) (by omega) le_rfl) hc (sineProd_pos (by omega)).le

/-- Factors below `c` make the products shrink. -/
theorem sineProd_le_mul_pow {c : ℝ} {t u : ℕ} (htu : t ≤ u) (hu : u < N)
    (h : ∀ m, t < m → m ≤ u → sine N m ≤ c) : sineProd N u ≤ sineProd N t * c ^ (u - t) := by
  induction u, htu using Nat.le_induction with
  | base => simp
  | succ u hu' ih =>
    rw [Nat.sub_add_comm hu', pow_succ, ← mul_assoc, sineProd_succ]
    have hc : 0 ≤ c := (sine_pos (by omega) hu).le.trans (h (u + 1) (by omega) le_rfl)
    exact mul_le_mul (ih (by omega) fun m h1 h2 => h m h1 (by omega))
      (h (u + 1) (by omega) le_rfl) (sine_pos (by omega) hu).le
      (mul_nonneg (sineProd_pos (by omega)).le (pow_nonneg hc _))

/-- A block of `h ≥ δ N / 8` factors above `c` turns a bound into an exponentially smaller one. -/
theorem sq_mul_exp_le_of_gain {c x y δ κ M : ℝ} {h : ℕ} (hc : 1 < c) (hh : δ * N / 8 ≤ h)
    (hκ : κ ≤ δ / 4 * Real.log c) (hx : 0 ≤ x) (hxy : x * c ^ h ≤ y) (hy : y ^ 2 ≤ M) :
    x ^ 2 * exp (κ * N) ≤ M := by
  have he : exp (κ * N) ≤ (c ^ h) ^ 2 := by
    rw [← pow_mul, ← Real.exp_log (pow_pos (zero_lt_one.trans hc) (h * 2)), Real.log_pow]
    refine exp_le_exp.2 ((mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg N)).trans ?_)
    push_cast
    have := mul_le_mul_of_nonneg_right hh (log_pos hc).le
    linarith
  calc x ^ 2 * exp (κ * N) ≤ (x * c ^ h) ^ 2 := by
        rw [mul_pow x]
        exact mul_le_mul_of_nonneg_left he (sq_nonneg x)
    _ ≤ y ^ 2 := pow_le_pow_left₀ (mul_nonneg hx (by positivity)) hxy 2
    _ ≤ M := hy

/-- The square of a product of sines is at most the sum of the squares. -/
theorem sineProd_sq_le_diagSum {t : ℕ} (ht : t < N) : sineProd N t ^ 2 ≤ diagSum N := by
  rw [sq]
  exact sineProd_mul_le_diagSum ht ht

/-- The saving below the index `5 N / 6`. -/
theorem sineProd_sq_mul_exp_le_left {δ κ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 6) (hN : 16 ≤ δ * N)
    (hκ : κ ≤ δ / 4 * Real.log (2 * sin (π / 6 + π * δ / 8))) {t : ℕ} (ht0 : (N : ℝ) / 6 ≤ t)
    (ht : (t : ℝ) + δ * N ≤ 5 * N / 6) :
    sineProd N t ^ 2 * exp (κ * N) ≤ diagSum N := by
  have hπ := pi_pos
  set a := π / 6 + π * δ / 8
  have hπδ : π * δ ≤ π / 6 := (mul_le_mul_of_nonneg_left hδ hπ.le).trans_eq (by ring)
  have hπδ0 : 0 < π * δ := mul_pos hπ hδ0
  have hca : 1 < 2 * sin a := by
    have := sin_lt_sin_of_lt_of_le_pi_div_two (x := π / 6) (y := a) (by linarith)
      (by simp only [a]; linarith) (by simp only [a]; linarith)
    rw [sin_pi_div_six] at this
    linarith
  have hNr : (0 : ℝ) < N := pos_of_mul_pos_right (by linarith : (0 : ℝ) < δ * N) hδ0.le
  have hN0 : 0 < N := by exact_mod_cast hNr
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = ⌊δ * N / 4⌋₊ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ, f = ⌊5 * (N : ℝ) / 6⌋₊ := ⟨_, rfl⟩
  have hh1 : (h : ℝ) ≤ δ * N / 4 := hh ▸ Nat.floor_le (by positivity)
  have hh2 : δ * N / 4 < h + 1 := hh ▸ Nat.lt_floor_add_one _
  have hf1 : (f : ℝ) ≤ 5 * N / 6 := hf ▸ Nat.floor_le (by positivity)
  have hf2 : 5 * (N : ℝ) / 6 < f + 1 := hf ▸ Nat.lt_floor_add_one _
  have htf : t + 2 * h ≤ f := by
    have : (t : ℝ) + 2 * h ≤ f := by linarith
    exact_mod_cast this
  have hfN : f < N := by
    have : (f : ℝ) < N := by linarith
    exact_mod_cast this
  have hone : sineProd N t ≤ sineProd N (f - 2 * h) := by
    have := sineProd_mul_pow_le (c := 1) (N := N) zero_le_one (show t ≤ f - 2 * h by omega)
      (by omega) fun m h1 h2 => by
        have hl : (t : ℝ) ≤ m := by exact_mod_cast h1.le
        have hu : (m : ℝ) ≤ f := by exact_mod_cast (show m ≤ f by omega)
        have hl' := mul_le_mul_of_nonneg_left (show (N : ℝ) / 6 ≤ m by linarith) hπ.le
        have hu' := mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ 5 * N / 6 by linarith) hπ.le
        have := two_mul_sin_le_sine (θ := π / 6) (m := m) (N := N) (by linarith) (by linarith)
          (by linarith) (by linarith) hN0
        rw [sin_pi_div_six] at this
        linarith
    simpa using this
  have hblock : sineProd N (f - 2 * h) * (2 * sin a) ^ h ≤ sineProd N (f - h) := by
    have := sineProd_mul_pow_le (c := 2 * sin a) (N := N) (by linarith)
      (show f - 2 * h ≤ f - h by omega) (by omega) fun m h1 h2 => by
        have hl : (f : ℝ) ≤ m + 2 * h := by exact_mod_cast (show f ≤ m + 2 * h by omega)
        have hu : (m : ℝ) + h ≤ f := by exact_mod_cast (show m + h ≤ f by omega)
        have hδN : δ * N ≤ N / 6 := by
          have := mul_le_mul_of_nonneg_right hδ hNr.le
          linarith
        have hl' := mul_le_mul_of_nonneg_left
          (show (N : ℝ) / 6 + δ * N / 8 ≤ m by linarith) hπ.le
        have hu' := mul_le_mul_of_nonneg_left
          (show (m : ℝ) ≤ 5 * N / 6 - δ * N / 8 by linarith) hπ.le
        refine two_mul_sin_le_sine (by simp only [a]; linarith) (by simp only [a]; linarith)
          ?_ ?_ hN0
        · simp only [a]
          linarith
        · simp only [a]
          linarith
    rwa [show f - h - (f - 2 * h) = h by omega] at this
  exact sq_mul_exp_le_of_gain (N := N) (δ := δ) hca (by linarith) hκ (sineProd_pos (by omega)).le
    ((mul_le_mul_of_nonneg_right hone (by positivity)).trans hblock)
    (sineProd_sq_le_diagSum (by omega))

/-- The saving above the index `5 N / 6`. -/
theorem sineProd_sq_mul_exp_le_right {δ κ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 6) (hN : 16 ≤ δ * N)
    (hκ : κ ≤ δ / 4 * -Real.log (2 * sin (π / 6 - π * δ / 8))) {t : ℕ} (htN : t < N)
    (ht : 5 * N / 6 + δ * N ≤ (t : ℝ)) :
    sineProd N t ^ 2 * exp (κ * N) ≤ diagSum N := by
  have hπ := pi_pos
  set b := π / 6 - π * δ / 8
  have hπδ : π * δ ≤ π / 6 := (mul_le_mul_of_nonneg_left hδ hπ.le).trans_eq (by ring)
  have hπδ0 : 0 < π * δ := mul_pos hπ hδ0
  have hcb0 : 0 < 2 * sin b :=
    mul_pos two_pos (sin_pos_of_pos_of_lt_pi (by simp only [b]; linarith)
      (by simp only [b]; linarith))
  have hcb : 2 * sin b < 1 := by
    have := sin_lt_sin_of_lt_of_le_pi_div_two (x := b) (y := π / 6) (by simp only [b]; linarith)
      (by linarith) (by simp only [b]; linarith)
    rw [sin_pi_div_six] at this
    linarith
  have hNr : (0 : ℝ) < N := pos_of_mul_pos_right (by linarith : (0 : ℝ) < δ * N) hδ0.le
  have hN0 : 0 < N := by exact_mod_cast hNr
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = ⌊δ * N / 4⌋₊ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ, f = ⌊5 * (N : ℝ) / 6⌋₊ := ⟨_, rfl⟩
  have hh1 : (h : ℝ) ≤ δ * N / 4 := hh ▸ Nat.floor_le (by positivity)
  have hh2 : δ * N / 4 < h + 1 := hh ▸ Nat.lt_floor_add_one _
  have hf1 : (f : ℝ) ≤ 5 * N / 6 := hf ▸ Nat.floor_le (by positivity)
  have hf2 : 5 * (N : ℝ) / 6 < f + 1 := hf ▸ Nat.lt_floor_add_one _
  have hT : f + 1 + h + h ≤ t := by
    have : ((f + 1 + h + h : ℕ) : ℝ) ≤ t := by push_cast; linarith
    exact_mod_cast this
  have hend : sineProd N t ≤ sineProd N (f + 1 + h + h) := by
    have := sineProd_le_mul_pow (c := 1) (N := N) hT htN fun m h1 h2 => by
      have hl : (f : ℝ) + 1 ≤ m := by exact_mod_cast (show f + 1 ≤ m by omega)
      have hl' := mul_le_mul_of_nonneg_left (show 5 * (N : ℝ) / 6 ≤ m by linarith) hπ.le
      have := sine_le_two_mul_sin (θ := π / 6) (m := m) (by linarith) (show m ≤ N by omega)
        (Or.inr (by linarith)) hN0
      rw [sin_pi_div_six] at this
      linarith
    simpa using this
  have hblock : sineProd N (f + 1 + h + h) ≤ sineProd N (f + 1 + h) * (2 * sin b) ^ h := by
    have := sineProd_le_mul_pow (c := 2 * sin b) (N := N) (Nat.le_add_right (f + 1 + h) h)
      (by omega) fun m h1 h2 => by
        have hl : (f : ℝ) + 1 + h ≤ m := by exact_mod_cast (show f + 1 + h ≤ m by omega)
        have hl' := mul_le_mul_of_nonneg_left
          (show 5 * (N : ℝ) / 6 + δ * N / 8 ≤ m by linarith) hπ.le
        refine sine_le_two_mul_sin (by simp only [b]; linarith) (by omega) (Or.inr ?_) hN0
        simp only [b]
        linarith
    rwa [Nat.add_sub_cancel_left] at this
  refine sq_mul_exp_le_of_gain (N := N) (δ := δ) (c := (2 * sin b)⁻¹) (h := h)
    (one_lt_inv_iff₀.2 ⟨hcb0, hcb⟩)
    (by linarith) (by rw [Real.log_inv]; exact hκ) (sineProd_pos htN).le ?_
    (sineProd_sq_le_diagSum (t := f + 1 + h) (by omega))
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hcb0 h)]
  exact hend.trans hblock

/-- Products of sines away from the index `5 N / 6` are exponentially smaller than the largest. -/
theorem exists_sineProd_sq_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 6) :
    ∃ κ > 0, ∀ᶠ N : ℕ in atTop, ∀ t < N, δ * N ≤ |(t : ℝ) - 5 * N / 6| →
      sineProd N t ^ 2 ≤ exp (-(κ * N)) * diagSum N := by
  have hπ := pi_pos
  have hπδ : π * δ ≤ π / 6 := (mul_le_mul_of_nonneg_left hδ hπ.le).trans_eq (by ring)
  have hπδ0 : 0 < π * δ := mul_pos hπ hδ0
  set a := π / 6 + π * δ / 8
  set b := π / 6 - π * δ / 8
  have hla : 0 < Real.log (2 * sin a) := by
    refine log_pos ?_
    have := sin_lt_sin_of_lt_of_le_pi_div_two (x := π / 6) (y := a) (by linarith)
      (by simp only [a]; linarith) (by simp only [a]; linarith)
    rw [sin_pi_div_six] at this
    linarith
  have hlb : Real.log (2 * sin b) < 0 := by
    refine log_neg (mul_pos two_pos (sin_pos_of_pos_of_lt_pi (by simp only [b]; linarith)
      (by simp only [b]; linarith))) ?_
    have := sin_lt_sin_of_lt_of_le_pi_div_two (x := b) (y := π / 6) (by simp only [b]; linarith)
      (by linarith) (by simp only [b]; linarith)
    rw [sin_pi_div_six] at this
    linarith
  set κ := min (rate / 2) (min (δ / 4 * Real.log (2 * sin a)) (δ / 4 * -Real.log (2 * sin b)))
  refine ⟨κ, lt_min (half_pos rate_pos) (lt_min (mul_pos (by linarith) hla)
    (mul_pos (by linarith) (neg_pos.2 hlb))), ?_⟩
  filter_upwards [eventually_exp_le_diagSum (half_lt_self rate_pos),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (16 / δ))]
    with N hM hN16 t ht hdist
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hδN : 16 ≤ δ * N := by
    rw [div_le_iff₀ hδ0] at hN16
    linarith
  have hsmall : exp (κ * N) ≤ diagSum N :=
    (exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_left _ _) hNr.le)).trans hM
  rw [exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _)]
  rcases le_abs'.1 hdist with hl | hr
  · by_cases ht6 : (t : ℝ) < N / 6
    · have h1 : sineProd N t ≤ 1 := by
        have := sineProd_le_mul_pow (c := 1) (N := N) (Nat.zero_le t) ht fun m _ hm => by
          have hm' : (m : ℝ) ≤ t := by exact_mod_cast hm
          have hm'' := mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ N / 6 by linarith) hπ.le
          have := sine_le_two_mul_sin (θ := π / 6) (m := m) (by linarith) (by omega)
            (Or.inl (by linarith)) hN0
          rw [sin_pi_div_six] at this
          linarith
        simpa [sineProd] using this
      calc sineProd N t ^ 2 * exp (κ * N) ≤ 1 * diagSum N :=
            mul_le_mul (pow_le_one₀ (sineProd_pos ht).le h1) hsmall (exp_pos _).le zero_le_one
        _ = diagSum N := one_mul _
    · exact sineProd_sq_mul_exp_le_left hδ0 hδ hδN ((min_le_right _ _).trans (min_le_left _ _))
        (not_lt.1 ht6) (by linarith)
  · exact sineProd_sq_mul_exp_le_right hδ0 hδ hδN ((min_le_right _ _).trans (min_le_right _ _))
      ht (by linarith)

/-- The products of cosine differences are at most a quarter of two products of sines. -/
theorem four_mul_abs_prod_cosDiff_le {x n : ℕ} (hx : 2 * x ≤ N) (hn : n < x) :
    4 * |∏ i ∈ range n, cosDiff N x (i + 1)| ≤
      sineProd N (x + n) * sineProd N (N - x + n) := by
  have hN : 0 < N := by omega
  rw [← sine_mul_prod_cosDiff hx n hn]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have := four_div_le_sine (N := N) (m := x) (by omega) (by omega)
  rw [div_le_iff₀ (by exact_mod_cast hN)] at this
  linarith

/-- **The saving away from the middle.** The values of the figure-eight polynomials at distance
at least `η N` from the middle are exponentially smaller than the value for the colour `N`. -/
theorem exists_abs_shortSum_le {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 6) :
    ∃ κ > 0, ∀ᶠ N : ℕ in atTop, ∀ x : ℕ, (x : ℝ) ≤ (1 / 2 - η) * N →
      |shortSum N x| ≤ N * (exp (-(κ * N)) * diagSum N) := by
  obtain ⟨κ, hκ, hev⟩ := exists_sineProd_sq_le hη0 hη
  refine ⟨κ / 2, half_pos hκ, ?_⟩
  filter_upwards [hev, eventually_gt_atTop 0] with N hN hN0 x hx
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hM0 := zero_lt_one.trans_le (one_le_diagSum hN0)
  have hxN : 2 * x ≤ N := by
    have : (2 * x : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have hterm : ∀ n ∈ range x,
      |∏ i ∈ range n, cosDiff N x (i + 1)| ≤ exp (-(κ / 2 * N)) * diagSum N := by
    intro n hn
    rw [mem_range] at hn
    have h1 := four_mul_abs_prod_cosDiff_le hxN hn
    have ht : x + n < N := by omega
    have hu : N - x + n < N := by omega
    have hp : sineProd N (x + n) * sineProd N (N - x + n) ≤ exp (-(κ / 2 * N)) * diagSum N := by
      have hor : η * N ≤ |((x + n : ℕ) : ℝ) - 5 * N / 6| ∨
          η * N ≤ |((N - x + n : ℕ) : ℝ) - 5 * N / 6| := by
        by_contra hcon
        push Not at hcon
        rw [abs_lt, abs_lt] at hcon
        push_cast [Nat.cast_sub (show x ≤ N by omega)] at hcon
        nlinarith [hcon.1.1, hcon.2.2]
      have hs1 : sineProd N (x + n) ^ 2 ≤ diagSum N := by
        rw [sq]; exact sineProd_mul_le_diagSum ht ht
      have hs2 : sineProd N (N - x + n) ^ 2 ≤ diagSum N := by
        rw [sq]; exact sineProd_mul_le_diagSum hu hu
      refine (sq_le_sq₀ (mul_nonneg (sineProd_pos ht).le (sineProd_pos hu).le)
        (by positivity)).1 ?_
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * -(κ / 2 * N) = -(κ * N) by
        push_cast; ring, sq (diagSum N), ← mul_assoc]
      rcases hor with h | h
      · exact mul_le_mul (hN _ ht h) hs2 (sq_nonneg _) (by positivity)
      · rw [mul_comm (sineProd N (x + n) ^ 2)]
        exact mul_le_mul (hN _ hu h) hs1 (sq_nonneg _) (by positivity)
    linarith [abs_nonneg (∏ i ∈ range n, cosDiff N x (i + 1))]
  calc |shortSum N x| ≤ ∑ n ∈ range x, |∏ i ∈ range n, cosDiff N x (i + 1)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ range x, exp (-(κ / 2 * N)) * diagSum N := sum_le_sum hterm
    _ ≤ N * (exp (-(κ / 2 * N)) * diagSum N) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (show x ≤ N by omega)

end ConjectureProofs.VolumeConjecture.Cable

import Canon.CyclicExpansion.Proofs.Existence.GraphSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.PSeries

/-!
# The limit of the coloured sums of a graph

At `A_r = -exp (iπ / 2r)` the quantum dimension of a colour `s` is, up to the sign `(-1) ^ (s - 1)`,
the quotient `sin (π s / r) / sin (π / r)`, and the phase of an edge tends to `1`.  The colours of a
connected graph are within a bound of the colour of one vertex, so the summands are dominated by a
negative power of that colour: the colours near `1` give the sum over all positive colourings, and
those near `r - 1`, the reflected ones, give the same up to the sign `(-1) ^ (∑ b)`.

## Main results

* `ConjectureProofs.SymplecticVolume.tendsto_graphSum`: the limit of a coloured sum.
* `ConjectureProofs.SymplecticVolume.tendsto_graphSum_div`: the same, normalised by the sum of
  one vertex.
* `ConjectureProofs.SymplecticVolume.colouringWeight_eq_of_parity`: the sign of a limiting
  summand.
-/

noncomputable section

open Filter Topology Complex
open scoped Real

namespace ConjectureProofs.SymplecticVolume

open Canon Canon.GraphSum

/-- The quotient `sin (π s / r) / sin (π / r)`. -/
def sinQuotient (r : ℕ) (s : ℤ) : ℝ := Real.sin (π * s / r) / Real.sin (π / r)

theorem mul_sinc (x : ℝ) : x * Real.sinc x = Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

/-- The quotient of sines of a colour tends to the colour. -/
theorem tendsto_sinQuotient (s : ℤ) :
    Tendsto (fun r : ℕ => sinQuotient r s) atTop (𝓝 (s : ℝ)) := by
  have h : ∀ c : ℝ, Tendsto (fun r : ℕ => Real.sinc (c / r)) atTop (𝓝 1) := fun c => by
    have h0 := (Real.continuous_sinc.tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat c)
    rwa [Real.sinc_zero] at h0
  have h1 := ((h (π * s)).div (h π) one_ne_zero).const_mul (s : ℝ)
  rw [div_one, mul_one] at h1
  refine h1.congr' ((eventually_ge_atTop 1).mono fun r hr => ?_)
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [Pi.div_apply, sinQuotient]
  rw [← mul_sinc (π * s / r), ← mul_sinc (π / r)]
  field_simp

theorem sinQuotient_sub (r : ℕ) (hr : r ≠ 0) (s : ℤ) :
    sinQuotient r (r - s) = sinQuotient r s := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr
  rw [sinQuotient, sinQuotient, ← Real.sin_pi_sub (π * s / r)]
  congr 2
  push_cast
  field_simp

/-- The quotient of sines is comparable with the distance of the colour to `0` and to `r`. -/
theorem sinQuotient_bounds {r : ℕ} {s : ℤ} (h1 : 1 ≤ s) (h2 : s ≤ (r : ℤ) - 1) :
    2 / π * (min s (r - s) : ℤ) ≤ sinQuotient r s ∧
      sinQuotient r s ≤ π / 2 * (min s (r - s) : ℤ) := by
  have hr : (2 : ℝ) ≤ r := by
    have : (2 : ℤ) ≤ r := by omega
    exact_mod_cast this
  suffices key : ∀ t : ℤ, 1 ≤ t → 2 * t ≤ r →
      2 / π * t ≤ sinQuotient r t ∧ sinQuotient r t ≤ π / 2 * t by
    rcases le_total s (r - s) with h | h
    · rw [min_eq_left h]
      exact key s h1 (by omega)
    · rw [min_eq_right h, ← sinQuotient_sub r (by omega) s]
      exact key _ (by omega) (by omega)
  intro t ht ht2
  have ht0 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht2' : 2 * (t : ℝ) ≤ r := by exact_mod_cast ht2
  have hπ := Real.pi_pos
  have hx : π * t / r ≤ π / 2 := by
    rw [div_le_div_iff₀ (by linarith) two_pos]
    nlinarith
  have hy : π / r ≤ π / 2 := div_le_div_of_nonneg_left hπ.le two_pos hr
  have hpos : 0 < Real.sin (π / r) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have a1 := Real.mul_le_sin (x := π * t / r) (by positivity) hx
  have a2 := Real.sin_le (x := π * t / r) (by positivity)
  have b1 := Real.mul_le_sin (x := π / r) (by positivity) hy
  have b2 := Real.sin_le (x := π / r) (by positivity)
  refine ⟨?_, ?_⟩
  · rw [sinQuotient, le_div_iff₀ hpos]
    calc 2 / π * t * Real.sin (π / r) ≤ 2 / π * t * (π / r) :=
          mul_le_mul_of_nonneg_left b2 (by positivity)
      _ = 2 / π * (π * t / r) := by ring
      _ ≤ _ := a1
  · rw [sinQuotient, div_le_iff₀ hpos]
    calc Real.sin (π * t / r) ≤ π * t / r := a2
      _ = π / 2 * t * (2 / π * (π / r)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left b1 (by positivity)

variable {A : ℂˣ} {r : ℕ}

/-- The bracket at `A_r` is a sine. -/
theorem bracket_eq_sin (hA : (A : ℂ) = -Complex.exp (I * π / (2 * r))) (hr : r ≠ 0) (s : ℤ) :
    ColourExponential.bracket A s = 2 * I * (Real.sin (π * s / r) : ℝ) := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have key : ∀ t : ℤ, ((A ^ (2 * t) : ℂˣ) : ℂ) = Complex.exp ((π * t / r : ℝ) * I) := fun t => by
    rw [Units.val_zpow_eq_zpow_val, hA, zpow_mul, zpow_two, neg_mul_neg, ← Complex.exp_add,
      ← Complex.exp_int_mul]
    congr 1
    push_cast
    field_simp
    ring
  rw [ColourExponential.bracket, key, show -(2 * s) = 2 * -s by ring, key, Complex.exp_mul_I,
    Complex.exp_mul_I, Complex.ofReal_sin]
  push_cast
  rw [show (π : ℂ) * -(s : ℂ) / r = -((π : ℂ) * s / r) by ring, Complex.cos_neg, Complex.sin_neg]
  ring

/-- The quantum dimension at `A_r`. -/
theorem quantumDim_eq_sinQuotient (hA : (A : ℂ) = -Complex.exp (I * π / (2 * r))) (hr : 2 ≤ r)
    (s : ℤ) : quantumDim A s = (((-1 : ℝ) ^ (s - 1) * sinQuotient r s : ℝ) : ℂ) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hsin : Real.sin (π / r) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos])).ne'
  have h := ColourExponential.quantumDim_mul A s
  have h1 : ColourExponential.bracket A 1 = 2 * I * (Real.sin (π / r) : ℝ) := by
    simpa using bracket_eq_sin hA (by omega) 1
  rw [h1, bracket_eq_sin hA (by omega), Units.val_zpow_eq_zpow_val] at h
  refine mul_right_cancel₀ (b := 2 * I * ((Real.sin (π / r) : ℝ) : ℂ))
    (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (ofReal_ne_zero.2 hsin)) (h.trans ?_)
  simp only [sinQuotient, Units.val_neg, Units.val_one, Complex.ofReal_mul, Complex.ofReal_zpow,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_div]
  rw [show ∀ a b c : ℂ, a * (b / c) * (2 * I * c) = a * (2 * I * b) * (c / c) from
    fun a b c => by ring, div_self (ofReal_ne_zero.2 hsin), mul_one]

theorem neg_one_zpow_abs {d : ℤ} (h : |d| = 1) (b : ℤ) :
    (-1 : ℂ) ^ (b * d) = (-1 : ℂ) ^ b := by
  rcases (abs_eq zero_le_one).1 h with rfl | rfl
  · rw [mul_one]
  · rw [mul_neg_one, zpow_neg, ← inv_zpow, inv_neg, inv_one]

/-- The phase of an edge at `A_r`. -/
theorem windingPhase_eq_exp (hA : (A : ℂ) = -Complex.exp (I * π / (2 * r))) {b x y : ℤ}
    (h : |x - y| = 1) :
    windingPhase A b x y =
      Complex.exp (((π * (b * (x * x - y * y) : ℤ) / (2 * r) : ℝ) : ℂ) * I) := by
  have hodd : ((-1 : ℂ) ^ b) * (-1 : ℂ) ^ (b * (x * x - y * y)) = 1 := by
    rcases (abs_eq zero_le_one).1 h with h1 | h1 <;>
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)] <;>
      refine Even.neg_one_zpow ?_
    · exact ⟨b * x, by obtain rfl : y = x - 1 := (by omega); ring⟩
    · exact ⟨-(b * x), by obtain rfl : y = x + 1 := (by omega); ring⟩
  rw [windingPhase, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
    Units.val_neg, Units.val_one, hA, neg_eq_neg_one_mul (Complex.exp _), mul_zpow, ← mul_assoc,
    hodd, one_mul, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

variable {V E : Type} [Fintype V] [Fintype E] {l rt : E → V} {b : E → ℤ} {n : V → ℤ}

/-- The summand of a coloured sum. -/
def summand (l rt : E → V) (b : E → ℤ) (n : V → ℤ) (A : ℂˣ) (σ : V → ℤ) : ℂ :=
  (∏ e, windingPhase A (b e) (σ (l e)) (σ (rt e))) * ∏ v, quantumDim A (σ v) ^ n v

/-- The limit of the summand of a colouring near `1`. -/
def colouringWeight (n : V → ℤ) (σ : V → ℤ) : ℝ := ∏ v, ((-1 : ℝ) ^ (σ v - 1) * σ v) ^ n v

theorem graphSum_eq_sum (A : ℂˣ) (r : ℕ) :
    graphSum l rt b n A r = ∑ σ ∈ colourSet l rt r, summand l rt b n A σ := by
  simp [graphSum, colourSet, summand]

/-- The phases of a colouring near `1` tend to `1`, its dimensions to the colours. -/
theorem tendsto_summand (A : ℕ → ℂˣ)
    (hA : ∀ r, 2 ≤ r → (A r : ℂ) = -Complex.exp (I * π / (2 * r))) {σ : V → ℤ}
    (hpos : ∀ v, 1 ≤ σ v) (hσ : ∀ e, |σ (l e) - σ (rt e)| = 1) :
    Tendsto (fun r => summand l rt b n (A r) σ) atTop (𝓝 (colouringWeight n σ : ℂ)) := by
  have hphase : Tendsto (fun r : ℕ => ∏ e, windingPhase (A r) (b e) (σ (l e)) (σ (rt e))) atTop
      (𝓝 (∏ _e : E, (1 : ℂ))) := by
    refine tendsto_finsetProd _ fun e _ => ?_
    have h0 := (((Complex.continuous_ofReal.mul (continuous_const (y := I))).cexp).tendsto 0).comp
      ((tendsto_const_div_atTop_nhds_zero_nat
        (π * (b e * (σ (l e) * σ (l e) - σ (rt e) * σ (rt e)) : ℤ) / 2)))
    simp only [Function.comp_def, Pi.mul_apply, ofReal_zero, zero_mul, Complex.exp_zero] at h0
    refine Tendsto.congr' ((eventually_ge_atTop 2).mono fun r hr => ?_) h0
    beta_reduce
    rw [windingPhase_eq_exp (hA r hr) (hσ e), div_div]
  have hdim : Tendsto (fun r : ℕ => ∏ v, quantumDim (A r) (σ v) ^ n v) atTop
      (𝓝 (∏ v, ((((-1 : ℝ) ^ (σ v - 1) * σ v : ℝ)) : ℂ) ^ n v)) := by
    refine tendsto_finsetProd _ fun v _ => Tendsto.zpow₀ ?_ _ (Or.inl ?_)
    · have h0 := (Complex.continuous_ofReal.tendsto _).comp
        ((tendsto_sinQuotient (σ v)).const_mul ((-1 : ℝ) ^ (σ v - 1)))
      exact Tendsto.congr' ((eventually_ge_atTop 2).mono fun r hr =>
        (quantumDim_eq_sinQuotient (hA r hr) hr (σ v)).symm) h0
    · exact ofReal_ne_zero.2 (mul_ne_zero (zpow_ne_zero _ (by norm_num))
        (Int.cast_ne_zero.2 (by have := hpos v; omega)))
  simpa [colouringWeight, summand] using hphase.mul hdim

/-- Reflecting all colours at half the level multiplies a summand by a sign. -/
theorem summand_reflect (hA : (A : ℂ) = -Complex.exp (I * π / (2 * r))) (hr : 2 ≤ r)
    (hn : Even (∑ v, n v)) {σ : V → ℤ} (hσ : ∀ e, |σ (l e) - σ (rt e)| = 1) :
    summand l rt b n A (fun v => r - σ v) = (-1) ^ (∑ e, b e) * summand l rt b n A σ := by
  have hphase : ∀ e, windingPhase A (b e) (r - σ (l e)) (r - σ (rt e)) =
      (-1) ^ b e * windingPhase A (b e) (σ (l e)) (σ (rt e)) := fun e => by
    rw [windingPhase_eq_exp hA (by rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact hσ e),
      windingPhase_eq_exp hA (hσ e),
      ← neg_one_zpow_abs (by rw [abs_sub_comm]; exact hσ e : |σ (rt e) - σ (l e)| = 1) (b e),
      ← exp_pi_mul_I, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
    ring
  have hdim : ∀ v, quantumDim A (r - σ v) ^ n v =
      (-1) ^ ((r : ℤ) * n v) * quantumDim A (σ v) ^ n v := fun v => by
    have hs : (-1 : ℝ) ^ ((r : ℤ) - σ v - 1) = (-1) ^ (r : ℤ) * (-1) ^ (σ v - 1) := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), neg_one_zpow_eq_ite, neg_one_zpow_eq_ite]
      congr 1
      simp only [eq_iff_iff, Int.even_iff]
      omega
    rw [quantumDim_eq_sinQuotient hA hr, quantumDim_eq_sinQuotient hA hr,
      sinQuotient_sub r (by omega), hs, zpow_mul, ← mul_zpow, mul_assoc]
    push_cast
    ring
  have hzpow : ∀ {ι : Type} [Fintype ι] (f : ι → ℤ),
      ∏ i, (-1 : ℂ) ^ f i = (-1) ^ ∑ i, f i := fun {ι} _ f => by
    have h := congrArg (fun u : ℂˣ => (u : ℂ)) (prod_zpow_eq (-1 : ℂˣ) Finset.univ f)
    simpa using h
  simp only [summand, hphase, hdim, Finset.prod_mul_distrib, hzpow, ← Finset.mul_sum,
    (hn.mul_left (r : ℤ)).neg_one_zpow]
  ring

/-- The absolute value of a summand. -/
theorem norm_summand (hA : (A : ℂ) = -Complex.exp (I * π / (2 * r))) (hr : 2 ≤ r) {σ : V → ℤ}
    (hσ : σ ∈ colourSet l rt r) : ‖summand l rt b n A σ‖ = ∏ v, sinQuotient r (σ v) ^ n v := by
  rw [mem_colourSet] at hσ
  have hpos : ∀ v, 0 ≤ sinQuotient r (σ v) := fun v => by
    refine le_trans ?_ (sinQuotient_bounds (hσ.1 v).1 (hσ.1 v).2).1
    have : (0 : ℤ) ≤ min (σ v) ((r : ℤ) - σ v) := le_min (by have := hσ.1 v; omega)
      (by have := hσ.1 v; omega)
    exact mul_nonneg (by positivity) (by exact_mod_cast this)
  rw [summand, norm_mul, norm_prod, norm_prod,
    Finset.prod_eq_one fun e _ => by
      rw [windingPhase_eq_exp hA (hσ.2 e), norm_exp_ofReal_mul_I], one_mul]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [norm_zpow, quantumDim_eq_sinQuotient hA hr, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_of_nonneg (hpos v)]

/-- Powers of numbers within a factor of each other. -/
theorem zpow_le_mul_zpow {a m c : ℝ} (hm : 0 < m) (hc : 0 < c) (h1 : m / c ≤ a) (h2 : a ≤ c * m)
    (k : ℤ) : a ^ k ≤ c ^ |k| * m ^ k := by
  have ha : 0 < a := lt_of_lt_of_le (div_pos hm hc) h1
  rcases le_or_gt 0 k with h | h
  · rw [abs_of_nonneg h, ← mul_zpow]
    exact zpow_le_zpow_left₀ h ha.le h2
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j : ℤ) := ⟨k.natAbs, by omega⟩
    rw [abs_neg, Nat.abs_cast, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast,
      ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos ha j) (pow_pos hm j),
        one_mul, ← mul_pow]
    exact pow_le_pow_left₀ hm.le (by rw [div_le_iff₀ hc] at h1; linarith) j

/-- A colouring as a function to the natural numbers. -/
theorem colouringWeight_natCast (f : V → ℕ) (hf : ∀ v, 1 ≤ f v) :
    colouringWeight n (fun v => (f v : ℤ)) = ∏ v, ((-1 : ℝ) ^ (f v - 1) * f v) ^ n v := by
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← zpow_natCast (-1 : ℝ) (f v - 1), Nat.cast_sub (hf v), Int.cast_natCast]
  rfl

/-- The colouring weights are summable, and a coloured sum tends to their sum, once for the colours
near `1` and once, with the sign of the windings, for those near the level. -/
theorem tendsto_graphSum
    (hc : ∀ v w, Relation.EqvGen (fun p q => ∃ e, l e = p ∧ rt e = q) v w)
    (hn : Even (∑ v, n v)) (hn2 : ∑ v, n v ≤ -2) (A : ℕ → ℂˣ)
    (hA : ∀ r, 2 ≤ r → (A r : ℂ) = -Complex.exp (I * π / (2 * r))) :
    Summable (fun f : {f : V → ℕ // (∀ v, 1 ≤ f v) ∧ ∀ e, |(f (l e) : ℤ) - f (rt e)| = 1} =>
      ∏ v, ((-1 : ℝ) ^ (f.1 v - 1) * f.1 v) ^ n v) ∧
    Tendsto (fun r => graphSum l rt b n (A r) r) atTop
      (𝓝 (((1 + (-1) ^ (∑ e, b e)) *
        ∑' f : {f : V → ℕ // (∀ v, 1 ≤ f v) ∧ ∀ e, |(f (l e) : ℤ) - f (rt e)| = 1},
          ∏ v, ((-1 : ℝ) ^ (f.1 v - 1) * f.1 v) ^ n v : ℝ) : ℂ)) := by
  classical
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hn2
  obtain ⟨M, hM⟩ := exists_offset_bound hc v₀
  set ok : (V → ℤ) → Prop :=
    fun σ => (∀ v, 1 ≤ σ v) ∧ ∀ e, |σ (l e) - σ (rt e)| = 1 with hok
  have hbd : ∀ σ : V → ℤ, (∀ e, |σ (l e) - σ (rt e)| = 1) → ∀ v, |σ v - σ v₀| ≤ M := fun σ hσ =>
    hM (fun v => σ v - σ v₀) (sub_self _) fun e => by simpa using hσ e
  set c : ℝ := π / 2 * (M + 1) with hc'
  have hcpos : 0 < c := by positivity
  set K : ℝ := ∏ v, c ^ |n v| with hK
  set Bd : (V → ℤ) → ℝ := fun σ => if ok σ then K * (σ v₀ : ℝ) ^ (∑ v, n v) else 0 with hBd
  have hBdsum : Summable Bd := by
    rw [← summable_subtype_iff_indicator (s := {σ | ok σ}) (f := Bd) |>.trans
      (iff_of_eq (congrArg Summable (funext fun σ => by
        by_cases h : ok σ <;> simp [Bd, h])))]
    let S := {δ : V → ℤ // ∀ v, |δ v| ≤ M}
    have : Finite S := Set.Finite.to_subtype ((Set.Finite.pi fun _ : V =>
      Set.finite_Icc (-(M : ℤ)) M).subset fun δ hδ v _ => abs_le.1 (hδ v))
    let i : {σ : V → ℤ // ok σ} → ℕ × S := fun σ =>
      ((σ.1 v₀).toNat, ⟨fun v => σ.1 v - σ.1 v₀, hbd σ.1 σ.2.2⟩)
    have hi : Function.Injective i := fun σ σ' h => by
      simp only [i, Prod.mk.injEq] at h
      refine Subtype.ext (funext fun v => ?_)
      have := congrFun (congrArg Subtype.val h.2) v
      have := σ.2.1 v₀
      have := σ'.2.1 v₀
      simp only at *
      omega
    have hsum : Summable fun p : ℕ × S => K * (p.1 : ℝ) ^ (∑ v, n v) := by
      have h1 : Summable fun s : ℕ => K * (s : ℝ) ^ (∑ v, n v) :=
        (Real.summable_nat_rpow.2 (show ((∑ v, n v : ℤ) : ℝ) < -1 by
          have h2 : ((∑ v, n v : ℤ) : ℝ) ≤ ((-2 : ℤ) : ℝ) := Int.cast_le.2 hn2
          rw [show ((-2 : ℤ) : ℝ) = -2 by norm_num] at h2
          linarith)).congr (fun s => Real.rpow_intCast _ _) |>.mul_left K
      have := Fintype.ofFinite S
      exact ((h1.abs.mul_of_nonneg (Summable.of_finite (f := fun _ : S => (1 : ℝ)))
        (fun _ => abs_nonneg _) fun _ => zero_le_one).congr fun p => mul_one _).of_abs
    refine (hsum.comp_injective hi).congr fun σ => ?_
    simp only [Function.comp_apply, i, Bd, if_pos σ.2]
    congr 2
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by have := σ.2.1 v₀; omega)]
  have hle : ∀ r : ℕ, 2 ≤ r → ∀ σ ∈ colourSet l rt r, 2 * σ v₀ ≤ r →
      ‖summand l rt b n (A r) σ‖ ≤ Bd σ := by
    intro r hr σ hσ h2
    rw [norm_summand (hA r hr) hr hσ]
    obtain ⟨hrange, hstep⟩ := mem_colourSet.1 hσ
    rw [hBd]
    simp only
    rw [if_pos ⟨fun v => (hrange v).1, hstep⟩, hK]
    have hsum : (σ v₀ : ℝ) ^ (∑ v, n v) = ∏ v, (σ v₀ : ℝ) ^ n v := by
      have hne : (σ v₀ : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by have := hrange v₀; omega)
      induction (Finset.univ : Finset V) using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, zpow_add₀ hne, ih]
    rw [hsum, ← Finset.prod_mul_distrib]
    have h0 : (1 : ℝ) ≤ σ v₀ := by exact_mod_cast (hrange v₀).1
    have hpos : ∀ v, (0 : ℝ) < sinQuotient r (σ v) := fun v => by
      refine lt_of_lt_of_le ?_ (sinQuotient_bounds (hrange v).1 (hrange v).2).1
      have h : (1 : ℤ) ≤ min (σ v) (r - σ v) :=
        le_min (hrange v).1 (by have := hrange v; omega)
      have h' : (1 : ℝ) ≤ ((min (σ v) (r - σ v) : ℤ) : ℝ) := by exact_mod_cast h
      positivity
    refine Finset.prod_le_prod (fun v _ => (zpow_pos (hpos v) _).le) fun v _ =>
      zpow_le_mul_zpow (by linarith) hcpos ?_ ?_ _
    · refine le_trans ?_ (sinQuotient_bounds (hrange v).1 (hrange v).2).1
      have h := abs_le.1 (hbd σ hstep v)
      have h3 : σ v₀ ≤ (M + 1) * min (σ v) (r - σ v) := by
        rcases min_choice (σ v) ((r : ℤ) - σ v) with e | e <;> rw [e] <;>
          nlinarith [hrange v, h.1, h.2]
      have h3' : (σ v₀ : ℝ) ≤ ((M : ℝ) + 1) * ((min (σ v) (r - σ v) : ℤ) : ℝ) := by
        exact_mod_cast h3
      rw [hc', div_le_iff₀ (by positivity)]
      calc (σ v₀ : ℝ) ≤ _ := h3'
        _ = _ := by field_simp
    · refine le_trans (sinQuotient_bounds (hrange v).1 (hrange v).2).2 ?_
      have h := abs_le.1 (hbd σ hstep v)
      have h3 : min (σ v) (r - σ v) ≤ (M + 1) * σ v₀ := by
        refine (min_le_left _ _).trans ?_
        nlinarith [hrange v₀, h.2, (hrange v₀).1]
      have h3' : ((min (σ v) (r - σ v) : ℤ) : ℝ) ≤ ((M : ℝ) + 1) * σ v₀ := by exact_mod_cast h3
      rw [hc']
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h3' (by positivity : (0 : ℝ) ≤ π / 2)]
  set L : (V → ℤ) → ℂ := fun σ => if ok σ then (colouringWeight n σ : ℂ) else 0 with hL
  -- the limit of the sum over the colourings that satisfy an eventually true condition
  have hlim : ∀ (P : ℕ → ℤ → Prop),
      (∀ r x, P r x → 2 * x ≤ r) → (∀ x, ∀ᶠ r in atTop, P r x) →
      Tendsto (fun r : ℕ => ∑ σ ∈ colourSet l rt r,
        if P r (σ v₀) then summand l rt b n (A r) σ else 0) atTop (𝓝 (∑' σ, L σ)) := by
    intro P hP hPev
    have heq : ∀ r : ℕ, ∑' σ, (if σ ∈ colourSet l rt r ∧ P r (σ v₀) then
          summand l rt b n (A r) σ else 0) =
        ∑ σ ∈ colourSet l rt r, if P r (σ v₀) then summand l rt b n (A r) σ else 0 := fun r => by
      rw [tsum_eq_sum (s := colourSet l rt r) fun σ hσ => if_neg fun h => hσ h.1]
      exact Finset.sum_congr rfl fun σ hσ => by simp [hσ]
    simp only [← heq]
    refine tendsto_tsum_of_dominated_convergence hBdsum (fun σ => ?_) ?_
    · simp only [hL]
      split_ifs with h
      · refine Tendsto.congr' ?_ (tendsto_summand (b := b) A hA h.1 h.2)
        filter_upwards [hPev (σ v₀), eventually_all.2 fun v => eventually_ge_atTop
          ((σ v).toNat + 1)] with r h1 h2
        rw [if_pos ⟨mem_colourSet.2 ⟨fun v => ⟨h.1 v, by have := h2 v; omega⟩, h.2⟩, h1⟩]
      · refine Tendsto.congr' (Eventually.of_forall fun r => (if_neg fun h' => h ?_).symm)
          tendsto_const_nhds
        exact ⟨fun v => ((mem_colourSet.1 h'.1).1 v).1, (mem_colourSet.1 h'.1).2⟩
    · filter_upwards [eventually_ge_atTop 2] with r hr σ
      split_ifs with h
      · exact hle r hr σ h.1 (hP r _ h.2)
      · simp only [norm_zero, hBd]
        split_ifs with h'
        · have : (0 : ℝ) < σ v₀ := by exact_mod_cast h'.1 v₀
          positivity
        · exact le_rfl
  have hlo := hlim (fun r x => 2 * x ≤ r) (fun _ _ h => h) fun x => by
    filter_upwards [eventually_ge_atTop (2 * x).toNat] with r hr
    omega
  have hhi := (hlim (fun r x => 2 * x < r) (fun _ _ h => h.le) fun x => by
    filter_upwards [eventually_ge_atTop ((2 * x).toNat + 1)] with r hr
    omega).const_mul ((-1 : ℂ) ^ (∑ e, b e))
  have hsplit : ∀ᶠ r : ℕ in atTop,
      (∑ σ ∈ colourSet l rt r, if 2 * σ v₀ ≤ (r : ℤ) then summand l rt b n (A r) σ else 0) +
        (-1 : ℂ) ^ (∑ e, b e) *
          (∑ σ ∈ colourSet l rt r, if 2 * σ v₀ < (r : ℤ) then summand l rt b n (A r) σ else 0) =
      graphSum l rt b n (A r) r := by
    filter_upwards [eventually_ge_atTop 2] with r hr
    have hmem : ∀ σ ∈ colourSet l rt r, (fun v => (r : ℤ) - σ v) ∈ colourSet l rt r := fun σ hσ =>
      mem_colourSet.2 ⟨fun v => by have := (mem_colourSet.1 hσ).1 v; omega, fun e => by
        rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact (mem_colourSet.1 hσ).2 e⟩
    rw [graphSum_eq_sum, ← Finset.sum_filter, ← Finset.sum_filter,
      ← Finset.sum_filter_add_sum_filter_not (colourSet l rt r) (fun σ => 2 * σ v₀ ≤ (r : ℤ))]
    refine congrArg _ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun σ v => (r : ℤ) - σ v) (fun σ v => (r : ℤ) - σ v)
      (fun σ hσ => ?_) (fun σ hσ => ?_) (fun σ _ => by funext v; ring)
      (fun σ _ => by funext v; ring) fun σ hσ => ?_
    · simp only [Finset.mem_filter] at hσ ⊢
      exact ⟨hmem σ hσ.1, by omega⟩
    · simp only [Finset.mem_filter] at hσ ⊢
      exact ⟨hmem σ hσ.1, by omega⟩
    · exact (summand_reflect (hA r hr) hr hn (mem_colourSet.1 (Finset.mem_filter.1 hσ).1).2).symm
  set g : {f : V → ℕ // (∀ v, 1 ≤ f v) ∧ ∀ e, |(f (l e) : ℤ) - f (rt e)| = 1} → (V → ℤ) :=
    fun f v => (f.1 v : ℤ) with hg
  have hginj : Function.Injective g := fun f f' h =>
    Subtype.ext (funext fun v => Int.ofNat.inj (congrFun h v))
  have hgL : ∀ f, L (g f) =
      ((∏ v, ((-1 : ℝ) ^ (f.1 v - 1) * f.1 v) ^ n v : ℝ) : ℂ) := fun f => by
    simp only [hL]
    rw [if_pos ⟨fun v => show (1 : ℤ) ≤ (f.1 v : ℤ) by exact_mod_cast f.2.1 v, f.2.2⟩,
      colouringWeight_natCast _ f.2.1]
  have hnorm : ∀ σ, ‖L σ‖ ≤ Bd σ := fun σ => by
    by_cases h : ok σ
    · refine le_of_tendsto ((continuous_norm.tendsto _).comp (tendsto_summand (b := b) A hA h.1 h.2)
        |> fun t => by simpa [hL, h] using t) ?_
      filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (2 * σ v₀).toNat,
        eventually_all.2 fun v => eventually_ge_atTop ((σ v).toNat + 1)] with r hr h1 h2
      exact hle r hr σ
        (mem_colourSet.2 ⟨fun v => ⟨h.1 v, by have := h2 v; omega⟩, h.2⟩) (by omega)
    · simp [hL, hBd, h]
  refine ⟨Complex.summable_ofReal.1 ((Summable.of_norm_bounded hBdsum hnorm).comp_injective
    hginj |>.congr hgL), ?_⟩
  have hts : ∑' σ, L σ = ((∑' f : {f : V → ℕ // (∀ v, 1 ≤ f v) ∧
      ∀ e, |(f (l e) : ℤ) - f (rt e)| = 1},
        ∏ v, ((-1 : ℝ) ^ (f.1 v - 1) * f.1 v) ^ n v : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, ← tsum_congr hgL]
    refine (hginj.tsum_eq fun σ hσ => ?_).symm
    have h : ok σ := by
      by_contra h
      exact hσ (if_neg h)
    refine ⟨⟨fun v => (σ v).toNat,
      fun v => show 1 ≤ (σ v).toNat by have := h.1 v; omega, fun e => ?_⟩, ?_⟩
    · rw [Int.toNat_of_nonneg (by have := h.1 (l e); omega),
        Int.toNat_of_nonneg (by have := h.1 (rt e); omega)]
      exact h.2 e
    · funext v
      exact Int.toNat_of_nonneg (by have := h.1 v; omega)
  have := Tendsto.congr' (f₂ := fun r => graphSum l rt b n (A r) r)
    (hsplit.mono fun r hr => by convert hr) (hlo.add hhi)
  rw [hts] at this
  convert this using 2
  push_cast
  ring

/-- The coloured sum of a connected graph over the sum of one vertex, in the limit. -/
theorem tendsto_graphSum_div
    (hc : ∀ v w, Relation.EqvGen (fun p q => ∃ e, l e = p ∧ rt e = q) v w)
    {g : ℕ} (hg : 2 ≤ g) (hn : ∑ v, n v = 2 - 2 * (g : ℤ)) (A : ℕ → ℂˣ)
    (hA : ∀ r, 2 ≤ r → (A r : ℂ) = -Complex.exp (I * π / (2 * r))) :
    Tendsto (fun r : ℕ => graphSum l rt b n (A r) r /
      ∑ s ∈ Finset.Icc (1 : ℤ) (r - 1), quantumDim (A r) s ^ (2 - 2 * (g : ℤ))) atTop
      (𝓝 (((1 + (-1) ^ (∑ e, b e)) / 2 *
        ((∑' f : {f : V → ℕ // (∀ v, 1 ≤ f v) ∧ ∀ e, |(f (l e) : ℤ) - f (rt e)| = 1},
          ∏ v, ((-1 : ℝ) ^ (f.1 v - 1) * f.1 v) ^ n v) /
          ∑' s : ℕ, 1 / ((s : ℝ) + 1) ^ (2 * g - 2)) : ℝ) : ℂ)) := by
  classical
  obtain ⟨-, h1⟩ := tendsto_graphSum (b := b) hc (by rw [hn]; exact ⟨1 - g, by ring⟩)
    (by rw [hn]; omega) A hA
  obtain ⟨hsum, h2⟩ := tendsto_graphSum (V := Unit) (E := Empty) (l := fun _ => ())
    (rt := fun _ => ()) (b := fun _ => 0) (n := fun _ => 2 - 2 * (g : ℤ))
    (fun _ _ => Relation.EqvGen.refl _) (by simp; exact ⟨1 - g, by ring⟩) (by simp; omega) A hA
  set Z := ∑' s : ℕ, 1 / ((s : ℝ) + 1) ^ (2 * g - 2) with hZ
  let i : ℕ → {f : Unit → ℕ // (∀ v, 1 ≤ f v) ∧ ∀ e : Empty,
      |(f ((fun _ => ()) e) : ℤ) - f ((fun _ => ()) e)| = 1} :=
    fun s => ⟨fun _ => s + 1, fun _ => by simp, fun e => e.elim⟩
  have hi : Function.Bijective i := ⟨fun s t h => by
      simpa [i] using congrFun (congrArg Subtype.val h) (),
    fun f => ⟨f.1 () - 1, Subtype.ext (funext fun _ => by
      show f.1 () - 1 + 1 = f.1 ()
      exact Nat.sub_add_cancel (f.2.1 ()))⟩⟩
  have heval : ∀ s, ∏ v : Unit, ((-1 : ℝ) ^ ((i s).1 v - 1) * (i s).1 v) ^ (2 - 2 * (g : ℤ)) =
      1 / ((s : ℝ) + 1) ^ (2 * g - 2) := fun s => by
    simp only [i, Finset.univ_unique, Finset.prod_singleton, Nat.add_sub_cancel]
    rw [show 2 - 2 * (g : ℤ) = -((2 * g - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div,
      mul_pow, ← pow_mul, Even.neg_one_pow ⟨s * (g - 1), by
        rw [show 2 * g - 2 = 2 * (g - 1) by omega]; ring⟩, one_mul]
    push_cast
    rfl
  have hval : Summable (fun s : ℕ => 1 / ((s : ℝ) + 1) ^ (2 * g - 2)) :=
    (hsum.comp_injective hi.1).congr heval
  have hpos : 0 < Z := hval.tsum_pos (fun s => by positivity) 0 (by positivity)
  rw [← (Equiv.ofBijective i hi).tsum_eq] at h2
  simp only [Equiv.ofBijective_apply, heval, ← hZ, Fintype.sum_empty, zpow_zero] at h2
  have hden : ∀ r : ℕ, graphSum (fun _ : Empty => ()) (fun _ => ()) (fun _ => 0)
      (fun _ => 2 - 2 * (g : ℤ)) (A r) r =
      ∑ s ∈ Finset.Icc (1 : ℤ) (r - 1), quantumDim (A r) s ^ (2 - 2 * (g : ℤ)) := fun r => by
    rw [graphSum_eq_sum]
    refine Finset.sum_nbij' (fun σ => σ ()) (fun s _ => s) (fun σ hσ => ?_) (fun s hs => ?_)
      (fun σ _ => rfl) (fun s _ => rfl) (fun σ _ => by simp [summand])
    · simpa using (mem_colourSet.1 hσ).1 ()
    · exact mem_colourSet.2 ⟨fun _ => by simpa using hs, fun e => e.elim⟩
  simp only [hden] at h2
  convert h1.div h2 (ofReal_ne_zero.2 (by positivity)) using 2
  · rfl
  · push_cast
    field_simp
    ring

/-- With as many ends of edges at a vertex as its exponent, modulo two, the sign of a summand is
that of the number of edges. -/
theorem colouringWeight_eq_of_parity
    (hn : ∀ v, Even (n v + (({e | l e = v}.ncard + {e | rt e = v}.ncard : ℕ) : ℤ)))
    (f : {f : V → ℕ // (∀ v, 1 ≤ f v) ∧ ∀ e, |(f (l e) : ℤ) - f (rt e)| = 1}) :
    ∏ v, ((-1 : ℝ) ^ (f.1 v - 1) * f.1 v) ^ n v =
      (-1) ^ Fintype.card E * ∏ v, (f.1 v : ℝ) ^ n v := by
  classical
  rw [Finset.prod_congr rfl fun v _ => mul_zpow ((-1 : ℝ) ^ (f.1 v - 1)) (f.1 v : ℝ) (n v),
    Finset.prod_mul_distrib]
  congr 1
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at hn
  have h1 : ∀ v, ((-1 : ℝ) ^ (f.1 v - 1)) ^ n v = ((-1 : ℝ) ^ (f.1 v - 1)) ^
      ((Finset.univ.filter fun e => l e = v).card + (Finset.univ.filter fun e => rt e = v).card) :=
    fun v => by
    rw [← zpow_natCast (-1 : ℝ) (f.1 v - 1), ← zpow_mul, ← zpow_natCast _ (_ + _), ← zpow_mul]
    obtain ⟨j, hj⟩ := hn v
    rw [show n v = -((_ + _ : ℕ) : ℤ) + 2 * j from by rw [← two_mul] at hj; linarith,
      mul_add, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      ((even_two_mul j).mul_left _).neg_one_zpow, mul_one, mul_neg, zpow_neg, ← inv_zpow, inv_neg,
      inv_one]
  simp only [h1, pow_add, Finset.prod_mul_distrib, ← Finset.prod_const]
  rw [Finset.prod_fiberwise' Finset.univ l (fun v => (-1 : ℝ) ^ (f.1 v - 1)),
    Finset.prod_fiberwise' Finset.univ rt (fun v => (-1 : ℝ) ^ (f.1 v - 1)),
    ← Finset.prod_mul_distrib]
  refine (Finset.prod_congr rfl (g := fun _ => (-1 : ℝ)) fun e _ => ?_).trans
    (by rw [Finset.prod_const, Finset.card_univ])
  rw [← pow_add, neg_one_pow_eq_ite, if_neg]
  rcases (abs_eq zero_le_one).1 (f.2.2 e) with h | h <;>
    · have := f.2.1 (l e)
      have := f.2.1 (rt e)
      rw [Nat.even_iff]
      omega

end ConjectureProofs.SymplecticVolume

end

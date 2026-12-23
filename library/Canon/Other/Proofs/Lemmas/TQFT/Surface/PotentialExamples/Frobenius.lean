import Canon.Other.Proofs.Lemmas.TQFT.Surface.PotentialExamples.Saddles

/-!
# Two functions on a four-holed sphere

Holes at `-20` and `0` (incoming) and at `1` (outgoing) in a disc with outgoing outer circle. With
strengths `1, 1, -1` the segment between the incoming holes is below the level of `log 20` between
the two saddles; with strengths `1, 3, -1` the hole at `-20` is alone outside the circle of radius
`10` below the level of `log 600` between the two saddles.

## Main result

* `exists_frobenius_functions`.
-/

open Set Filter CategoryTheory Canon.Manifold
open scoped Manifold Topology ContDiff

noncomputable section

namespace Canon.TQFT

/-- The centres of the four-holed sphere. -/
def frobeniusCentre : Fin 3 → ℂ :=
  ![-20, 0, 1]

/-- The centres differ. -/
theorem injective_frobeniusCentre : Function.Injective frobeniusCentre := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [frobeniusCentre] at h ⊢ <;> norm_num at h

/-- A point avoids the centres. -/
theorem notMem_range_frobeniusCentre {z : ℂ} :
    z ∉ range frobeniusCentre ↔ z + 20 ≠ 0 ∧ z ≠ 0 ∧ z - 1 ≠ 0 := by
  simp [frobeniusCentre, sub_eq_zero, eq_neg_iff_add_eq_zero]
  tauto

/-- The potential with strengths `1, k, -1` as a logarithm. -/
theorem logSum_frobenius (k : ℕ) {z : ℂ} (hz : z ∉ range frobeniusCentre) :
    logSum frobeniusCentre ![1, k, -1] z = Real.log (‖z + 20‖ * ‖z‖ ^ k / ‖z - 1‖) := by
  obtain ⟨h₀, h₁, h₂⟩ := notMem_range_frobeniusCentre.1 hz
  rw [Real.log_div (mul_ne_zero (norm_ne_zero_iff.2 h₀) (pow_ne_zero _ (norm_ne_zero_iff.2 h₁)))
    (norm_ne_zero_iff.2 h₂), Real.log_mul (norm_ne_zero_iff.2 h₀)
    (pow_ne_zero _ (norm_ne_zero_iff.2 h₁)), Real.log_pow]
  simp [logSum, frobeniusCentre, Fin.sum_univ_three, sub_eq_add_neg]

/-- The potential with strengths `1, k, -1` at a real point. -/
theorem logSum_frobenius_real (k : ℕ) {x : ℝ} (hx : x + 20 ≠ 0 ∧ x ≠ 0 ∧ x - 1 ≠ 0) :
    (x : ℂ) ∉ range frobeniusCentre ∧
      logSum frobeniusCentre ![1, k, -1] x = Real.log (|x + 20| * |x| ^ k / |x - 1|) := by
  have hz : (x : ℂ) ∉ range frobeniusCentre := notMem_range_frobeniusCentre.2
    ⟨mod_cast hx.1, mod_cast hx.2.1, mod_cast hx.2.2⟩
  refine ⟨hz, (logSum_frobenius k hz).trans ?_⟩
  norm_cast

/-- The function with the segment between the incoming holes below its regular level. -/
theorem exists_frobenius_join :
    ∃ r₀ > 0, ∀ D : HoledDisc 3, D.centre = frobeniusCentre → D.radius < r₀ → 1 / r₀ < D.outer →
      ∀ h : Function.Bijective (Sum.elim ![some 0, some 1] ![some 2, none]),
        ∃ (f : (D.bordism ![some 0, some 1] ![some 2, none] h).carrier → ℝ) (t : ℝ),
          (IsAdaptedMorseFunction (collarModel 1) f
              (D.bordism ![some 0, some 1] ![some 2, none] h).inBoundary
              (D.bordism ![some 0, some 1] ![some 2, none] h).outBoundary ∧
            t ∈ Ioo (0 : ℝ) 1 ∧ (∀ x, IsCriticalPoint (collarModel 1) f x → f x ≠ t) ∧
            (∃ x₁ x₂, {x | IsCriticalPoint (collarModel 1) f x} = {x₁, x₂} ∧
              f x₁ < t ∧ t < f x₂) ∧
            ∀ x, IsCriticalPoint (collarModel 1) f x → ¬IsLocalMax f x ∧ ¬IsLocalMin f x) ∧
          ∀ x (a : ℝ), -20 + D.radius ≤ a → a ≤ -D.radius →
            (a : ℂ) = (D.domain (HoledDisc.boundary ![some 0, some 1] ![some 2, none] h)).val x →
              f x ≤ t := by
  have hs21 : √21 ^ 2 = (21 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs21' : ((√21 : ℝ) : ℂ) ^ 2 = 21 := by rw [← Complex.ofReal_pow, hs21]; norm_num
  have l21 : (4.58 : ℝ) < √21 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have u21 : √21 < 4.59 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hw₁ : ∀ i, ![(1 : ℝ), (1 : ℕ), -1] i ≠ 0 := by intro i; fin_cases i <;> norm_num
  obtain ⟨a1r, a1v⟩ := logSum_frobenius_real 1 (x := 1 - √21)
    ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨a2r, a2v⟩ := logSum_frobenius_real 1 (x := 1 + √21)
    ⟨by linarith, by linarith, by linarith⟩
  have ha1 : logSum frobeniusCentre ![1, (1 : ℕ), -1] (1 - √21 : ℝ) < Real.log 20 := by
    rw [a1v, abs_of_pos (by linarith : 0 < 1 - √21 + 20), abs_of_neg (by linarith : 1 - √21 < 0),
      abs_of_neg (by linarith : 1 - √21 - 1 < 0), pow_one]
    refine Real.log_lt_log (div_pos (mul_pos (by linarith) (by linarith)) (by linarith)) ?_
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have ha2 : Real.log 20 < logSum frobeniusCentre ![1, (1 : ℕ), -1] (1 + √21 : ℝ) := by
    rw [a2v, abs_of_pos (by linarith : 0 < 1 + √21 + 20), abs_of_pos (by linarith : 0 < 1 + √21),
      abs_of_pos (by linarith : 0 < 1 + √21 - 1), pow_one]
    refine Real.log_lt_log (by norm_num) ?_
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  obtain ⟨r₁, hr₁, key⟩ := exists_saddle_function (p := 2) (q := 2) injective_frobeniusCentre hw₁
    (by norm_num [Fin.sum_univ_succ])
    (N := fun z ↦ z ^ 2 - 2 * z - 20) (N' := fun z ↦ 2 * z - 2)
    (Q := fun z ↦ (z + 20) * z * (z - 1))
    (fun z hz ↦ by
      obtain ⟨h₀, h₁, h₂⟩ := notMem_range_frobeniusCentre.1 hz
      simp only [logSumSlope, frobeniusCentre, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_zero,
        sub_neg_eq_add]
      push_cast
      field_simp
      ring)
    (fun z hz ↦ by
      obtain ⟨h₀, h₁, h₂⟩ := notMem_range_frobeniusCentre.1 hz
      exact mul_ne_zero (mul_ne_zero h₀ h₁) h₂)
    (by fun_prop)
    (fun z ↦ ((((hasDerivAt_id z).pow 2).sub ((hasDerivAt_id z).const_mul 2)).sub_const
      20).congr_deriv (by simp))
    (z₁ := ((1 - √21 : ℝ) : ℂ)) (z₂ := ((1 + √21 : ℝ) : ℂ))
    (fun z ↦ by
      rw [show z ^ 2 - 2 * z - 20 = (z - (1 - √21 : ℝ)) * (z - (1 + √21 : ℝ)) by
        push_cast; linear_combination hs21']
      simp [sub_eq_zero])
    a1r a2r
    (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
    (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
    ha1 ha2 (sub_one_lt _) (lt_add_one _) (show (0 : ℝ) < 1 / 100 by norm_num)
  refine ⟨min r₁ (1 / 100), lt_min hr₁ (by norm_num), fun D hD hr hR h ↦ ?_⟩
  obtain ⟨f, α, β, hα, hf, ht, hreg, htwo, hsad, hzone⟩ := key D hD
    (hr.trans_le (min_le_left _ _))
    ((one_div_le_one_div_of_le (lt_min hr₁ (by norm_num)) (min_le_left _ _)).trans_lt hR) _ _ h
    (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three])
  have hrad : D.radius < 1 / 100 := hr.trans_le (min_le_right _ _)
  refine ⟨f, _, ⟨hf, ht, hreg, htwo, hsad⟩, fun x a ha₀ ha₁ he ↦ ?_⟩
  have hneg : a + 20 ≠ 0 ∧ a ≠ 0 ∧ a - 1 ≠ 0 :=
    ⟨by linarith [D.radius_pos], by linarith [D.radius_pos], by linarith [D.radius_pos]⟩
  show f x ≤ α * Real.log 20 + β
  rcases hzone x with h | ⟨e, hz, h⟩
  · rw [h, ← he, (logSum_frobenius_real 1 hneg).2]
    gcongr
    all_goals rw [abs_of_pos (by linarith [D.radius_pos] : 0 < a + 20),
      abs_of_neg (by linarith [D.radius_pos] : a < 0),
      abs_of_neg (by linarith [D.radius_pos] : a - 1 < 0), pow_one]
    · exact div_pos (mul_pos (by linarith [D.radius_pos]) (by linarith [D.radius_pos]))
        (by linarith [D.radius_pos])
    · rw [div_le_iff₀ (by linarith [D.radius_pos])]
      nlinarith [sq_nonneg a]
  · have hlo : α * (logSum frobeniusCentre ![1, (1 : ℕ), -1] (1 - √21 : ℝ) - 1) + β ≤
        α * Real.log 20 + β := by gcongr; linarith
    rcases e with _ | i
    · rw [← he, Option.elim, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith [D.radius_pos] : a < 0)] at hz
      linarith [D.radius_pos]
    · rcases h with ⟨-, h⟩ | ⟨hneg', -⟩
      · exact h.le.trans hlo
      · fin_cases i
        · norm_num at hneg'
        · norm_num at hneg'
        · simp [frobeniusCentre] at hz
          rw [← he, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs] at hz
          linarith [neg_le_abs (a - 1), D.radius_pos]

/-- The function with the hole at `-20` alone outside the circle of radius `10` below its regular
level. -/
theorem exists_frobenius_split :
    ∃ r₀ > 0, ∀ D : HoledDisc 3, D.centre = frobeniusCentre → D.radius < r₀ → 1 / r₀ < D.outer →
      ∀ h : Function.Bijective (Sum.elim ![some 0, some 1] ![some 2, none]),
        ∃ (f : (D.bordism ![some 0, some 1] ![some 2, none] h).carrier → ℝ) (t : ℝ),
          (IsAdaptedMorseFunction (collarModel 1) f
              (D.bordism ![some 0, some 1] ![some 2, none] h).inBoundary
              (D.bordism ![some 0, some 1] ![some 2, none] h).outBoundary ∧
            t ∈ Ioo (0 : ℝ) 1 ∧ (∀ x, IsCriticalPoint (collarModel 1) f x → f x ≠ t) ∧
            (∃ x₁ x₂, {x | IsCriticalPoint (collarModel 1) f x} = {x₁, x₂} ∧
              f x₁ < t ∧ t < f x₂) ∧
            ∀ x, IsCriticalPoint (collarModel 1) f x → ¬IsLocalMax f x ∧ ¬IsLocalMin f x) ∧
          ∀ x, ‖(D.domain (HoledDisc.boundary ![some 0, some 1] ![some 2, none] h)).val x‖ = 10 →
            t < f x := by
  have hs56 : √56 ^ 2 = (56 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs56' : ((√56 : ℝ) : ℂ) ^ 2 = 56 := by rw [← Complex.ofReal_pow, hs56]; norm_num
  have l56 : (7.48 : ℝ) < √56 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have u56 : √56 < 7.49 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hw₂ : ∀ i, ![(1 : ℝ), (3 : ℕ), -1] i ≠ 0 := by intro i; fin_cases i <;> norm_num
  obtain ⟨b1r, b1v⟩ := logSum_frobenius_real 3 (x := -6 + √56)
    ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨b2r, b2v⟩ := logSum_frobenius_real 3 (x := -6 - √56)
    ⟨by linarith, by linarith, by linarith⟩
  have hb1 : logSum frobeniusCentre ![1, (3 : ℕ), -1] (-6 + √56 : ℝ) < Real.log 600 := by
    rw [b1v, abs_of_pos (by linarith : 0 < -6 + √56 + 20), abs_of_pos (by linarith : 0 < -6 + √56),
      abs_of_pos (by linarith : 0 < -6 + √56 - 1)]
    refine Real.log_lt_log (div_pos (mul_pos (by linarith) (pow_pos (by linarith) _))
      (by linarith)) ?_
    rw [div_lt_iff₀ (by linarith)]
    calc (-6 + √56 + 20) * (-6 + √56) ^ 3 ≤ 21.49 * 1.49 ^ 3 :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) 3)
            (pow_nonneg (by linarith) 3) (by norm_num)
      _ < 600 * 0.48 := by norm_num
      _ ≤ _ := by linarith
  have hb2 : Real.log 600 < logSum frobeniusCentre ![1, (3 : ℕ), -1] (-6 - √56 : ℝ) := by
    rw [b2v, abs_of_pos (by linarith : 0 < -6 - √56 + 20), abs_of_neg (by linarith : -6 - √56 < 0),
      abs_of_neg (by linarith : -6 - √56 - 1 < 0)]
    refine Real.log_lt_log (by norm_num) ?_
    rw [lt_div_iff₀ (by linarith)]
    calc 600 * -(-6 - √56 - 1) ≤ 600 * 14.49 := by linarith
      _ < 6.5 * 13.48 ^ 3 := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) 3)
          (by norm_num) (by linarith)
  obtain ⟨r₁, hr₁, key⟩ := exists_saddle_function (p := 2) (q := 2) injective_frobeniusCentre hw₂
    (by norm_num [Fin.sum_univ_succ])
    (N := fun z ↦ 3 * (z ^ 2 + 12 * z - 20)) (N' := fun z ↦ 3 * (2 * z + 12))
    (Q := fun z ↦ (z + 20) * z * (z - 1))
    (fun z hz ↦ by
      obtain ⟨h₀, h₁, h₂⟩ := notMem_range_frobeniusCentre.1 hz
      simp only [logSumSlope, frobeniusCentre, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_zero,
        sub_neg_eq_add]
      push_cast
      field_simp
      ring)
    (fun z hz ↦ by
      obtain ⟨h₀, h₁, h₂⟩ := notMem_range_frobeniusCentre.1 hz
      exact mul_ne_zero (mul_ne_zero h₀ h₁) h₂)
    (by fun_prop)
    (fun z ↦ (((((hasDerivAt_id z).pow 2).add ((hasDerivAt_id z).const_mul 12)).sub_const
      20).const_mul 3).congr_deriv (by simp))
    (z₁ := ((-6 + √56 : ℝ) : ℂ)) (z₂ := ((-6 - √56 : ℝ) : ℂ))
    (fun z ↦ by
      rw [show z ^ 2 + 12 * z - 20 = (z - (-6 + √56 : ℝ)) * (z - (-6 - √56 : ℝ)) by
        push_cast; linear_combination hs56']
      simp [sub_eq_zero])
    b1r b2r
    (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
    (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
    hb1 hb2 (sub_one_lt _) (lt_add_one _) (show (0 : ℝ) < 1 / 100 by norm_num)
  refine ⟨r₁, hr₁, fun D hD hr hR h ↦ ?_⟩
  obtain ⟨f, α, β, hα, hf, ht, hreg, htwo, hsad, hzone⟩ := key D hD hr hR _ _ h
    (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three])
  set Ω := D.domain (HoledDisc.boundary ![some 0, some 1] ![some 2, none] h)
  refine ⟨f, _, ⟨hf, ht, hreg, htwo, hsad⟩, fun x he ↦ ?_⟩
  have hz₀ : 10 ≤ ‖Ω.val x + 20‖ := by
    have := norm_sub_norm_le (20 : ℂ) (-Ω.val x)
    rw [sub_neg_eq_add, add_comm, norm_neg, he] at this
    norm_num at this
    linarith
  have hz₂ : ‖Ω.val x - 1‖ ≤ 11 ∧ 9 ≤ ‖Ω.val x - 1‖ := by
    have h₁ := norm_sub_le (Ω.val x) 1
    have h₂ := norm_sub_norm_le (Ω.val x) 1
    rw [norm_one, he] at h₁ h₂
    constructor <;> linarith
  rcases hzone x with h | ⟨e, hz, h⟩
  · have hrange : Ω.val x ∉ range frobeniusCentre := notMem_range_frobeniusCentre.2
      ⟨norm_pos_iff.1 (by linarith), norm_pos_iff.1 (by linarith), norm_pos_iff.1 (by linarith)⟩
    rw [h, logSum_frobenius 3 hrange, he]
    have hlt : Real.log 600 < Real.log (‖Ω.val x + 20‖ * 10 ^ 3 / ‖Ω.val x - 1‖) := by
      refine Real.log_lt_log (by norm_num) ?_
      rw [lt_div_iff₀ (by linarith)]
      linarith
    gcongr
  · rcases e with _ | i
    · rw [Option.elim, he] at hz
      linarith
    · fin_cases i <;> simp [frobeniusCentre] at hz <;> linarith

/-- There is a four-holed sphere with two functions, each with two saddles on either side of a
regular value: for the first a preconnected set below that value meets both incoming circles, for
the second a set closed and open below that value contains the first incoming circle and avoids
the second. -/
theorem exists_frobenius_functions :
    ∃ (W : Bordism (circlePower 2).manifold (circlePower 2).manifold)
      (f₁ f₂ : W.carrier → ℝ) (t₁ t₂ : ℝ) (S K : Set W.carrier),
      (IsAdaptedMorseFunction (collarModel 1) f₁ W.inBoundary W.outBoundary ∧
        t₁ ∈ Ioo (0 : ℝ) 1 ∧ (∀ x, IsCriticalPoint (collarModel 1) f₁ x → f₁ x ≠ t₁) ∧
        (∃ x₁ x₂, {x | IsCriticalPoint (collarModel 1) f₁ x} = {x₁, x₂} ∧
          f₁ x₁ < t₁ ∧ t₁ < f₁ x₂) ∧
        ∀ x, IsCriticalPoint (collarModel 1) f₁ x → ¬IsLocalMax f₁ x ∧ ¬IsLocalMin f₁ x) ∧
      (IsAdaptedMorseFunction (collarModel 1) f₂ W.inBoundary W.outBoundary ∧
        t₂ ∈ Ioo (0 : ℝ) 1 ∧ (∀ x, IsCriticalPoint (collarModel 1) f₂ x → f₂ x ≠ t₂) ∧
        (∃ x₁ x₂, {x | IsCriticalPoint (collarModel 1) f₂ x} = {x₁, x₂} ∧
          f₂ x₁ < t₂ ∧ t₂ < f₂ x₂) ∧
        ∀ x, IsCriticalPoint (collarModel 1) f₂ x → ¬IsLocalMax f₂ x ∧ ¬IsLocalMin f₂ x) ∧
      (IsPreconnected S ∧ S ⊆ {x | f₁ x ≤ t₁} ∧
        ∀ i, ∃ u, W.inCollar (circlePowerIncl 2 i u, 0) ∈ S) ∧
      IsClosed K ∧ (∃ U, IsOpen U ∧ K = {x | f₂ x ≤ t₂} ∩ U) ∧
      ∀ u, W.inCollar (circlePowerIncl 2 0 u, 0) ∈ K ∧
        W.inCollar (circlePowerIncl 2 1 u, 0) ∉ K := by
  obtain ⟨r₁, hr₁, key₁⟩ := exists_frobenius_join
  obtain ⟨r₂, hr₂, key₂⟩ := exists_frobenius_split
  set r := min (min r₁ r₂) (1 / 100)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (by norm_num)
  have hrr₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrr₂ : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨D, hD, hDr, hDR⟩ := exists_holedDisc injective_frobeniusCentre hr
  have hrad : D.radius < 1 / 100 := hDr.trans_le (min_le_right _ _)
  have hout : 40 ≤ D.outer := by
    have := D.inside 0
    simp [hD, frobeniusCentre] at this
    linarith [D.radius_pos]
  have hbij : Function.Bijective
      (Sum.elim (![some 0, some 1] : Fin 2 → Option (Fin 3)) ![some 2, none]) := by decide
  obtain ⟨f₁, t₁, h₁, hseg⟩ := key₁ D hD (hDr.trans_le hrr₁)
    ((one_div_le_one_div_of_le hr hrr₁).trans_lt hDR) hbij
  obtain ⟨f₂, t₂, h₂, hcirc⟩ := key₂ D hD (hDr.trans_le hrr₂)
    ((one_div_le_one_div_of_le hr hrr₂).trans_lt hDR) hbij
  set c : Fin 2 → Option (Fin 3) := ![some 0, some 1]
  set d : Fin 2 → Option (Fin 3) := ![some 2, none]
  set Ω := D.domain (HoledDisc.boundary c d hbij)
  have hin : ∀ i u, Ω.val ((D.bordism c d hbij).inCollar (circlePowerIncl 2 i u, 0)) =
      D.endCollar (c i) (HoledDisc.turn (HoledDisc.runs (c i) true) u, 0) := fun i u ↦ by
    rw [D.val_inCollar, halfLineCoord_eq_zero.2 rfl]
  have hsome : ∀ (i : Fin 3) u, D.endCollar (some i) (u, 0) =
      D.centre i + (D.radius : ℂ) * u := fun i u ↦ by
    simp [HoledDisc.endCollar, polarCollar, collarProfile_zero, Real.exp_log D.radius_pos]
  set T := Complex.ofReal '' Icc (-20 + D.radius) (-D.radius)
  have hS : IsPreconnected (Ω.val ⁻¹' T) := by
    refine Ω.isEmbedding_val.isInducing.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset]
    · exact isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
    · rintro _ ⟨x, ⟨hx₀, hx₁⟩, rfl⟩
      have hmem : (x : ℂ) ∈ D.carrier := by
        refine ⟨fun i ↦ ?_, ?_⟩
        · have hcases : D.centre i = ((-20 : ℝ) : ℂ) ∨ D.centre i = ((0 : ℝ) : ℂ) ∨
              D.centre i = ((1 : ℝ) : ℂ) := by
            fin_cases i <;> simp [hD, frobeniusCentre]
          rcases hcases with e | e | e <;>
            rw [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          · linarith [le_abs_self (x - -20)]
          · linarith [neg_le_abs (x - 0)]
          · linarith [neg_le_abs (x - 1), D.radius_pos]
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith [D.radius_pos]
      exact ⟨⟨x, hmem⟩, rfl⟩
  refine ⟨_, f₁, f₂, _, _, Ω.val ⁻¹' T,
    {x | f₂ x ≤ t₂ ∧ 10 ≤ ‖Ω.val x‖},
    h₁, h₂, ⟨hS, ?_, ?_⟩, ?_,
    ⟨{x | 10 < ‖Ω.val x‖}, isOpen_lt continuous_const (continuous_norm.comp Ω.continuous_val), ?_⟩,
    fun u ↦ ⟨⟨?_, ?_⟩, fun h ↦ ?_⟩⟩
  · rintro x ⟨a, ⟨ha₀, ha₁⟩, he⟩
    exact hseg x a ha₀ ha₁ he
  · intro i
    fin_cases i
    · refine ⟨1, ?_⟩
      show Ω.val _ ∈ T
      rw [hin]
      refine ⟨-20 + D.radius, ⟨le_rfl, by linarith⟩, ?_⟩
      simp [c, hsome, hD, frobeniusCentre, HoledDisc.runs, HoledDisc.turn]
    · refine ⟨-1, ?_⟩
      show Ω.val _ ∈ T
      rw [hin]
      refine ⟨-D.radius, ⟨by linarith, le_rfl⟩, ?_⟩
      simp [c, hsome, hD, frobeniusCentre, HoledDisc.runs, HoledDisc.turn]
  · exact (isClosed_le h₂.1.isMorse.1.continuous continuous_const).inter
      (isClosed_le continuous_const (continuous_norm.comp Ω.continuous_val))
  · ext x
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.lt_of_ne fun he ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, le_of_lt h2⟩⟩
    exact (hcirc x he.symm).not_ge h1
  · exact (h₂.1.preimage_zero.ge ⟨circlePowerIncl 2 0 u, rfl⟩).le.trans h₂.2.1.1.le
  · rw [hin]
    simp only [c, Matrix.cons_val_zero, hsome, hD, frobeniusCentre, HoledDisc.runs, HoledDisc.turn]
    have := norm_sub_norm_le (-20 : ℂ) (-((D.radius : ℂ) * u))
    rw [sub_neg_eq_add, norm_neg, norm_neg, norm_mul, Complex.norm_real, Circle.norm_coe,
      Real.norm_of_nonneg D.radius_pos.le] at this
    norm_num at this ⊢
    linarith
  · have h2 := h.2
    rw [hin] at h2
    simp [c, hsome, hD, frobeniusCentre, HoledDisc.runs, HoledDisc.turn,
      abs_of_pos D.radius_pos] at h2
    rw [Circle.norm_coe, mul_one] at h2
    linarith

end Canon.TQFT

/-
The rate of the double sum of the knot 6₁ as a sum of Rogers values.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SixOne.Volume
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Rogers
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Dilogarithm.Classical

/-!
# The rate for the knot `6₁` as a sum of Rogers values

Modulo `π²`, `2π i` times the rate `V + π i/8` is the signed sum of the Rogers values of the
flattenings `(1 - r; 0, 0)`, `(1 - u r; -1, 0)`, `(1 - 1/u; -1, 0)` and `(r; 0, 1)` of the four
tetrahedra, the last counted negatively; `u` is the shape at the saddle and `r = 1 + u⁻²`.  The
reflection and inversion formulas bring the seven dilogarithms to the five of one lifted
five-term configuration.

## Main results

* `VolumeConjecture.Expansion.SixOne.exists_two_pi_I_mul_rate`
-/

noncomputable section

open Complex
open scoped Real

open Canon.SixOne (IsSaddle potential saddleShape ratio argTerm)
open Canon.FiveTwo (logTerm)

namespace VolumeConjecture.Expansion.SixOne

/-- A logarithm of imaginary part in `(-π, π]` is the principal one. -/
theorem log_eq_of_exp_eq {ℓ w : ℂ} (h : exp ℓ = w) (h₁ : -π < ℓ.im) (h₂ : ℓ.im ≤ π) :
    log w = ℓ := by
  rw [← h, log_exp h₁ h₂]

/-- The inversion formula of the dilogarithm at `exp ℓ`, for a logarithm `ℓ` of imaginary part in
`(0, 2π)`. -/
theorem dilog_exp_add_dilog_exp_neg {ℓ : ℂ} (h₁ : 0 < ℓ.im) (h₂ : ℓ.im < 2 * π) :
    dilog (exp ℓ) + dilog (exp (-ℓ)) = -(ℓ - π * I) ^ 2 / 2 - (π : ℂ) ^ 2 / 6 := by
  have hπ := Real.pi_pos
  set t := ℓ / (2 * π * I) with ht
  have hne : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero]
  have hre : t.re = ℓ.im / (2 * π) := by
    simp [ht, div_re, normSq]
    field_simp
  have h0 : 0 < t.re := by rw [hre]; positivity
  have h1 : t.re < 1 := by rw [hre, div_lt_one (by positivity)]; exact h₂
  have e : 2 * π * I * t = ℓ := by rw [ht]; field_simp
  have e' : exp (2 * π * I * (1 - t)) = exp (-ℓ) := by
    rw [mul_sub, mul_one, e, exp_sub, exp_two_pi_mul_I, one_div, exp_neg]
  rw [← e', ← e, ← two_pi_I_mul_dilog h0 h1,
    ← two_pi_I_mul_dilog (by simp; linarith) (by simp; linarith), e]
  have hd := dilog_add_dilog_one_sub h0 h1
  rw [← e]
  linear_combination (2 * π * I) * hd + ((π : ℂ) ^ 2 * (1 / 6)) * I_sq

/-- Five points of the curve `exp a + exp b = 1` in a lifted five-term configuration, all the `b`
being principal, satisfy the five-term identity of the dilogarithm modulo `π²`. -/
theorem exists_sum_dilog_fiveTerm {a b : Fin 5 → ℂ} (hab : ∀ i, exp (a i) + exp (b i) = 1)
    (hb : ∀ i, log (exp (b i)) = b i) (hne : exp (a 0) ≠ exp (a 1))
    (h2 : a 2 = a 1 - a 0) (h3 : a 3 = a 1 - a 0 + b 0 - b 1) (h4 : a 4 = b 0 - b 1)
    (k3 : b 3 = b 2 - b 1) (k4 : b 4 = b 2 - b 1 + a 0) :
    ∃ k : ℤ, ∑ i : Fin 5, (-1) ^ (i : ℕ) * (dilog (exp (a i)) + a i * b i / 2 - (π : ℂ) ^ 2 / 6) =
      k * (π : ℂ) ^ 2 := by
  have hB : ∀ i, exp (b i) = 1 - exp (a i) := fun i => by linear_combination hab i
  have hX : ∀ i, exp (a i) ≠ 1 := fun i h => exp_ne_zero (b i) (by rw [hB, h, sub_self])
  let w : Fin 5 → ExtendedBloch.Cover := fun i => ⟨(a i, b i), hab i⟩
  have hw : ExtendedBloch.IsLiftedFiveTerm w := by
    refine ⟨⟨exp (a 0), exp (a 1), exp_ne_zero _, hX 0, exp_ne_zero _, hX 1, hne, fun i => ?_⟩,
      h2, h3, h4, k3, k4⟩
    have u0 : exp (a 0) - 1 ≠ 0 := sub_ne_zero.2 (hX 0)
    have u1 : exp (a 1) - 1 ≠ 0 := sub_ne_zero.2 (hX 1)
    have u1' : 1 - exp (a 1) ≠ 0 := sub_ne_zero.2 (hX 1).symm
    fin_cases i <;> simp only [w, ExtendedBloch.Cover.proj, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · rw [h2, exp_sub]
    · have e : ∀ t : ℂ, t ≠ 0 → 1 - t⁻¹ = (t - 1) / t := fun t ht => by field_simp
      rw [h3, exp_sub, exp_add, exp_sub, hB, hB, e _ (exp_ne_zero _), e _ (exp_ne_zero _)]
      field_simp
      ring
    · rw [h4, exp_sub, hB, hB]
  have hv : ∀ i, ExtendedBloch.modPiSq (ExtendedBloch.regulator (w i)) =
      ((dilog (exp (a i)) + a i * b i / 2 - (π : ℂ) ^ 2 / 6 : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2)) := fun i => by
    show ((dilog (exp (a i)) + a i * log (1 - exp (a i)) - a i * b i / 2 - (π : ℂ) ^ 2 / 6 : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2)) = _
    rw [← hB, hb]
    congr 1
    ring
  have h := sum_regulator_fiveTerm hw
  simp only [hv, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sum] at h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h)
  exact ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩

/-- The real bounds on the arguments at a saddle. -/
theorem argTerm_bounds {x₀ y₀ : ℂ} (hs : IsSaddle x₀ y₀) :
    (logTerm y₀).im ∈ Set.Icc 0 (π * (372 / 10000)) ∧
      (logTerm (x₀ - y₀)).im - (logTerm y₀).im = 2 * π * (x₀.re - 1) ∧
      (logTerm (1 - x₀)).im = (logTerm x₀).im - 2 * π * (x₀.re - 1 / 2) ∧
      3 * (logTerm x₀).im =
        2 * π * y₀.re + (logTerm (x₀ - y₀)).im + 2 * π * (x₀.re - 1 / 2) := by
  obtain ⟨hX, hY, hZ⟩ := hs.mem_strips
  obtain ⟨b1, b2⟩ := hs.re_snd
  have e : ∀ t : ℂ, (logTerm t).im = argTerm t.re t.im := fun t => by
    rw [argTerm, re_add_im]
  have hy := Canon.SixOne.argTerm_mem_of_nonneg hY.1 hY.2 (le_trans (by norm_num) hs.im_snd.1)
  rw [← e, min_eq_left (by linarith), max_eq_right (by linarith), mul_zero] at hy
  have hone := Canon.SixOne.argTerm_one_sub hX.1 hX.2 x₀.im
  have hx : (logTerm (1 - x₀)).im = (logTerm x₀).im - 2 * π * (x₀.re - 1 / 2) := by
    rw [e, e, ← hone]
    simp
  have f1 := congrArg im hs.fst
  have f2 := congrArg im hs.snd
  simp [Canon.SixOne.potentialFst, Canon.SixOne.potentialSnd] at f1 f2
  exact ⟨⟨hy.1, hy.2.trans (by nlinarith [Real.pi_pos])⟩, by linarith, hx, by linarith⟩

/-- A logarithm of a dilogarithm argument is principal. -/
theorem log_exp_logTerm (t : ℂ) : log (exp (logTerm t)) = logTerm t :=
  log_exp (neg_pi_lt_log_im _) (log_im_le_pi _)

/-- The exponential of the logarithm of a dilogarithm argument. -/
theorem exp_logTerm {t : ℂ} (ht : t ∈ Canon.FiveTwo.strip) :
    exp (logTerm t) = 1 - exp (2 * π * I * t) :=
  exp_log (slitPlane_ne_zero (Canon.QuantumDilog.one_sub_exp_mem_slitPlane _ ht.1 ht.2))

/-- The exponential is periodic under the shift of its argument by one. -/
theorem exp_two_pi_I_mul_sub_one (t : ℂ) : exp (2 * π * I * (t - 1)) = exp (2 * π * I * t) := by
  rw [mul_sub, mul_one, exp_sub, exp_two_pi_mul_I, div_one]

/-- The Rogers value of a flattening at given principal logarithms of `z` and `1 - z`. -/
theorem rogersTerm_eq {F : FlattenedBloch.Flattening} {ℓ ℓ' : ℂ} (h : exp ℓ = F.z.1)
    (h' : exp ℓ' = 1 - F.z.1) (h₁ : -π < ℓ.im) (h₂ : ℓ.im ≤ π) (h₁' : -π < ℓ'.im)
    (h₂' : ℓ'.im ≤ π) :
    rogersTerm F = dilog (exp ℓ) + ℓ * ℓ' / 2 + π * I / 2 * (F.p * ℓ' + F.q * ℓ) -
      (π : ℂ) ^ 2 / 6 := by
  rw [rogersTerm, log_eq_of_exp_eq h h₁ h₂, log_eq_of_exp_eq h' h₁' h₂', h]

/-- The reflection formula at two logarithms off the cut with exponentials summing to `1`. -/
theorem dilog_exp_add_dilog_exp {c d : ℂ} (h : exp c + exp d = 1) (hc₁ : -π < c.im)
    (hc₂ : c.im < π) (hd₁ : -π < d.im) (hd₂ : d.im < π) :
    dilog (exp c) + dilog (exp d) = (π : ℂ) ^ 2 / 6 - c * d := by
  have hsl : ∀ {t : ℂ}, -π < t.im → t.im < π → exp t ∈ slitPlane := fun h₁ h₂ =>
    mem_slitPlane_iff_arg.2 ⟨by rw [← log_im, log_exp h₁ h₂.le]; exact h₂.ne, exp_ne_zero _⟩
  have e : 1 - exp c = exp d := by linear_combination -h
  have hr := RogersSheets.principal_add_principal_one_sub (hsl hc₁ hc₂) (e ▸ hsl hd₁ hd₂)
  simp only [RogersSheets.principal, e, log_exp hc₁ hc₂.le, log_exp hd₁ hd₂.le,
    (by linear_combination -h : 1 - exp d = exp c)] at hr
  linear_combination hr

/-- At a saddle `log (1 - 1/r)` differs from `log (1 - r)` by `-(2π i (x₀ - 1) + π i)`. -/
theorem logTerm_one_sub {x₀ y₀ : ℂ} (hs : IsSaddle x₀ y₀) :
    logTerm (1 - x₀) = logTerm x₀ - 2 * π * I * (x₀ - 1) - π * I := by
  obtain ⟨hX, -, -⟩ := hs.mem_strips
  have he : exp (logTerm x₀ - 2 * π * I * (x₀ - 1) - π * I) = exp (logTerm (1 - x₀)) := by
    rw [exp_sub, exp_sub, exp_pi_mul_I, exp_two_pi_I_mul_sub_one, exp_logTerm hX,
      exp_logTerm (Canon.FiveTwo.one_sub_mem_strip hX), mul_sub, mul_one, exp_sub,
      exp_two_pi_mul_I]
    field_simp
    ring
  have him : (logTerm x₀ - 2 * π * I * (x₀ - 1) - π * I).im = (logTerm (1 - x₀)).im := by
    rw [(argTerm_bounds hs).2.2.1]; simp; ring
  rw [← log_exp_logTerm (1 - x₀), ← he,
    log_exp (him ▸ neg_pi_lt_log_im _) (him ▸ log_im_le_pi _)]

/-- **The rate as a sum of Rogers values**, modulo `π²`. -/
theorem exists_two_pi_I_mul_rate {x₀ y₀ : ℂ} (hs : IsSaddle x₀ y₀)
    {F : Fin 4 → FlattenedBloch.Flattening}
    (hz : ∀ i, (F i).z.1 = ![1 - ratio (saddleShape x₀ y₀),
      1 - saddleShape x₀ y₀ * ratio (saddleShape x₀ y₀), 1 - (saddleShape x₀ y₀)⁻¹,
      ratio (saddleShape x₀ y₀)] i)
    (hp : ∀ i, (F i).p = ![0, -1, -1, 0] i) (hq : ∀ i, (F i).q = ![0, 0, 0, 1] i) :
    ∃ n : ℤ, 2 * π * I * (potential x₀ y₀ + π * I / 8) =
      rogersTerm (F 0) + rogersTerm (F 1) + rogersTerm (F 2) - rogersTerm (F 3) +
        n * (π : ℂ) ^ 2 := by
  obtain ⟨hX, hY, hZ⟩ := hs.mem_strips
  obtain ⟨x1, x2⟩ := hs.re_fst
  obtain ⟨y1, y2⟩ := hs.re_snd
  have y1' : 1 / 2 < y₀.re := lt_of_le_of_ne y1 (Ne.symm hs.re_snd_ne_half)
  obtain ⟨⟨c1, c2⟩, hb0, -, hb1⟩ := argTerm_bounds hs
  have hbm' := logTerm_one_sub hs
  have hπ := Real.pi_pos
  obtain ⟨-, h2⟩ := hs.exp_equations
  have eb0 : exp (logTerm (x₀ - y₀)) =
      1 - exp (2 * π * I * x₀) / exp (2 * π * I * y₀) := by
    rw [exp_logTerm hZ, mul_sub, exp_sub]
  have ea0 : exp (2 * π * I * (x₀ - y₀)) = exp (2 * π * I * x₀) / exp (2 * π * I * y₀) := by
    rw [mul_sub, exp_sub]
  have eb1 := exp_logTerm hX
  have eb2 := exp_logTerm hY
  have ea1 := exp_two_pi_I_mul_sub_one x₀
  have ea2 := exp_two_pi_I_mul_sub_one y₀
  have hfst : 2 * logTerm x₀ + logTerm (1 - x₀) - logTerm (x₀ - y₀) - 2 * π * I * y₀ = 0 :=
    hs.fst
  have hsnd : -logTerm y₀ + logTerm (x₀ - y₀) - 2 * π * I * (x₀ - 1) = 0 := hs.snd
  have i0 : (2 * π * I * (x₀ - y₀)).im = 2 * π * (x₀.re - y₀.re) := by simp
  have i1 : (2 * π * I * (x₀ - 1)).im = 2 * π * (x₀.re - 1) := by simp
  have i2 : (2 * π * I * (y₀ - 1)).im = 2 * π * (y₀.re - 1) := by simp
  have iL : (2 * π * I : ℂ).im = 2 * π := by simp
  have px1 := mul_le_mul_of_nonneg_left x1 hπ.le
  have px2 := mul_le_mul_of_nonneg_left x2 hπ.le
  have py1 := mul_lt_mul_of_pos_left y1' hπ
  have py2 := mul_le_mul_of_nonneg_left y2 hπ.le
  -- the shapes
  have hu : saddleShape x₀ y₀ = -(exp (2 * π * I * x₀) * exp (2 * π * I * y₀))⁻¹ := rfl
  have hR : ratio (saddleShape x₀ y₀) = exp (2 * π * I * x₀) := hs.quartic.2
  have nb1 := eb1 ▸ exp_ne_zero (logTerm x₀)
  have nb2 := eb2 ▸ exp_ne_zero (logTerm y₀)
  have nb0 := eb0 ▸ exp_ne_zero (logTerm (x₀ - y₀))
  set r := exp (2 * π * I * x₀)
  set z := exp (2 * π * I * y₀)
  have hr0 : r ≠ 0 := exp_ne_zero _
  have hz0 : z ≠ 0 := exp_ne_zero _
  have h2' : z * (1 - r) = r * (1 - z ^ 2) := h2
  have nb0' : z - r ≠ 0 := fun h => nb0 (by field_simp; linear_combination h)
  set a₀ := 2 * π * I * (x₀ - y₀)
  set a₁ := 2 * π * I * (x₀ - 1)
  set a₂ := 2 * π * I * (y₀ - 1)
  set b₀ := logTerm (x₀ - y₀)
  set b₁ := logTerm x₀
  set b₂ := logTerm y₀
  set L : ℂ := 2 * π * I
  have e3 : exp (a₂ + b₀ - b₁) + exp (b₂ - b₁) = 1 := by
    rw [exp_sub, exp_add, exp_sub, ea2, eb0, eb1, eb2]
    field_simp
    ring
  have e4 : exp (b₀ - b₁) + exp (b₂ - b₁ + a₀) = 1 := by
    rw [exp_add, exp_sub, exp_sub, ea0, eb0, eb1, eb2]
    field_simp
    ring
  have hne : exp a₀ ≠ exp a₁ := by
    rw [ea0, ea1]
    intro h
    exact nb2 (by field_simp at h; linear_combination h)
  obtain ⟨k, hk⟩ := exists_sum_dilog_fiveTerm
    (a := ![a₀, a₁, a₂, a₂ + b₀ - b₁, b₀ - b₁]) (b := ![b₀, b₁, b₂, b₂ - b₁, b₂ - b₁ + a₀])
    (fun i => by
      fin_cases i
      · simp [ea0, eb0]
      · simp [ea1, eb1]
      · simp [ea2, eb2]
      · exact e3
      · exact e4)
    (fun i => by
      fin_cases i
      · exact log_exp_logTerm _
      · exact log_exp_logTerm _
      · exact log_exp_logTerm _
      · exact log_exp (by simp; linarith) (by simp; linarith)
      · exact log_exp (by simp [i0]; linarith) (by simp [i0]; linarith))
    hne (by simp [a₀, a₁, a₂]; ring) (by simp [a₀, a₁, a₂]; ring) (by simp) (by simp) (by simp)
  simp only [Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.coe_ofNat_eq_mod, Nat.reduceMod, pow_zero, pow_one, ea0, ea1, ea2] at hk
  -- the four flattenings
  have R0 := rogersTerm_eq (F := F 0) (ℓ := b₁) (ℓ' := a₁) (by simp [hz, hR, eb1])
    (by simp [hz, hR, ea1]) (by linarith) (by linarith) (by rw [i1]; linarith)
    (by rw [i1]; linarith)
  have R1 := rogersTerm_eq (F := F 1) (ℓ := -(b₀ - b₁)) (ℓ' := -a₂ - π * I)
    (by
      simp only [hz, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, hR]
      rw [hu, neg_sub, exp_sub, eb0, eb1]
      field_simp
      linear_combination -h2')
    (by
      simp only [hz, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, hR]
      rw [hu, exp_sub, exp_pi_mul_I, exp_neg, ea2]
      field_simp
      ring)
    (by simp; linarith) (by simp; linarith) (by simp [i2]; linarith) (by simp [i2]; linarith)
  have R2 := rogersTerm_eq (F := F 2) (ℓ := -(b₂ - b₁))
    (ℓ' := a₂ + b₀ - b₁ - (b₂ - b₁) + π * I)
    (by
      simp only [hz, Fin.isValue, Matrix.cons_val, hu, inv_neg, inv_inv]
      rw [neg_sub, exp_sub, eb1, eb2, div_eq_iff nb2]
      linear_combination h2')
    (by
      simp only [hz, Fin.isValue, Matrix.cons_val, hu, inv_neg, inv_inv]
      rw [exp_add, exp_pi_mul_I, exp_sub, exp_sub, exp_sub, exp_add, ea2, eb0, eb1, eb2]
      field_simp
      linear_combination -h2')
    (by simp; linarith) (by simp; linarith) (by simp [i2]; linarith) (by simp [i2]; linarith)
  have R3 := rogersTerm_eq (F := F 3) (ℓ := a₁) (ℓ' := b₁) (by simp [hz, hR, ea1])
    (by simp [hz, hR, eb1]) (by rw [i1]; linarith) (by rw [i1]; linarith) (by linarith)
    (by linarith)
  simp only [hp, hq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_zero, Int.cast_one, Int.cast_neg] at R0 R1 R2 R3
  rw [eb1] at R0
  rw [ea1] at R3
  -- the formulas
  have hrefl := dilog_exp_add_dilog_exp (c := a₁) (d := b₁) (by rw [ea1, eb1]; ring)
    (by rw [i1]; linarith) (by rw [i1]; linarith) (by linarith) (by linarith)
  rw [ea1, eb1] at hrefl
  have hper : exp (a₂ + b₀ - b₁ + L) = exp (a₂ + b₀ - b₁) := exp_periodic _
  have hrefl3 := dilog_exp_add_dilog_exp (c := a₂ + b₀ - b₁ + L) (d := b₂ - b₁)
    (by rw [hper, e3]) (by simp [i2, iL]; linarith) (by simp [i2, iL]; linarith)
    (by simp; linarith) (by simp; linarith)
  rw [hper] at hrefl3
  have hinv1 := dilog_exp_add_dilog_exp_neg (ℓ := -(b₀ - b₁))
    (by simp; linarith) (by simp; linarith)
  have hinv2 := dilog_exp_add_dilog_exp_neg (ℓ := -(b₂ - b₁))
    (by simp; linarith) (by simp; linarith)
  rw [neg_neg] at hinv1 hinv2
  have hd := dilog_add_dilog_one_sub hX.1 hX.2
  have dx := two_pi_I_mul_dilog hX.1 hX.2
  have dy := two_pi_I_mul_dilog hY.1 hY.2
  have dz := two_pi_I_mul_dilog hZ.1 hZ.2
  rw [ea0] at dz
  refine ⟨k, ?_⟩
  rw [R0, R1, R2, R3, potential, dilog_half]
  have s0 : b₀ = b₂ + a₁ := by linear_combination hsnd
  have s1 : b₁ = (L * y₀ + b₂ + 2 * a₁ + π * I) / 3 := by
    linear_combination (1 / 3 : ℂ) * hfst + (1 / 3 : ℂ) * hsnd - (1 / 3 : ℂ) * hbm'
  have hπ2 : (π : ℂ) ^ 2 = -(π * I) ^ 2 := by linear_combination (π : ℂ) ^ 2 * I_sq
  linear_combination (norm := (rw [s0, s1, hπ2]; simp only [L, a₀, a₁, a₂]; ring))
    L * hd - 3 * dx + dy + dz - hrefl - hinv1 - hinv2 + hrefl3 + hk

end VolumeConjecture.Expansion.SixOne

end

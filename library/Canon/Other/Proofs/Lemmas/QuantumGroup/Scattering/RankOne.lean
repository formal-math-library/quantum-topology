import Canon.Other.Proofs.Lemmas.QuantumGroup.Scattering.Series
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The initial wall of a mutable index

Along the multiples of one unit vector the twisted product is the product of power series, and the
scattering series restricts there to the series `G` with `G (q X) = (1 + c X) G`, where `c = v^d`
and `q = c²`. With one mutable index this computes the theta function of the mutated variable.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset PowerSeries

variable {ι : Type*} [Fintype ι] {ex : Finset ι} (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ) (i : ex)

/-- A series restricted to the multiples of the `i`-th unit vector. -/
def axisSeries (f : (ex →₀ ℕ) → RatFunc ℚ) : PowerSeries (RatFunc ℚ) :=
  PowerSeries.mk fun l => f (Finsupp.single i l)

omit [Fintype ι] in
lemma coeff_axisSeries (f : (ex →₀ ℕ) → RatFunc ℚ) (l : ℕ) :
    coeff l (axisSeries i f) = f (Finsupp.single i l) :=
  coeff_mk _ _

lemma seriesPairing_single (l : ℕ) (x : ι → ℤ) :
    seriesPairing B Λ (Finsupp.single i l) x =
        (l : ℤ) * seriesPairing B Λ (Finsupp.single i 1) x := by
  induction l with
  | zero => simp
  | succ l ih => rw [Finsupp.single_add, seriesPairing_add, ih]; push_cast; ring

lemma seriesPairing_single_exponent (hΛ : ∀ i j, Λ i j = -Λ j i) (l p : ℕ) :
    seriesPairing B Λ (Finsupp.single i l) (seriesExponent B (Finsupp.single i p)) = 0 := by
  have h1 : seriesExponent B (Finsupp.single i p) =
      (p : ℤ) • seriesExponent B (Finsupp.single i 1) := by
    induction p with
    | zero => simp
    | succ p ih => rw [Finsupp.single_add, seriesExponent_add, ih]; push_cast; rw [add_smul,
          one_smul]
  have h2 : seriesPairing B Λ (Finsupp.single i 1) (seriesExponent B (Finsupp.single i p)) = 0 := by
    rw [h1, seriesPairing, smul_dotProduct, ← seriesPairing, seriesPairing_self B Λ hΛ, smul_zero]
  rw [seriesPairing_single, h2, mul_zero]

lemma axisSeries_mul (hΛ : ∀ i j, Λ i j = -Λ j i) (f g : (ex →₀ ℕ) → RatFunc ℚ) :
    axisSeries i (seriesMul B Λ f g) = axisSeries i f * axisSeries i g := by
  classical
  ext l
  rw [coeff_axisSeries, PowerSeries.coeff_mul, seriesMul, Finsupp.antidiagonal_single,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [coeff_axisSeries, seriesPairing_single_exponent B Λ i hΛ]

omit [Fintype ι] in
lemma axisSeries_one : axisSeries i (seriesOne (ex := ex)) = 1 := by
  classical
  ext l
  simp [coeff_axisSeries, seriesOne, PowerSeries.coeff_one]

lemma axisSeries_pow (hΛ : ∀ i j, Λ i j = -Λ j i) (f : (ex →₀ ℕ) → RatFunc ℚ) (k : ℕ) :
    axisSeries i (seriesPow B Λ f k) = axisSeries i f ^ k := by
  induction k with
  | zero => exact (axisSeries_one i).trans (pow_zero _).symm
  | succ k ih => rw [seriesPow, axisSeries_mul B Λ i hΛ, ih, pow_succ]

omit [Fintype ι] in
lemma axisSeries_sub (f g : (ex →₀ ℕ) → RatFunc ℚ) :
    axisSeries i (f - g) = axisSeries i f - axisSeries i g := by
  ext l; simp [coeff_axisSeries]

omit [Fintype ι] in
/-- A series without terms at the positive multiples of the unit vector restricts to one. -/
lemma axisSeries_eq_one {f : (ex →₀ ℕ) → RatFunc ℚ} (h0 : f 0 = 1)
    (h : ∀ l, l ≠ 0 → f (Finsupp.single i l) = 0) : axisSeries i f = 1 := by
  ext l
  rcases eq_or_ne l 0 with rfl | hl
  · simp [coeff_axisSeries, h0]
  · simp [coeff_axisSeries, h l hl, hl, PowerSeries.coeff_one]

/-- The `j`-th compatibility coefficient. -/
abbrev compatCoeff : ℤ := (Λ * B) i i

/-- The derivative of the logarithm of the initial wall. -/
def wallSlope : PowerSeries (RatFunc ℚ) :=
  PowerSeries.mk fun l => incomingLog B Λ (Finsupp.single i (l + 1)) * ((l : RatFunc ℚ) + 1)

/-- The truncated logarithm of `1 + F`. -/
def truncatedLog (F : PowerSeries (RatFunc ℚ)) (N : ℕ) : PowerSeries (RatFunc ℚ) :=
  ∑ k ∈ Finset.Icc 1 N, PowerSeries.C ((-1) ^ (k + 1) / (k : RatFunc ℚ)) * F ^ k

lemma one_add_mul_derivative_truncatedLog (F : PowerSeries (RatFunc ℚ)) (N : ℕ) :
    (1 + F) * d⁄dX (RatFunc ℚ) (truncatedLog F N) =
      d⁄dX (RatFunc ℚ) F * (1 - (-F) ^ N) := by
  induction N with
  | zero => simp [truncatedLog]
  | succ N ih =>
    have hN : ((N : RatFunc ℚ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have e : truncatedLog F (N + 1) =
        truncatedLog F N + PowerSeries.C ((-1) ^ N / ((N : RatFunc ℚ) + 1)) * F ^ (N + 1) := by
      rw [truncatedLog, truncatedLog, Finset.sum_Icc_succ_top (by omega),
        show ((-1 : RatFunc ℚ)) ^ (N + 1 + 1) = (-1) ^ N by ring, Nat.cast_succ]
    rw [e, map_add, mul_add, ih, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
      Derivation.leibniz_pow, Nat.add_sub_cancel]
    have h2 : PowerSeries.C ((-1 : RatFunc ℚ) ^ N / ((N : RatFunc ℚ) + 1)) *
        ((N + 1 : ℕ) : PowerSeries (RatFunc ℚ)) = (-1) ^ N := by
      rw [← map_natCast (PowerSeries.C (R := RatFunc ℚ)), ← map_mul]
      push_cast
      rw [div_mul_cancel₀ _ hN]
      simp
    simp only [smul_eq_mul, nsmul_eq_mul]
    linear_combination (norm := ring_nf)
      ((1 + F) * F ^ N * d⁄dX (RatFunc ℚ) F) * h2

lemma coeff_pow_eq_zero {F : PowerSeries (RatFunc ℚ)} (hF : constantCoeff F = 0) {k l : ℕ}
    (h : l < k) : coeff l (F ^ k) = 0 :=
  X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 hF) k) l h

/-- A series whose logarithm has the derivative `D` solves `G' = G D`. -/
lemma derivative_eq_mul {G D : PowerSeries (RatFunc ℚ)} (h0 : constantCoeff G = 1)
    (h : ∀ l : ℕ, ((l : RatFunc ℚ) + 1) *
      coeff (l + 1) (truncatedLog (G - 1) (l + 1)) = coeff l D) :
    d⁄dX (RatFunc ℚ) G = G * D := by
  set F := G - 1 with hFdef
  have hF : constantCoeff F = 0 := by simp [hFdef, h0]
  have hG : G = 1 + F := by simp [hFdef]
  have stable : ∀ j l, j < l →
      coeff (j + 1) (truncatedLog F l) = coeff (j + 1) (truncatedLog F (j + 1)) := fun j l hl => by
    rw [truncatedLog, truncatedLog, map_sum, map_sum]
    refine (Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hl) fun k hk hk' => ?_).symm
    simp only [Finset.mem_Icc, not_and, not_le] at hk hk'
    rw [PowerSeries.coeff_C_mul, coeff_pow_eq_zero hF (hk' hk.1), mul_zero]
  ext l
  have hL : ∀ p ∈ antidiagonal l, coeff p.1 G * coeff p.2 D =
      coeff p.1 G * coeff p.2 (d⁄dX (RatFunc ℚ) (truncatedLog F (l + 1))) := fun p hp => by
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_derivative, stable p.2 (l + 1) (by omega), ← h p.2]
    ring
  rw [PowerSeries.coeff_mul, Finset.sum_congr rfl hL, ← PowerSeries.coeff_mul, hG,
    one_add_mul_derivative_truncatedLog, mul_sub, mul_one, map_sub, map_add,
    Derivation.map_one_eq_zero, zero_add]
  have hlow : coeff l (d⁄dX (RatFunc ℚ) F * (-F) ^ (l + 1)) = 0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_pow_eq_zero (by simp [hF]) (by omega : p.2 < l + 1), mul_zero]
  rw [hlow, sub_zero]

/-- A linear differential equation determines a series from its constant term. -/
lemma eq_of_derivative_eq_mul {Y Z E : PowerSeries (RatFunc ℚ)}
    (h0 : constantCoeff Y = constantCoeff Z) (hY : d⁄dX (RatFunc ℚ) Y = Y * E)
    (hZ : d⁄dX (RatFunc ℚ) Z = Z * E) : Y = Z := by
  ext l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rcases l with _ | l
    · simpa using h0
    · have h : coeff l (Y * E) = coeff l (Z * E) := by
        simp only [PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        rw [ih p.1 (by omega)]
      rw [← hY, ← hZ, coeff_derivative, coeff_derivative] at h
      exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero l) h

lemma qUnit_zpow_ne_one {e : ℤ} (he : e ≠ 0) : qUnit ^ e ≠ 1 := by
  have key : ∀ n : ℕ, n ≠ 0 → qUnit ^ (n : ℤ) ≠ 1 := fun n hn h => by
    have h' : (RatFunc.X : RatFunc ℚ) ^ n = 1 := by
      simpa [qUnit] using congrArg (fun u : (RatFunc ℚ)ˣ => (u : RatFunc ℚ)) h
    rw [← RatFunc.algebraMap_X, ← map_pow,
      ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))] at h'
    have := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h')
    simp at this
    exact hn this
  rcases Int.natAbs_eq e with h | h
  · exact fun h' => key e.natAbs (by omega) (h ▸ h')
  · exact fun h' => key e.natAbs (by omega) (by rw [h, _root_.zpow_neg, inv_eq_one] at h'; exact h')

/-- The variable `v^d` of the functional equation. -/
abbrev wallUnit : RatFunc ℚ := ((qUnit ^ compatCoeff B Λ i : (RatFunc ℚ)ˣ) : RatFunc ℚ)

lemma coeff_wallSlope (hd : compatCoeff B Λ i ≠ 0) (l : ℕ) :
    ((wallUnit B Λ i ^ 2) ^ (l + 1) - 1) * coeff l (wallSlope B Λ i) =
      (-1) ^ l * wallUnit B Λ i ^ (l + 1) := by
  classical
  set e := compatCoeff B Λ i with he
  set c := wallUnit B Λ i
  have hne : (Finsupp.single i (l + 1) : ex →₀ ℕ) ≠ 0 := by simp
  have hinc : incomingLog B Λ (Finsupp.single i (l + 1)) =
      (-1) ^ (l + 2) / (((l + 1 : ℕ) : RatFunc ℚ) * (c ^ (l + 1) - (c ^ (l + 1))⁻¹)) := by
    rw [incomingLog, Finset.sum_eq_single i]
    · rw [if_pos (by simp)]
      simp only [Finsupp.single_eq_same, c, wallUnit, ← he, compatCoeff]
      rw [_root_.zpow_neg, Units.val_inv_eq_inv_val, zpow_mul, zpow_natCast,
          Units.val_pow_eq_pow_val]
    · intro j _ hj
      rw [if_neg]
      intro h
      have := DFunLike.congr_fun h i
      simp [hj] at this
    · simp
  have hx : c ^ (l + 1) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have hsq : (c ^ 2) ^ (l + 1) - 1 ≠ 0 := by
    rw [sub_ne_zero, ← pow_mul]
    intro h
    refine qUnit_zpow_ne_one (e := e * ((2 * (l + 1) : ℕ) : ℤ)) (mul_ne_zero hd (by omega)) ?_
    rw [zpow_mul, zpow_natCast]
    exact Units.val_injective (by simpa [c, wallUnit] using h)
  have hl : ((l + 1 : ℕ) : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [wallSlope, coeff_mk, hinc]
  have hy : c ^ (l + 1) - (c ^ (l + 1))⁻¹ ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    apply hsq
    rw [← pow_mul, mul_comm, pow_mul, sub_eq_zero, sq]
    nth_rewrite 1 [h]
    exact inv_mul_cancel₀ hx
  rw [← pow_mul, mul_comm 2, pow_mul] at hsq ⊢
  generalize c ^ (l + 1) = x at hx hsq hy ⊢
  rw [← Nat.cast_succ]
  generalize ((l + 1 : ℕ) : RatFunc ℚ) = L at hl ⊢
  rw [show x - x⁻¹ = (x ^ 2 - 1) / x by field_simp]
  field_simp
  ring

/-- The restriction of the scattering series satisfies the functional equation of the quantum
dilogarithm. -/
theorem rescale_axisSeries (hΛ : ∀ i j, Λ i j = -Λ j i) (hd : compatCoeff B Λ i ≠ 0)
    {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : IsScatteringSeries B Λ g) :
    rescale (wallUnit B Λ i ^ 2) (axisSeries i g) =
      (1 + PowerSeries.C (wallUnit B Λ i) * X) * axisSeries i g := by
  classical
  set G := axisSeries i g
  set c := wallUnit B Λ i
  set D := wallSlope B Λ i
  have h0 : constantCoeff G = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_axisSeries, Finsupp.single_zero, hg.1]
  have hlog : ∀ l : ℕ, ((l : RatFunc ℚ) + 1) * coeff (l + 1) (truncatedLog (G - 1) (l + 1)) =
      coeff l D := fun l => by
    obtain ⟨a, b, c', hf, hl⟩ := hg.2 (Finsupp.single i (l + 1)) (by simp)
    have ha : axisSeries i a = 1 := axisSeries_eq_one i hf.left_zero fun p hp => by
      by_contra h
      have := hf.left_neg _ (by simp [hp]) h
      rw [seriesPairing_single_exponent B Λ i hΛ] at this
      exact lt_irrefl 0 this
    have hc : axisSeries i c' = 1 := axisSeries_eq_one i hf.right_zero fun p hp => by
      by_contra h
      have := hf.right_pos _ (by simp [hp]) h
      rw [seriesPairing_single_exponent B Λ i hΛ] at this
      exact lt_irrefl 0 this
    have hb : axisSeries i b = G := by
      show _ = axisSeries i g
      rw [hf.eq_mul, axisSeries_mul B Λ i hΛ, axisSeries_mul B Λ i hΛ, ha, hc, one_mul, mul_one]
    rw [show coeff l D = incomingLog B Λ (Finsupp.single i (l + 1)) * ((l : RatFunc ℚ) + 1) from
      coeff_mk _ _, ← hl, mul_comm]
    congr 1
    rw [seriesLog, truncatedLog, map_sum]
    rw [show ∑ j, (Finsupp.single i (l + 1) : ex →₀ ℕ) j = l + 1 by
      rw [Finset.sum_eq_single i (fun j _ hj => Finsupp.single_eq_of_ne hj) (by simp),
        Finsupp.single_eq_same]]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerSeries.coeff_C_mul, ← hb, ← axisSeries_one (ex := ex) i, ← axisSeries_sub,
      ← axisSeries_pow B Λ i hΛ, coeff_axisSeries]
  have hG := derivative_eq_mul h0 hlog
  refine eq_of_derivative_eq_mul (E := PowerSeries.C (c ^ 2) * rescale (c ^ 2) D) ?_ ?_ ?_
  · rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, h0]
    simp
  · ext l
    rw [coeff_derivative, coeff_rescale, mul_assoc, ← coeff_derivative, hG,
      show rescale (c ^ 2) G * (PowerSeries.C (c ^ 2) * rescale (c ^ 2) D) =
        PowerSeries.C (c ^ 2) * rescale (c ^ 2) (G * D) by rw [map_mul]; ring,
      PowerSeries.coeff_C_mul, coeff_rescale, pow_succ]
    ring
  · have key : (1 + PowerSeries.C c * X) * (PowerSeries.C (c ^ 2) * rescale (c ^ 2) D - D) =
        PowerSeries.C c := by
      have hk : ∀ l, coeff l (PowerSeries.C (c ^ 2) * rescale (c ^ 2) D - D) =
          (-1) ^ l * c ^ (l + 1) := fun l => by
        rw [map_sub, PowerSeries.coeff_C_mul, coeff_rescale, ← coeff_wallSlope B Λ i hd l]
        ring
      ext l
      rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul, hk, PowerSeries.coeff_C]
      rcases l with _ | l
      · simp
      · rw [coeff_succ_X_mul, hk, if_neg (by omega)]; ring
    rw [Derivation.leibniz, hG, map_add, Derivation.map_one_eq_zero, Derivation.leibniz,
      derivative_C, derivative_X, smul_eq_mul, smul_eq_mul]
    simp only [zero_add, smul_eq_mul, mul_one]
    linear_combination -G * key

variable {m : ι → ℤ}

open Classical in
/-- With one mutable index and exponent `-1` at it, the theta series is `1 + c X`. -/
theorem isThetaSeries_exchange (hex : ∀ j : ex, j = i) (hΛ : ∀ i j, Λ i j = -Λ j i)
    (hd : 0 < compatCoeff B Λ i)
    (hm : seriesPairing B Λ (Finsupp.single i 1) m = -compatCoeff B Λ i) :
    IsThetaSeries B Λ m fun n =>
      if n = 0 then 1 else if n = Finsupp.single i 1 then wallUnit B Λ i else 0 := by
  obtain ⟨g, hg, -⟩ := existsUnique_isScatteringSeries B Λ hΛ
  set P : (ex →₀ ℕ) → RatFunc ℚ := fun n =>
    if n = 0 then 1 else if n = Finsupp.single i 1 then wallUnit B Λ i else 0
  refine ⟨g, hg, fun n => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, n = Finsupp.single i p :=
    ⟨n i, Finsupp.ext fun j => by rw [hex j, Finsupp.single_eq_same]⟩
  set x := m + seriesExponent B (Finsupp.single i p)
  have hx : ∀ l : ℕ, l ≠ 0 → seriesPairing B Λ (Finsupp.single i l) x < 0 := fun l hl => by
    rw [seriesPairing_add_right, seriesPairing_single_exponent B Λ i hΛ, add_zero,
      seriesPairing_single, hm]
    exact mul_neg_of_pos_of_neg (by omega) (by omega)
  have hf := isFactorizationAt_factors B Λ x hg.1
  set a := leftFactor B Λ x g
  have hb : axisSeries i (middleFactor B Λ x g) = 1 :=
    axisSeries_eq_one i hf.middle_zero fun l hl => by
      by_contra h; exact (hx l hl).ne (hf.middle_eq _ (by simp [hl]) h)
  have hc : axisSeries i (rightFactor B Λ x g) = 1 :=
    axisSeries_eq_one i hf.right_zero fun l hl => by
      by_contra h; exact (hx l hl).not_gt (hf.right_pos _ (by simp [hl]) h)
  have ha : axisSeries i a = axisSeries i g := by
    conv_rhs => rw [hf.eq_mul, axisSeries_mul B Λ i hΛ, axisSeries_mul B Λ i hΛ, hb, hc, mul_one,
      mul_one]
  refine ⟨a, _, _, transported B Λ m a P, hf, transported_spec B Λ m hf.left_zero P, ?_⟩
  have hu := congrArg (axisSeries i) (transported_spec B Λ m hf.left_zero P)
  rw [axisSeries_mul B Λ i hΛ, axisSeries_mul B Λ i hΛ] at hu
  have hP : axisSeries i P = 1 + PowerSeries.C (wallUnit B Λ i) * X := by
    ext l
    rcases l with _ | _ | l
    · simp [coeff_axisSeries, P]
    · simp [coeff_axisSeries, P, PowerSeries.coeff_one]
    · simp [coeff_axisSeries, P, PowerSeries.coeff_one]
  have ht : axisSeries i (seriesTwist B Λ m a) =
      rescale (wallUnit B Λ i ^ 2) (axisSeries i g) := by
    ext l
    rw [coeff_axisSeries, coeff_rescale, ← ha, coeff_axisSeries, seriesTwist, seriesPairing_single,
      hm, show -2 * ((l : ℤ) * -compatCoeff B Λ i) = compatCoeff B Λ i * ((2 * l : ℕ) : ℤ) by
        push_cast; ring, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul]
  rw [hP, ht, ha, ← rescale_axisSeries B Λ i hΛ hd.ne' hg] at hu
  have h0 : constantCoeff (rescale (wallUnit B Λ i ^ 2) (axisSeries i g)) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_axisSeries]
    simp [hg.1]
  have hne : rescale (wallUnit B Λ i ^ 2) (axisSeries i g) ≠ 0 := fun h => h0 (by rw [h, map_zero])
  have := congrArg (coeff p) (mul_left_cancel₀ hne (hu.trans (mul_one _).symm))
  rw [coeff_axisSeries, PowerSeries.coeff_one] at this
  rw [this]
  simp [seriesOne]

end Canon.QuantumSeed

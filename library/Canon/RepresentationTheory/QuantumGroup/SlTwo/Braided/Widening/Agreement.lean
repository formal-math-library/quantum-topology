import Canon.RepresentationTheory.QuantumGroup.SlTwo.Braided


noncomputable section

namespace SlTwoBraided.Agreement

open PowerSeries QuantumSl2 Finset

variable {n : ℕ}


theorem constantCoeff_vUnit : constantCoeff (vUnit : ℚ⟦X⟧) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [vUnit, coeff_rescale, coeff_exp]

theorem constantCoeff_vUnit_inv : constantCoeff ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [vUnit, coeff_rescale, coeff_exp]

theorem X_dvd_vDiff : (X : ℚ⟦X⟧) ∣ vDiff := X_dvd_iff.2 (by simp [vDiff])

theorem X_pow_dvd_thetaCoeff (m : ℕ) : (X : ℚ⟦X⟧) ^ m ∣ thetaCoeff m :=
  ((pow_dvd_pow_of_dvd X_dvd_vDiff m).mul_left _).mul_right _

theorem X_pow_dvd_thetaInvCoeff (m : ℕ) : (X : ℚ⟦X⟧) ^ m ∣ thetaInvCoeff m :=
  ((pow_dvd_pow_of_dvd X_dvd_vDiff m).mul_left _).mul_right _

theorem coeff_thetaCoeff_of_lt {k m : ℕ} (h : k < m) : coeff k (thetaCoeff m) = 0 :=
  X_pow_dvd_iff.1 (X_pow_dvd_thetaCoeff m) k h

theorem coeff_thetaInvCoeff_of_lt {k m : ℕ} (h : k < m) : coeff k (thetaInvCoeff m) = 0 :=
  X_pow_dvd_iff.1 (X_pow_dvd_thetaInvCoeff m) k h


theorem balancedInt_neg {R : Type*} [CommRing R] (v : Rˣ) (i : ℤ) :
    balancedInt v (-i) = -balancedInt v i := by
  simp [balancedInt, Int.sign_neg, Int.natAbs_neg]

theorem balancedInt_nat {R : Type*} [CommRing R] (v : Rˣ) (k : ℕ) :
    balancedInt v (k : ℤ) = ∑ j ∈ range k, ((v ^ ((k : ℤ) - 1 - 2 * (j : ℤ)) : Rˣ) : R) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [balancedInt]
  · rw [balancedInt, Int.natAbs_natCast, Int.sign_natCast_of_ne_zero hk.ne', Int.cast_one,
      one_mul]

theorem balancedInt_succ {R : Type*} [CommRing R] (v : Rˣ) (k : ℕ) :
    balancedInt v ((k + 1 : ℕ) : ℤ) = (v : R) ^ k + ((v⁻¹ : Rˣ) : R) * balancedInt v (k : ℤ) := by
  rw [balancedInt_nat, balancedInt_nat, Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · rw [← Units.val_pow_eq_pow_val, ← zpow_natCast]
    congr 2
    push_cast
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add]
    congr 2
    push_cast
    ring

theorem mul_balancedInt_nat {R : Type*} [CommRing R] (v : Rˣ) (k : ℕ) :
    ((v : R) - ((v⁻¹ : Rˣ) : R)) * balancedInt v (k : ℤ) = (v : R) ^ k - ((v⁻¹ : Rˣ) : R) ^ k := by
  induction k with
  | zero => simp [balancedInt]
  | succ k ih =>
    rw [balancedInt_succ]
    linear_combination ((v⁻¹ : Rˣ) : R) * ih

theorem mul_balancedInt {R : Type*} [CommRing R] (v : Rˣ) (i : ℤ) :
    ((v : R) - ((v⁻¹ : Rˣ) : R)) * balancedInt v i =
      ((v ^ i : Rˣ) : R) - ((v ^ (-i) : Rˣ) : R) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · rw [mul_balancedInt_nat, zpow_neg, zpow_natCast, Units.val_pow_eq_pow_val, ← inv_pow,
      Units.val_pow_eq_pow_val]
  · rw [balancedInt_neg, mul_neg, mul_balancedInt_nat, neg_neg, zpow_neg, zpow_natCast,
      Units.val_pow_eq_pow_val, ← inv_pow, Units.val_pow_eq_pow_val, neg_sub]

theorem vUnit_sub_inv_ne_zero : (vUnit : ℚ⟦X⟧) - ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg (coeff 1) h
  simp only [map_sub, vUnit, Units.inv_mk, coeff_rescale, coeff_exp, map_zero] at this
  norm_num at this

theorem balancedInt_vUnit_eq_quotient (k : ℤ) (y : ℚ⟦X⟧) :
    ((vUnit : ℚ⟦X⟧) - ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) * y =
        ((vUnit ^ k : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) - ((vUnit ^ (-k) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ↔
      y = balancedInt vUnit k := by
  rw [← mul_balancedInt]
  exact ⟨fun h => mul_left_cancel₀ vUnit_sub_inv_ne_zero h, fun h => h ▸ rfl⟩

theorem balancedInt_add (a b : ℕ) :
    balancedInt vUnit ((a + b : ℕ) : ℤ) = ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ b *
      balancedInt vUnit (a : ℤ) + (vUnit : ℚ⟦X⟧) ^ a * balancedInt vUnit (b : ℤ) := by
  refine mul_left_cancel₀ vUnit_sub_inv_ne_zero ?_
  linear_combination mul_balancedInt_nat vUnit (a + b) - ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ b *
    mul_balancedInt_nat vUnit a - (vUnit : ℚ⟦X⟧) ^ a * mul_balancedInt_nat vUnit b

theorem constantCoeff_balancedInt (k : ℕ) :
    constantCoeff (balancedInt vUnit (k : ℤ)) = k := by
  induction k with
  | zero => simp [balancedInt]
  | succ k ih =>
    rw [balancedInt_succ, map_add, map_mul, map_pow, constantCoeff_vUnit,
      constantCoeff_vUnit_inv, ih]
    push_cast
    ring

theorem constantCoeff_balancedFactorial (m : ℕ) :
    constantCoeff (balancedFactorial vUnit m) = m.factorial := by
  induction m with
  | zero => simp [balancedFactorial]
  | succ m ih =>
    rw [balancedFactorial, Finset.prod_range_succ, map_mul, ← balancedFactorial, ih,
      ← Nat.cast_add_one, constantCoeff_balancedInt, Nat.factorial_succ]
    push_cast
    ring

theorem constantCoeff_balancedFactorial_ne_zero (m : ℕ) :
    constantCoeff (balancedFactorial vUnit m) ≠ 0 := by
  rw [constantCoeff_balancedFactorial]
  exact_mod_cast m.factorial_ne_zero

theorem balancedFactorial_mul_inv (m : ℕ) :
    balancedFactorial vUnit m * (balancedFactorial vUnit m)⁻¹ = 1 ∧
      (balancedFactorial vUnit m)⁻¹ * balancedFactorial vUnit m = 1 :=
  ⟨PowerSeries.mul_inv_cancel _ (constantCoeff_balancedFactorial_ne_zero m),
    PowerSeries.inv_mul_cancel _ (constantCoeff_balancedFactorial_ne_zero m)⟩

theorem balancedInt_mul_inv (a : ℕ) :
    balancedInt vUnit ((a + 1 : ℕ) : ℤ) * (balancedFactorial vUnit (a + 1))⁻¹ =
      (balancedFactorial vUnit a)⁻¹ := by
  have h1 := PowerSeries.mul_inv_cancel _ (constantCoeff_balancedFactorial_ne_zero (a + 1))
  have h2 := PowerSeries.mul_inv_cancel _ (constantCoeff_balancedFactorial_ne_zero a)
  have hs : balancedFactorial vUnit (a + 1) =
      balancedFactorial vUnit a * balancedInt vUnit ((a + 1 : ℕ) : ℤ) := by
    rw [balancedFactorial, Finset.prod_range_succ, ← balancedFactorial, Nat.cast_add_one]
  rw [hs] at h1 ⊢
  linear_combination (balancedFactorial vUnit a)⁻¹ * h1 -
    balancedInt vUnit ((a + 1 : ℕ) : ℤ) *
      (balancedFactorial vUnit a * balancedInt vUnit ((a + 1 : ℕ) : ℤ))⁻¹ * h2

theorem telescope {R : Type*} [CommRing R] (v w : R) (N F : ℕ → R) (hN0 : N 0 = 0)
    (hN : ∀ a, N (a + 1) * F (a + 1) = F a)
    (hadd : ∀ a b, N (a + b) = w ^ b * N a + v ^ a * N b) (M : ℕ) :
    N (M + 1) * ∑ p ∈ antidiagonal (M + 1),
      (-1) ^ p.2 * v ^ p.1.choose 2 * w ^ p.2.choose 2 * F p.1 * F p.2 = 0 := by
  rw [Finset.mul_sum]
  have h : ∀ p ∈ antidiagonal (M + 1), N (M + 1) *
      ((-1) ^ p.2 * v ^ p.1.choose 2 * w ^ p.2.choose 2 * F p.1 * F p.2) =
      w ^ p.2 * N p.1 * ((-1) ^ p.2 * v ^ p.1.choose 2 * w ^ p.2.choose 2 * F p.1 * F p.2) +
      v ^ p.1 * N p.2 * ((-1) ^ p.2 * v ^ p.1.choose 2 * w ^ p.2.choose 2 * F p.1 * F p.2) := by
    intro p hp
    rw [mem_antidiagonal] at hp
    rw [← hp, hadd]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ', hN0]
  simp only [mul_zero, zero_mul, zero_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => ?_
  have hc : ∀ n : ℕ, (n + 1).choose 2 = n.choose 2 + n := fun n => by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [hc, hc]
  linear_combination ((-1) ^ p.2 * w ^ p.2 * v ^ (p.1.choose 2 + p.1) *
    w ^ p.2.choose 2 * F p.2) * hN p.1 - ((-1) ^ p.2 * v ^ p.1 * v ^ p.1.choose 2 *
    w ^ (p.2.choose 2 + p.2) * F p.1) * hN p.2

theorem thetaCoeff_conv (M : ℕ) :
    ∑ p ∈ antidiagonal M, thetaCoeff p.1 * thetaInvCoeff p.2 = if M = 0 then 1 else 0 := by
  set v : ℚ⟦X⟧ := (vUnit : ℚ⟦X⟧)
  set w : ℚ⟦X⟧ := ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)
  set F : ℕ → ℚ⟦X⟧ := fun k => (balancedFactorial vUnit k)⁻¹ with hF
  have hterm : ∀ p ∈ antidiagonal M, thetaCoeff p.1 * thetaInvCoeff p.2 =
      vDiff ^ M * ((-1) ^ p.2 * v ^ p.1.choose 2 * w ^ p.2.choose 2 * F p.1 * F p.2) := by
    intro p hp
    rw [mem_antidiagonal] at hp
    rw [thetaCoeff, thetaInvCoeff, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← hp,
      pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rcases M with _ | M
  · simp [hF, balancedFactorial]
  · rw [if_neg (Nat.succ_ne_zero M)]
    have h := telescope v w (fun k => balancedInt vUnit (k : ℤ)) F (by simp [balancedInt])
      balancedInt_mul_inv balancedInt_add M
    rcases mul_eq_zero.1 h with h | h
    · refine absurd h fun h0 => ?_
      have := constantCoeff_balancedInt (M + 1)
      rw [h0, map_zero] at this
      exact (Nat.cast_ne_zero.2 (Nat.succ_ne_zero M)) this.symm
    · rw [h, mul_zero]

theorem thetaInvCoeff_conv (M : ℕ) :
    ∑ p ∈ antidiagonal M, thetaInvCoeff p.1 * thetaCoeff p.2 = if M = 0 then 1 else 0 := by
  rw [← thetaCoeff_conv M, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _


theorem coeff_mul_series {A : Type*} [Ring A] [Algebra ℚ A] (c c' : ℕ → ℚ⟦X⟧)
    (hc : ∀ m, (X : ℚ⟦X⟧) ^ m ∣ c m) (hc' : ∀ m, (X : ℚ⟦X⟧) ^ m ∣ c' m) (t : A) :
    (mk fun k => ∑ a ∈ range (k + 1), coeff k (c a) • t ^ a : A⟦X⟧) *
        (mk fun k => ∑ a ∈ range (k + 1), coeff k (c' a) • t ^ a) =
      mk fun k => ∑ a ∈ range (k + 1),
        coeff k (∑ p ∈ antidiagonal a, c p.1 * c' p.2) • t ^ a := by
  have hs : ∀ (d : ℕ → ℚ⟦X⟧), (∀ m, (X : ℚ⟦X⟧) ^ m ∣ d m) → ∀ u k, u ≤ k →
      coeff u (mk fun k => ∑ a ∈ range (k + 1), coeff k (d a) • t ^ a : A⟦X⟧) =
        ∑ a ∈ range (k + 1), coeff u (d a) • t ^ a := by
    intro d hd u k huk
    rw [coeff_mk]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun a _ ha => ?_
    rw [Finset.mem_range, not_lt] at ha
    rw [X_pow_dvd_iff.1 (hd a) u (by omega), zero_smul]
  ext k
  let G : ℕ × ℕ → A := fun x => ∑ p ∈ antidiagonal k,
    (coeff p.1 (c x.1) * coeff p.2 (c' x.2)) • t ^ (x.1 + x.2)
  have hG : ∀ x : ℕ × ℕ, k < x.1 + x.2 → G x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [mem_antidiagonal] at hp
    rcases lt_or_ge p.1 x.1 with h | h
    · rw [X_pow_dvd_iff.1 (hc x.1) _ h, zero_mul, zero_smul]
    · rw [X_pow_dvd_iff.1 (hc' x.2) _ (by omega), mul_zero, zero_smul]
  have lhs : coeff k ((mk fun k => ∑ a ∈ range (k + 1), coeff k (c a) • t ^ a : A⟦X⟧) *
      (mk fun k => ∑ a ∈ range (k + 1), coeff k (c' a) • t ^ a)) =
      ∑ x ∈ range (k + 1) ×ˢ range (k + 1), G x := by
    rw [coeff_mul, Finset.sum_product]
    have h : ∀ p ∈ antidiagonal k,
        coeff p.1 (mk fun k => ∑ a ∈ range (k + 1), coeff k (c a) • t ^ a : A⟦X⟧) *
          coeff p.2 (mk fun k => ∑ a ∈ range (k + 1), coeff k (c' a) • t ^ a : A⟦X⟧) =
        ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
          (coeff p.1 (c a) * coeff p.2 (c' b)) • t ^ (a + b) := by
      intro p hp
      rw [mem_antidiagonal] at hp
      rw [hs c hc p.1 k (by omega), hs c' hc' p.2 k (by omega), Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [smul_mul_smul_comm, pow_add]
    rw [Finset.sum_congr rfl h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  have rhs : coeff k (mk fun k => ∑ a ∈ range (k + 1),
      coeff k (∑ p ∈ antidiagonal a, c p.1 * c' p.2) • t ^ a : A⟦X⟧) =
      ∑ M ∈ range (k + 1), ∑ x ∈ antidiagonal M, G x := by
    rw [coeff_mk]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [mem_antidiagonal] at hx
    rw [coeff_mul, Finset.sum_smul, ← hx]
  rw [lhs, rhs, ← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => x.1 + x.2 ≤ k)
    (fun x _ hx => by by_contra h; exact hx (hG x (by omega))),
    ← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 + x.2) (t := range (k + 1))
      (fun x hx => by simp only [Finset.mem_filter] at hx; simp only [Finset.mem_range]; omega)]
  refine Finset.sum_congr rfl fun M hM => Finset.sum_congr ?_ fun _ _ => rfl
  rw [Finset.mem_range] at hM
  ext x
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_antidiagonal]
  omega


theorem mem_relationIdeal_of_coeff {g : (Words n)⟦X⟧}
    (hg : ∀ k, (C (coeff k g) : (Words n)⟦X⟧) ∈ TwoSidedIdeal.span (relations n)) :
    g ∈ relationIdeal n := by
  rw [relationIdeal, TwoSidedIdeal.mem_iInf]
  intro m
  have hd : (X : (Words n)⟦X⟧) ^ m ∣ g - ∑ k ∈ range m, C (coeff k g) * X ^ k := by
    rw [X_pow_dvd_iff]
    intro d hd
    simp only [map_sub, map_sum, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, hd,
      if_true, sub_self]
  obtain ⟨z, hz⟩ := hd
  rw [show g = ∑ k ∈ range m, C (coeff k g) * X ^ k + X ^ m * z by rw [← hz]; abel]
  refine add_mem (TwoSidedIdeal.mem_sup_left ?_) (TwoSidedIdeal.mem_sup_right ?_)
  · exact sum_mem fun k _ => TwoSidedIdeal.mul_mem_right _ _ _ (hg k)
  · exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span rfl)

theorem mem_relationIdeal_of_mem {r : (Words n)⟦X⟧} (hr : r ∈ relations n) :
    r ∈ relationIdeal n := by
  rw [relationIdeal, TwoSidedIdeal.mem_iInf]
  exact fun m => TwoSidedIdeal.mem_sup_left (TwoSidedIdeal.subset_span hr)

theorem C_pow_mul_pow_sub_mem {i j : Fin n} (hij : i ≠ j) (g g' : Generator) (m : ℕ) :
    (C (FreeAlgebra.ι ℚ (i, g) ^ m * FreeAlgebra.ι ℚ (j, g') ^ m -
      (FreeAlgebra.ι ℚ (i, g) * FreeAlgebra.ι ℚ (j, g')) ^ m) : (Words n)⟦X⟧) ∈
        TwoSidedIdeal.span (relations n) := by
  set J := TwoSidedIdeal.span (relations n)
  have hc : Commute (wordGen i g : J.ringCon.Quotient) (wordGen j g') := by
    rw [Commute, SemiconjBy, ← RingCon.coe_mul, ← RingCon.coe_mul, RingCon.eq,
      TwoSidedIdeal.rel_iff]
    exact TwoSidedIdeal.subset_span (Or.inr ⟨i, j, g, g', hij, rfl⟩)
  have h : ((wordGen i g ^ m * wordGen j g' ^ m : (Words n)⟦X⟧) : J.ringCon.Quotient) =
      ((wordGen i g * wordGen j g') ^ m : (Words n)⟦X⟧) := by
    rw [RingCon.coe_mul, RingCon.coe_pow, RingCon.coe_pow, RingCon.coe_pow, RingCon.coe_mul,
      hc.mul_pow]
  rw [RingCon.eq, TwoSidedIdeal.rel_iff] at h
  simpa only [wordGen, map_sub, map_mul, map_pow] using h

theorem mk_H_mul_H_pow {i j : Fin n} (hij : i ≠ j) (k : ℕ) :
    (RingQuot.mkAlgHom ℚ⟦X⟧ _ (C ((FreeAlgebra.ι ℚ (i, Generator.H) *
        FreeAlgebra.ι ℚ (j, Generator.H)) ^ k)) : TensorPower n) =
      gen i .H ^ k * gen j .H ^ k := by
  have hc : Commute (gen i .H : TensorPower n) (gen j .H) := by
    rw [Commute, SemiconjBy, gen, gen, ← map_mul, ← map_mul]
    refine RingQuot.mkAlgHom_rel ℚ⟦X⟧ (mem_relationIdeal_of_mem ?_)
    exact Or.inr ⟨i, j, .H, .H, hij, rfl⟩
  rw [← hc.mul_pow, map_pow, map_mul, map_pow, map_mul]
  rfl

theorem mk_thetaWord {i j : Fin n} (hij : i ≠ j) (c : ℕ → ℚ⟦X⟧) :
    (RingQuot.mkAlgHom ℚ⟦X⟧ _ (thetaWord c i j) : TensorPower n) =
      RingQuot.mkAlgHom ℚ⟦X⟧ _ (mk fun k => ∑ a ∈ range (k + 1), coeff k (c a) •
        (FreeAlgebra.ι ℚ (i, Generator.F) * FreeAlgebra.ι ℚ (j, Generator.E)) ^ a :
          (Words n)⟦X⟧) := by
  refine RingQuot.mkAlgHom_rel ℚ⟦X⟧ (mem_relationIdeal_of_coeff fun k => ?_)
  rw [map_sub, thetaWord, coeff_mk, coeff_mk, ← Finset.sum_sub_distrib, map_sum]
  refine sum_mem fun a _ => ?_
  rw [← smul_sub, Algebra.smul_def, map_mul]
  exact TwoSidedIdeal.mul_mem_left _ _ _ (C_pow_mul_pow_sub_mem hij .F .E a)


theorem algebraMap_X : algebraMap ℚ⟦X⟧ (Words n)⟦X⟧ X = X := map_X _

theorem coeff_smul_C (c : ℚ⟦X⟧) (w : Words n) (k : ℕ) :
    coeff k (c • (C w : (Words n)⟦X⟧)) = coeff k c • w := by
  rw [Algebra.smul_def, coeff_mul_C]
  show coeff k (map (algebraMap ℚ (Words n)) c) * w = _
  rw [coeff_map, Algebra.smul_def]

theorem X_pow_dvd_thetaWord_sub (c : ℕ → ℚ⟦X⟧) (hc : ∀ m, (X : ℚ⟦X⟧) ^ m ∣ c m)
    (i j : Fin n) (N : ℕ) :
    (X : (Words n)⟦X⟧) ^ (N + 1) ∣ thetaWord c i j - ∑ m ∈ range (N + 1), c m •
      (C (FreeAlgebra.ι ℚ (i, Generator.F) ^ m * FreeAlgebra.ι ℚ (j, Generator.E) ^ m) :
        (Words n)⟦X⟧) := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [map_sub, map_sum, thetaWord, coeff_mk, sub_eq_zero]
  simp only [coeff_smul_C]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun a _ ha => ?_
  rw [Finset.mem_range, not_lt] at ha
  rw [X_pow_dvd_iff.1 (hc a) d (by omega), zero_smul]

theorem thetaWord_thetaCoeff_eq_partialSum_add (i j : Fin n) (N : ℕ) :
    ∃ z : (Words n)⟦X⟧, thetaWord thetaCoeff i j = ∑ m ∈ range (N + 1), thetaCoeff m •
      (C (FreeAlgebra.ι ℚ (i, Generator.F) ^ m * FreeAlgebra.ι ℚ (j, Generator.E) ^ m) :
        (Words n)⟦X⟧) + X ^ (N + 1) * z := by
  obtain ⟨z, hz⟩ := X_pow_dvd_thetaWord_sub thetaCoeff X_pow_dvd_thetaCoeff i j N
  exact ⟨z, by rw [← hz]; abel⟩

theorem thetaWord_thetaInvCoeff_eq_partialSum_add (i j : Fin n) (N : ℕ) :
    ∃ z : (Words n)⟦X⟧, thetaWord thetaInvCoeff i j = ∑ m ∈ range (N + 1), thetaInvCoeff m •
      (C (FreeAlgebra.ι ℚ (i, Generator.F) ^ m * FreeAlgebra.ι ℚ (j, Generator.E) ^ m) :
        (Words n)⟦X⟧) + X ^ (N + 1) * z := by
  obtain ⟨z, hz⟩ := X_pow_dvd_thetaWord_sub thetaInvCoeff X_pow_dvd_thetaInvCoeff i j N
  exact ⟨z, by rw [← hz]; abel⟩

theorem rMatrix_eq_partialSum_add (i j : Fin n) (N : ℕ) :
    ∃ z : TensorPower n, rMatrix i j = RingQuot.mkAlgHom ℚ⟦X⟧ _ (cartanWord i j (1 / 4) *
      ∑ m ∈ range (N + 1), thetaCoeff m •
        (C (FreeAlgebra.ι ℚ (i, Generator.F) ^ m * FreeAlgebra.ι ℚ (j, Generator.E) ^ m) :
          (Words n)⟦X⟧)) + (X ^ (N + 1) : ℚ⟦X⟧) • z := by
  obtain ⟨z, hz⟩ := thetaWord_thetaCoeff_eq_partialSum_add i j N
  refine ⟨RingQuot.mkAlgHom ℚ⟦X⟧ _ (cartanWord i j (1 / 4) * z), ?_⟩
  rw [rMatrix, rMatrixWord, hz, mul_add, map_add, ← map_smul]
  congr 1
  rw [Algebra.smul_def, map_pow, algebraMap_X, ← mul_assoc,
    ((commute_X _).pow_right _).eq, mul_assoc]


theorem expCoeff_conv (s : ℚ) (k : ℕ) :
    ∑ p ∈ antidiagonal k, (s ^ p.1 / p.1.factorial) * ((-s) ^ p.2 / p.2.factorial) =
      if k = 0 then 1 else 0 := by
  have h := congrArg (coeff k) (exp_mul_exp_eq_exp_add (A := ℚ) s (-s))
  simp only [coeff_mul, coeff_rescale, coeff_exp, add_neg_cancel, Algebra.algebraMap_self,
    RingHom.id_apply] at h
  rw [show (∑ p ∈ antidiagonal k, (s ^ p.1 / p.1.factorial) * ((-s) ^ p.2 / p.2.factorial)) =
      ∑ p ∈ antidiagonal k, (s ^ p.1 * (1 / (p.1.factorial : ℚ))) *
        ((-s) ^ p.2 * (1 / (p.2.factorial : ℚ))) from
    Finset.sum_congr rfl fun p _ => by ring, h]
  rcases k with _ | k
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, if_true]
  · simp only [zero_pow (Nat.succ_ne_zero k), zero_mul, Nat.succ_ne_zero, if_false]

theorem cartanWord_mul_neg (i j : Fin n) (s : ℚ) :
    cartanWord i j s * cartanWord i j (-s) = 1 := by
  ext k
  rw [coeff_mul, coeff_one]
  simp only [cartanWord, coeff_mk]
  rw [Finset.sum_congr rfl fun p hp => by
    rw [smul_mul_smul_comm, ← pow_add, (mem_antidiagonal.1 hp)], ← Finset.sum_smul,
    expCoeff_conv]
  split_ifs with hk <;> simp [hk]

theorem mk_thetaWord_mul {i j : Fin n} (hij : i ≠ j) (c c' : ℕ → ℚ⟦X⟧)
    (hc : ∀ m, (X : ℚ⟦X⟧) ^ m ∣ c m) (hc' : ∀ m, (X : ℚ⟦X⟧) ^ m ∣ c' m) :
    (RingQuot.mkAlgHom ℚ⟦X⟧ _ (thetaWord c i j * thetaWord c' i j) : TensorPower n) =
      RingQuot.mkAlgHom ℚ⟦X⟧ _
        (thetaWord (fun M => ∑ p ∈ antidiagonal M, c p.1 * c' p.2) i j) := by
  rw [map_mul, mk_thetaWord hij, mk_thetaWord hij, mk_thetaWord hij, ← map_mul,
    coeff_mul_series c c' hc hc']

theorem thetaWord_single (i j : Fin n) :
    thetaWord (fun m => if m = 0 then 1 else 0) i j = 1 := by
  ext k
  simp [thetaWord, Finset.sum_range_succ', coeff_one]

theorem rMatrix_mul_rMatrixInv {i j : Fin n} (hij : i ≠ j) :
    rMatrix i j * rMatrixInv i j = 1 := by
  have hΘ : (RingQuot.mkAlgHom ℚ⟦X⟧ _ (thetaWord thetaCoeff i j * thetaWord thetaInvCoeff i j) :
      TensorPower n) = 1 := by
    rw [mk_thetaWord_mul hij _ _ X_pow_dvd_thetaCoeff X_pow_dvd_thetaInvCoeff]
    simp only [thetaCoeff_conv]
    rw [thetaWord_single, map_one]
  rw [rMatrix, rMatrixInv, rMatrixWord, rMatrixInvWord, ← map_mul,
    show cartanWord i j (1 / 4) * thetaWord thetaCoeff i j *
      (thetaWord thetaInvCoeff i j * cartanWord i j (-1 / 4)) =
      cartanWord i j (1 / 4) * (thetaWord thetaCoeff i j * thetaWord thetaInvCoeff i j) *
        cartanWord i j (-1 / 4) by simp only [mul_assoc],
    map_mul, map_mul, hΘ, mul_one, ← map_mul, show (-1 / 4 : ℚ) = -(1 / 4) by norm_num,
    cartanWord_mul_neg, map_one]

theorem rMatrixInv_mul_rMatrix {i j : Fin n} (hij : i ≠ j) :
    rMatrixInv i j * rMatrix i j = 1 := by
  have hΘ : (RingQuot.mkAlgHom ℚ⟦X⟧ _ (thetaWord thetaInvCoeff i j * thetaWord thetaCoeff i j) :
      TensorPower n) = 1 := by
    rw [mk_thetaWord_mul hij _ _ X_pow_dvd_thetaInvCoeff X_pow_dvd_thetaCoeff]
    simp only [thetaInvCoeff_conv]
    rw [thetaWord_single, map_one]
  have hD := cartanWord_mul_neg i j (-1 / 4)
  rw [show -(-1 / 4 : ℚ) = 1 / 4 by norm_num] at hD
  rw [rMatrix, rMatrixInv, rMatrixWord, rMatrixInvWord, ← map_mul,
    show thetaWord thetaInvCoeff i j * cartanWord i j (-1 / 4) *
      (cartanWord i j (1 / 4) * thetaWord thetaCoeff i j) =
      thetaWord thetaInvCoeff i j * (cartanWord i j (-1 / 4) * cartanWord i j (1 / 4)) *
        thetaWord thetaCoeff i j by simp only [mul_assoc],
    hD, mul_one, hΘ]

end SlTwoBraided.Agreement

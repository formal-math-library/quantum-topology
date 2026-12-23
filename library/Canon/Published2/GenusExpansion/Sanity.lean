import Canon.Published2.GenusExpansion

/-!
# Tests for the group of genus expansions

* A function has BPS numbers in `A`, almost all zero, exactly when it is a genus expansion over `A`.
* For a ring `A` the group is the span of the monomials over `A`.
* The unknot: `(a⁻¹ - a) / z²` is a genus expansion over the integers.
* The half of `z⁻²` is none, and the odd powers of `z` are none over the rational numbers.
-/

namespace Published2.GenusExpansion.Sanity

open Homfly LMOV MvPolynomial

variable {A : AddSubgroup ℚ} {P : AQField}

theorem mem_genusExpansions_iff : P ∈ genusExpansions A ↔ ∃ N : ℕ × ℤ →₀ ℚ, (∀ gj, N gj ∈ A) ∧
    P = N.sum fun gj c => algebraMap ℚ AQField c * genusVariable ^ (2 * gj.1 - 2 : ℤ) *
      ((AQField.a ^ gj.2 : AQFieldˣ) : AQField) := by
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨c, hc, g, j, rfl⟩ := hx
      refine ⟨Finsupp.single (g, j) c, fun gj => ?_, by simp⟩
      rw [Finsupp.single_apply]
      split_ifs
      exacts [hc, A.zero_mem]
    | zero => exact ⟨0, fun _ => A.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨N, hN, rfl⟩ := hx
      obtain ⟨N', hN', rfl⟩ := hy
      exact ⟨N + N', fun gj => A.add_mem (hN gj) (hN' gj),
        (Finsupp.sum_add_index' (by simp) fun _ _ _ => by rw [map_add, add_mul, add_mul]).symm⟩
    | neg x _ hx =>
      obtain ⟨N, hN, rfl⟩ := hx
      exact ⟨-N, fun gj => A.neg_mem (hN gj), by
        rw [Finsupp.sum_neg_index (by simp), Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
        simp⟩
  · rintro ⟨N, hN, rfl⟩
    exact AddSubgroup.sum_mem _ fun gj _ =>
      AddSubgroup.subset_closure ⟨N gj, hN gj, gj.1, gj.2, rfl⟩

/-- The variable `z` is not zero. -/
theorem genusVariable_ne_zero : genusVariable ≠ 0 := by
  intro h
  have hq : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 1 ^ 2) =
      algebraMap (MvPolynomial (Fin 2) ℚ) AQField 1 := by
    rw [map_pow, map_one]
    change (AQField.q : AQField) ^ 2 = 1
    rw [sq]
    nth_rw 1 [sub_eq_zero.1 h]
    exact Units.inv_mul _
  have h2 := congrArg (eval 0) (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField hq)
  simp at h2

/-- The factor `z²` shifts the exponents. -/
theorem zpow_mul_sq (g : ℕ) :
    genusVariable ^ (2 * g - 2 : ℤ) * genusVariable ^ 2 = genusVariable ^ (2 * g) := by
  rw [← zpow_natCast, ← zpow_add₀ genusVariable_ne_zero, ← zpow_natCast]
  congr 1
  push_cast
  ring

/-- For a ring `R` the group is the `R`-span of the monomials `z ^ (2g - 2) a ^ j`. -/
theorem genusExpansions_subring (R : Subring ℚ) :
    genusExpansions R.toAddSubgroup = (Submodule.span R (Set.range fun gj : ℕ × ℤ =>
      genusVariable ^ (2 * gj.1 - 2 : ℤ) *
        ((AQField.a ^ gj.2 : AQFieldˣ) : AQField))).toAddSubgroup := by
  have hR (r : R) (x : AQField) : r • x = algebraMap ℚ AQField r * x := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R (MvPolynomial (Fin 2) ℚ) AQField,
      IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin 2) ℚ) AQField]
    rfl
  refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) fun x hx => ?_
  · rintro x ⟨c, hc, g, j, rfl⟩
    rw [mul_assoc]
    exact hR ⟨c, hc⟩ _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(g, j), rfl⟩)
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨gj, rfl⟩ := hx
      exact AddSubgroup.subset_closure ⟨1, R.one_mem, gj.1, gj.2, by simp⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x hx' hx =>
      clear hx'
      induction hx using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨c, hc, g, j, rfl⟩ := hx
        exact AddSubgroup.subset_closure ⟨r * c, R.mul_mem r.2 hc, g, j, by
          rw [hR, map_mul, ← mul_assoc, ← mul_assoc]⟩
      | zero => rw [smul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
      | neg x _ hx => rw [smul_neg]; exact neg_mem hx

/-- For the unknot in the colour of one box, the function is `(a⁻¹ - a) / z²`. -/
theorem unknot_mem : (((AQField.a⁻¹ : AQFieldˣ) : AQField) - AQField.a) / genusVariable ^ 2 ∈
    genusExpansions (AddSubgroup.zmultiples 1) := by
  rw [sub_div]
  exact sub_mem
    (AddSubgroup.subset_closure ⟨1, AddSubgroup.mem_zmultiples 1, 0, -1, by
      simp [zpow_neg, div_eq_inv_mul, zpow_ofNat]⟩)
    (AddSubgroup.subset_closure ⟨1, AddSubgroup.mem_zmultiples 1, 0, 1, by
      simp [zpow_neg, div_eq_inv_mul, zpow_ofNat]⟩)

/-- Times `z²` and cleared of denominators, a genus expansion is a polynomial that is even in `q`
and has a value in `A` at `a = q = 1`. -/
theorem exists_polynomial (h : P ∈ genusExpansions A) :
    ∃ (m n : ℕ) (p : MvPolynomial (Fin 2) ℚ), P * genusVariable ^ 2 *
      ((AQField.q : AQField) ^ (2 * m) * (AQField.a : AQField) ^ n) = algebraMap _ AQField p ∧
        eval ![1, 1] p ∈ A ∧ eval ![1, -2] p = eval ![1, 2] p := by
  have hq : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 1) = AQField.q := rfl
  have ha : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 0) = AQField.a := rfl
  induction h using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨c, hc, g, j, rfl⟩ := hx
    refine ⟨g, j.natAbs, C c * (X 1 ^ 2 - 1) ^ (2 * g) * X 0 ^ (j + j.natAbs).toNat, ?_, ?_, ?_⟩
    · have hC : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (C c) = algebraMap ℚ AQField c :=
        (IsScalarTower.algebraMap_apply ℚ _ AQField c).symm
      have hz : genusVariable * (AQField.q : AQField) = (AQField.q : AQField) ^ 2 - 1 := by
        rw [genusVariable, sub_mul, Units.inv_mul, sq]
      have hj : ((AQField.a ^ j : AQFieldˣ) : AQField) * (AQField.a : AQField) ^ j.natAbs =
          (AQField.a : AQField) ^ (j + j.natAbs).toNat := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
          ← zpow_natCast AQField.a (j + j.natAbs).toNat, ← zpow_add,
          Int.toNat_of_nonneg (by omega)]
      simp only [map_mul, map_pow, map_sub, map_one, hq, ha, hC]
      rw [← hz, ← hj, mul_pow, ← zpow_mul_sq]
      ring
    · cases g with
      | zero => simpa using hc
      | succ g => simp
    · simp
  | zero => exact ⟨0, 0, 0, by simp, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, n, p, h1, h2, h3⟩ := hx
    obtain ⟨m', n', p', h1', h2', h3'⟩ := hy
    refine ⟨m + m', n + n', p * (X 1 ^ (2 * m') * X 0 ^ n') + p' * (X 1 ^ (2 * m) * X 0 ^ n),
      ?_, ?_, ?_⟩
    · simp only [map_add, map_mul, map_pow, hq, ha, ← h1, ← h1']
      ring
    · simpa using A.add_mem h2 h2'
    · simp [h3, h3']
  | neg x _ hx =>
    obtain ⟨m, n, p, h1, h2, h3⟩ := hx
    exact ⟨m, n, -p, by simp [← h1], by simpa using h2, by simp [h3]⟩

/-- The polynomial `q - 1` is prime. -/
theorem prime_X_sub_one : Prime (X 1 - 1 : MvPolynomial (Fin 2) ℚ) := by
  obtain ⟨φ, h0, h1⟩ : ∃ φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ,
      φ (X 0) = X 0 ∧ φ (X 1) = 1 := ⟨aeval ![X 0, 1], by simp, by simp⟩
  have hi : ∀ i : Fin 2, (X 1 - 1 : MvPolynomial (Fin 2) ℚ) ∣ X i - φ (X i) :=
    Fin.forall_fin_two.2 ⟨by simp [h0], by simp [h1]⟩
  have hφ (r : MvPolynomial (Fin 2) ℚ) : (X 1 - 1 : MvPolynomial (Fin 2) ℚ) ∣ r - φ r := by
    induction r using MvPolynomial.induction_on
    next c =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, sub_self]
      exact dvd_zero _
    next p p' h h' =>
      rw [map_add, add_sub_add_comm]
      exact dvd_add h h'
    next p i h =>
      have e : p * X i - φ (p * X i) = (p - φ p) * X i + φ p * (X i - φ (X i)) := by
        rw [map_mul]
        ring
      rw [e]
      exact dvd_add (h.mul_right _) ((hi i).mul_left _)
  have hd (r : MvPolynomial (Fin 2) ℚ) :
      (X 1 - 1 : MvPolynomial (Fin 2) ℚ) ∣ r ↔ φ r = 0 := by
    constructor
    · rintro ⟨s, rfl⟩
      rw [map_mul, map_sub, h1, map_one, sub_self, zero_mul]
    · intro h
      have h' := hφ r
      rwa [h, sub_zero] at h'
  refine ⟨fun h => ?_, fun h => ?_, fun a b h => ?_⟩
  · have h' := congrArg (eval 0) h
    simp at h'
  · exact one_ne_zero ((map_one φ).symm.trans ((hd 1).1 h.dvd))
  · rw [hd, map_mul, mul_eq_zero] at h
    rwa [hd, hd]

/-- Only zero is divisible by all powers of `q - 1`. -/
theorem eq_zero_of_forall_pow_dvd {p : MvPolynomial (Fin 2) ℚ}
    (h : ∀ n : ℕ, (X 1 - 1 : MvPolynomial (Fin 2) ℚ) ^ n ∣ p) : p = 0 := by
  let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := aeval ![X 0, X 1 + 1]
  let ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := aeval ![X 0, X 1 - 1]
  have hψ : ψ.comp φ = AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ) :=
    MvPolynomial.algHom_ext (Fin.forall_fin_two.2 ⟨by simp [φ, ψ], by simp [φ, ψ]⟩)
  have hφ : φ (X 1 - 1) = X 1 := by simp [φ]
  have hz : φ p = 0 := by
    refine MvPolynomial.ext _ _ fun m => ?_
    obtain ⟨s, hs⟩ := h (m 1 + 1)
    have hm : ¬ Finsupp.single (1 : Fin 2) (m 1 + 1) ≤ m := by
      intro hm
      have h' := Finsupp.le_def.1 hm 1
      simp at h'
    rw [hs, map_mul, map_pow, hφ, X_pow_eq_monomial, coeff_monomial_mul', if_neg hm, coeff_zero]
  calc p = ψ (φ p) := (DFunLike.congr_fun hψ p).symm
    _ = 0 := by rw [hz, map_zero]

/-- Numbers that are almost all zero are the BPS numbers exactly when the function is their finite
sum. -/
theorem isBPSNumbers_iff (N : ℕ × ℤ →₀ ℚ) : IsBPSNumbers P N ↔
    P * genusVariable ^ 2 = N.sum fun gj c => algebraMap ℚ AQField c *
      genusVariable ^ (2 * gj.1) * ((AQField.a ^ gj.2 : AQFieldˣ) : AQField) := by
  have hq : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 1) = AQField.q := rfl
  have ha : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 0) = AQField.a := rfl
  have hzq : genusVariable * (AQField.q : AQField) = (AQField.q : AQField) ^ 2 - 1 := by
    rw [genusVariable, sub_mul, Units.inv_mul, sq]
  have hu (m k : ℕ) : ¬ (X 1 - 1 : MvPolynomial (Fin 2) ℚ) ∣ X 1 ^ m * X 0 ^ k := by
    rintro ⟨s, hs⟩
    have h' := congrArg (eval fun _ => (1 : ℚ)) hs
    simp at h'
  have hne (r : MvPolynomial (Fin 2) ℚ) (hr : ¬ (X 1 - 1 : MvPolynomial (Fin 2) ℚ) ∣ r) :
      algebraMap (MvPolynomial (Fin 2) ℚ) AQField r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField)).2
      fun h => hr (by rw [h]; exact dvd_zero _)
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℤ, ∀ (g : ℕ) (j : ℤ), N (g, j) ≠ 0 → j ∈ J :=
    ⟨N.support.image Prod.snd, fun g j h =>
      Finset.mem_image.2 ⟨(g, j), Finsupp.mem_support_iff.2 h, rfl⟩⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ (g : ℕ) (j : ℤ), N (g, j) ≠ 0 → g < M :=
    ⟨N.support.sup Prod.fst + 1, fun g j h => by
      have h' : g ≤ N.support.sup Prod.fst :=
        Finset.le_sup (f := Prod.fst) (show (g, j) ∈ N.support from Finsupp.mem_support_iff.2 h)
      omega⟩
  have hc (g : ℕ) : (finsum fun j : ℤ => algebraMap ℚ AQField (N (g, j)) *
      ((AQField.a ^ j : AQFieldˣ) : AQField)) = ∑ j ∈ J, algebraMap ℚ AQField (N (g, j)) *
        ((AQField.a ^ j : AQFieldˣ) : AQField) := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro j hj
    exact Finset.mem_coe.2 (hJ g j fun h => Function.mem_support.1 hj (by simp [h]))
  have hS (G : ℕ) : ∑ g ∈ Finset.range (G + M), (∑ j ∈ J, algebraMap ℚ AQField (N (g, j)) *
      ((AQField.a ^ j : AQFieldˣ) : AQField)) * genusVariable ^ (2 * g) =
      N.sum fun gj c => algebraMap ℚ AQField c * genusVariable ^ (2 * gj.1) *
        ((AQField.a ^ gj.2 : AQFieldˣ) : AQField) := by
    have hs : N.support ⊆ Finset.range (G + M) ×ˢ J := by
      rintro ⟨g, j⟩ h
      have h' := Finsupp.mem_support_iff.1 h
      exact Finset.mem_product.2
        ⟨Finset.mem_range.2 ((hM g j h').trans_le (Nat.le_add_left M G)), hJ g j h'⟩
    refine Eq.trans ?_ (Finsupp.sum_of_support_subset N hs _ (fun _ _ => by simp)).symm
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _
  constructor
  · rintro ⟨-, h⟩
    simp only [hc] at h
    obtain ⟨p, r, hr, h0⟩ := h (0 + M)
    rw [hS] at h0
    suffices hp : p = 0 by rw [h0, hp, map_zero, zero_div, mul_zero, add_zero]
    refine eq_zero_of_forall_pow_dvd fun n => ?_
    obtain ⟨p', r', hr', h1⟩ := h (n + M)
    rw [hS, h0] at h1
    have h2 := add_left_cancel h1
    rw [show 2 * (n + M) = 2 * (0 + M) + 2 * n by ring, pow_add _ (2 * (0 + M)) (2 * n),
      mul_assoc] at h2
    have h3 := mul_left_cancel₀ (pow_ne_zero _ genusVariable_ne_zero) h2
    rw [← mul_div_assoc, div_eq_div_iff (hne r hr) (hne r' hr')] at h3
    have h4 : p * (r' * X 1 ^ (2 * n)) = (X 1 ^ 2 - 1) ^ (2 * n) * (p' * r) := by
      refine IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField ?_
      simp only [map_mul, map_pow, map_sub, map_one, hq]
      rw [← hzq, mul_pow]
      linear_combination (AQField.q : AQField) ^ (2 * n) * h3
    have h5 : (X 1 - 1 : MvPolynomial (Fin 2) ℚ) ∣ X 1 ^ 2 - 1 := ⟨X 1 + 1, by ring⟩
    have h6 : (X 1 - 1 : MvPolynomial (Fin 2) ℚ) ^ (2 * n) ∣ p * (r' * X 1 ^ (2 * n)) := by
      rw [h4]
      exact (pow_dvd_pow_of_dvd h5 _).mul_right _
    have h7 : ¬ (X 1 - 1 : MvPolynomial (Fin 2) ℚ) ∣ r' * X 1 ^ (2 * n) := fun h' =>
      (prime_X_sub_one.dvd_or_dvd h').elim hr' fun h'' => hu (2 * n) 0 (h''.mul_right _)
    exact (pow_dvd_pow _ (by omega : n ≤ 2 * n)).trans
      (prime_X_sub_one.pow_dvd_of_dvd_mul_right (2 * n) h7 h6)
  · intro h
    refine ⟨fun g => J.finite_toSet.subset fun j hj => Finset.mem_coe.2 (hJ g j hj), fun G => ?_⟩
    obtain ⟨Q, hQ, hT⟩ : ∃ Q ∈ genusExpansions ⊤, Q * genusVariable ^ 2 =
        ∑ k ∈ Finset.range M, (∑ j ∈ J, algebraMap ℚ AQField (N (G + k, j)) *
          ((AQField.a ^ j : AQFieldˣ) : AQField)) * genusVariable ^ (2 * k) := by
      refine ⟨∑ k ∈ Finset.range M, ∑ j ∈ J, algebraMap ℚ AQField (N (G + k, j)) *
        genusVariable ^ (2 * k - 2 : ℤ) * ((AQField.a ^ j : AQFieldˣ) : AQField),
        AddSubgroup.sum_mem _ fun k _ => AddSubgroup.sum_mem _ fun j _ =>
          AddSubgroup.subset_closure ⟨N (G + k, j), AddSubgroup.mem_top _, k, j, rfl⟩, ?_⟩
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← zpow_mul_sq k]
      ring
    obtain ⟨m, n, p, hp, -⟩ := exists_polynomial hQ
    refine ⟨p, X 1 ^ (2 * m) * X 0 ^ n, hu _ _, ?_⟩
    have hr : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 1 ^ (2 * m) * X 0 ^ n) =
        (AQField.q : AQField) ^ (2 * m) * (AQField.a : AQField) ^ n := by
      simp only [map_mul, map_pow, hq, ha]
    have hqa : (AQField.q : AQField) ^ (2 * m) * (AQField.a : AQField) ^ n ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (pow_ne_zero _ (Units.ne_zero _))
    simp only [hc]
    rw [hr, ← hp, mul_div_cancel_right₀ _ hqa, hT, h, ← hS G, Finset.sum_range_add,
      Finset.mul_sum, add_right_inj]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- The conjecture of Labastida, Mariño, Ooguri and Vafa for one function: it has BPS numbers in `A`,
almost all zero, exactly when it is a genus expansion over `A`. -/
theorem exists_isBPSNumbers_iff :
    (∃ N : ℕ × ℤ →₀ ℚ, IsBPSNumbers P N ∧ ∀ gj, N gj ∈ A) ↔ P ∈ genusExpansions A := by
  rw [mem_genusExpansions_iff]
  refine exists_congr fun N => and_comm.trans (and_congr_right fun _ => ?_)
  rw [isBPSNumbers_iff, ← mul_left_inj' (pow_ne_zero 2 genusVariable_ne_zero) (a := P), Finsupp.sum,
    Finsupp.sum, Finset.sum_mul]
  refine Eq.congr_right (Finset.sum_congr rfl fun gj _ => ?_)
  rw [← zpow_mul_sq]
  ring

/-- The half of `z⁻²` is no genus expansion over the integers. -/
theorem half_notMem :
    2⁻¹ / genusVariable ^ 2 ∉ genusExpansions (AddSubgroup.zmultiples 1) := by
  intro h
  obtain ⟨m, n, p, h1, h2, -⟩ := exists_polynomial h
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 genusVariable_ne_zero)] at h1
  obtain rfl : C 2⁻¹ * (X 1 ^ (2 * m) * X 0 ^ n) = p := by
    refine IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField ((Eq.trans ?_ h1))
    rw [map_mul, map_mul, map_pow, map_pow]
    refine congrArg (· * _) ?_
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, map_inv₀, map_ofNat]
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h2
  have hk' : (k : ℚ) = 2⁻¹ := by simpa using hk
  have h2k : ((2 * k : ℤ) : ℚ) = (1 : ℤ) := by
    push_cast
    rw [hk']
    norm_num
  have := Int.cast_injective h2k
  omega

/-- The odd powers of `z` are no genus expansions, even over the rational numbers. -/
theorem genusVariable_pow_notMem {k : ℕ} (hk : Odd k) : genusVariable ^ k ∉ genusExpansions ⊤ := by
  intro h
  obtain ⟨m, n, p, h1, -, h3⟩ := exists_polynomial h
  have hz : genusVariable * (AQField.q : AQField) = (AQField.q : AQField) ^ 2 - 1 := by
    rw [genusVariable, sub_mul, Units.inv_mul, sq]
  rw [← pow_add] at h1
  replace hk : Odd (k + 2) := hk.add_even even_two
  generalize k + 2 = k at h1 hk
  have hp : p * X 1 ^ k = (X 1 ^ 2 - 1) ^ k * (X 1 ^ (2 * m) * X 0 ^ n) := by
    refine IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField ?_
    rw [map_mul, ← h1]
    simp only [map_mul, map_pow, map_sub, map_one]
    change _ * (AQField.q : AQField) ^ k = ((AQField.q : AQField) ^ 2 - 1) ^ k * _
    rw [← hz, mul_pow, mul_right_comm]
    rfl
  have e1 := congrArg (eval ![1, 2]) hp
  have e2 := congrArg (eval ![1, -2]) hp
  simp only [map_mul, map_pow, map_sub, map_one, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, mul_one, pow_mul, neg_sq, h3] at e1 e2
  rw [← e1, hk.neg_pow, mul_neg, neg_eq_self] at e2
  rw [e2] at e1
  norm_num at e1

end Published2.GenusExpansion.Sanity

import Canon.Other.Proofs.Lemmas.QuantumGroup.Scattering.RankTwo
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Layers along one axis and the wall of a mutable index

A layer consists of the degrees `n + t e_k`. Multiplication by the wall of `k` is in each layer
multiplication by a rescaled power series, so conjugation by it is in each layer multiplication by
a palindromic polynomial of degree `|σ|`, where `σ` is the entry at `k` of the exponent `B n`.

## Main results

* `Canon.QuantumSeed.axisLayer_eq_mul_wallPolynomial`;
* `Canon.QuantumSeed.reflect_wallPolynomial`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset PowerSeries

variable {ι : Type*} [Fintype ι] {ex : Finset ι} (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ) (k : ex)

open Classical in
/-- The sum of the degrees off the axis of `k`. -/
def offAxisDegree : (ex →₀ ℕ) →+ ℕ where
  toFun n := ∑ j ∈ univ.erase k, n j
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

open Classical in
omit [Fintype ι] in
lemma offAxisDegree_apply (n : ex →₀ ℕ) : offAxisDegree k n = ∑ j ∈ univ.erase k, n j := rfl

/-- The bound `∑ max (r j) 0 * n j` on the degree along the axis. -/
def axisBound (r : ex → ℤ) : (ex →₀ ℕ) →+ ℕ where
  toFun n := ∑ j, (r j).toNat * n j
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]

omit [Fintype ι] in
lemma axisBound_apply (r : ex → ℤ) (n : ex →₀ ℕ) :
    axisBound r n = ∑ j, (r j).toNat * n j := rfl

/-- The degrees whose entry at `k` is at most the bound of the rest. -/
def boundedDegrees (r : ex → ℤ) : AddSubmonoid (ex →₀ ℕ) where
  carrier := {n | n k ≤ axisBound r n}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Finsupp.add_apply, map_add] at ha hb ⊢
    omega

omit [Fintype ι] in
lemma mem_boundedDegrees {r : ex → ℤ} {n : ex →₀ ℕ} :
    n ∈ boundedDegrees k r ↔ n k ≤ axisBound r n := Iff.rfl

omit [Fintype ι] in
lemma axisBound_single (r : ex → ℤ) (j : ex) (l : ℕ) :
    axisBound r (Finsupp.single j l) = (r j).toNat * l := by
  classical
  simp [axisBound_apply, Finsupp.single_apply]

omit [Fintype ι] in
lemma axisBound_single_eq_zero {k : ex} {r : ex → ℤ} (hr : r k = 0) (t : ℕ) :
    axisBound r (Finsupp.single k t) = 0 := by
  simp [axisBound_single, hr]

omit [Fintype ι] in
lemma offAxisDegree_single (t : ℕ) : offAxisDegree k (Finsupp.single k t) = 0 := by
  classical
  rw [offAxisDegree_apply]
  exact Finset.sum_eq_zero fun j hj => Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj)

omit [Fintype ι] in
lemma offAxisDegree_eq_zero {n : ex →₀ ℕ} :
    offAxisDegree k n = 0 ↔ n = Finsupp.single k (n k) := by
  classical
  refine ⟨fun h => ?_, fun h => by rw [h, offAxisDegree_single]⟩
  rw [offAxisDegree_apply, Finset.sum_eq_zero_iff] at h
  ext j
  rcases eq_or_ne j k with rfl | hj
  · simp
  · rw [Finsupp.single_eq_of_ne hj]; exact h j (by simp [hj])

/-- The coefficients of a series in the degrees `n + t e_k`. -/
def axisLayer (n : ex →₀ ℕ) (f : (ex →₀ ℕ) → RatFunc ℚ) : PowerSeries (RatFunc ℚ) :=
  PowerSeries.mk fun t => f (n + Finsupp.single k t)

omit [Fintype ι] in
lemma coeff_axisLayer (n : ex →₀ ℕ) (f : (ex →₀ ℕ) → RatFunc ℚ) (t : ℕ) :
    coeff t (axisLayer k n f) = f (n + Finsupp.single k t) :=
  coeff_mk _ _

lemma seriesPairing_single_layer (hΛ : ∀ i j, Λ i j = -Λ j i) (n : ex →₀ ℕ) (l t : ℕ) :
    seriesPairing B Λ (Finsupp.single k l) (seriesExponent B (n + Finsupp.single k t)) =
      (l : ℤ) * seriesPairing B Λ (Finsupp.single k 1) (seriesExponent B n) := by
  rw [seriesExponent_add, seriesPairing_add_right, seriesPairing_single_exponent B Λ k hΛ,
    add_zero, seriesPairing_single]

open Classical in
/-- A factor on the right living on the axis acts in a layer by its rescaled power series. -/
lemma axisLayer_mul_axis (hΛ : ∀ i j, Λ i j = -Λ j i) {n : ex →₀ ℕ} (hn : n k = 0)
    {E : (ex →₀ ℕ) → RatFunc ℚ} (hE : ∀ p, E p ≠ 0 → p = Finsupp.single k (p k))
    (f : (ex →₀ ℕ) → RatFunc ℚ) :
    axisLayer k n (seriesMul B Λ f E) = axisLayer k n f *
      rescale ((qUnit ^ seriesPairing B Λ (Finsupp.single k 1) (seriesExponent B n) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) (axisSeries k E) := by
  ext t
  rw [coeff_axisLayer, PowerSeries.coeff_mul, seriesMul]
  refine (Finset.sum_bij_ne_zero (fun p _ _ => (n + Finsupp.single k p.1, Finsupp.single k p.2))
    (fun p hp _ => ?_) (fun p _ _ q _ _ h => ?_) (fun p hp hne => ?_) fun p hp _ => ?_).symm
  · rw [mem_antidiagonal] at hp ⊢
    rw [add_assoc, ← Finsupp.single_add, hp]
  · simp only [Prod.mk.injEq, add_right_inj] at h
    exact Prod.ext (Finsupp.single_injective k h.1) (Finsupp.single_injective k h.2)
  · rw [mem_antidiagonal] at hp
    have h2 : p.2 = Finsupp.single k (p.2 k) := hE _ fun h => hne (by rw [h, mul_zero])
    have ht : p.1 k + p.2 k = t := by simpa [hn] using congrArg (fun q => q k) hp
    have h1 : p.1 = n + Finsupp.single k (p.1 k) := by
      apply add_right_cancel (b := p.2)
      rw [hp, add_assoc]
      conv_rhs => arg 2; arg 2; rw [h2]
      rw [← Finsupp.single_add, ht]
    refine ⟨(p.1 k, p.2 k), mem_antidiagonal.2 ht, ?_, Prod.ext h1.symm h2.symm⟩
    rw [coeff_axisLayer, coeff_rescale, coeff_axisSeries, ← h1, ← h2]
    exact mul_ne_zero (fun h => hne (by rw [h, mul_zero, zero_mul]))
      (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) fun h => hne (by rw [h, mul_zero]))
  · rw [coeff_axisLayer, coeff_rescale, coeff_axisSeries, seriesPairing_single_layer B Λ k hΛ,
      mul_comm (p.2 : ℤ), zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    ring

open Classical in
/-- A factor on the left living on the axis acts in a layer by the inversely rescaled series. -/
lemma axisLayer_axis_mul (hΛ : ∀ i j, Λ i j = -Λ j i) {n : ex →₀ ℕ} (hn : n k = 0)
    {E : (ex →₀ ℕ) → RatFunc ℚ} (hE : ∀ p, E p ≠ 0 → p = Finsupp.single k (p k))
    (f : (ex →₀ ℕ) → RatFunc ℚ) :
    axisLayer k n (seriesMul B Λ E f) = axisLayer k n f *
      rescale ((qUnit ^ (-seriesPairing B Λ (Finsupp.single k 1) (seriesExponent B n)) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) (axisSeries k E) := by
  ext t
  rw [coeff_axisLayer, PowerSeries.coeff_mul, seriesMul]
  refine (Finset.sum_bij_ne_zero (fun p _ _ => (Finsupp.single k p.2, n + Finsupp.single k p.1))
    (fun p hp _ => ?_) (fun p _ _ q _ _ h => ?_) (fun p hp hne => ?_) fun p hp _ => ?_).symm
  · rw [mem_antidiagonal] at hp ⊢
    rw [add_left_comm, ← Finsupp.single_add, add_comm p.2, hp]
  · simp only [Prod.mk.injEq, add_right_inj] at h
    exact Prod.ext (Finsupp.single_injective k h.2) (Finsupp.single_injective k h.1)
  · rw [mem_antidiagonal] at hp
    have h1 : p.1 = Finsupp.single k (p.1 k) := hE _ fun h => hne (by rw [h, mul_zero, zero_mul])
    have ht : p.1 k + p.2 k = t := by simpa [hn] using congrArg (fun q => q k) hp
    have h2 : p.2 = n + Finsupp.single k (p.2 k) := by
      apply add_left_cancel (a := p.1)
      rw [hp, add_left_comm]
      conv_rhs => arg 2; arg 1; rw [h1]
      rw [← Finsupp.single_add, ht]
    refine ⟨(p.2 k, p.1 k), mem_antidiagonal.2 (by omega), ?_, Prod.ext h1.symm h2.symm⟩
    rw [coeff_axisLayer, coeff_rescale, coeff_axisSeries, ← h1, ← h2]
    exact mul_ne_zero (fun h => hne (by rw [h, mul_zero]))
      (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _))
        fun h => hne (by rw [h, mul_zero, zero_mul]))
  · rw [coeff_axisLayer, coeff_rescale, coeff_axisSeries,
      seriesPairing_exponent_comm B Λ hΛ (n + _), seriesPairing_single_layer B Λ k hΛ,
      show -((p.2 : ℤ) * seriesPairing B Λ (Finsupp.single k 1) (seriesExponent B n)) =
        -seriesPairing B Λ (Finsupp.single k 1) (seriesExponent B n) * (p.2 : ℤ) by ring,
      zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    ring

/-! ### The polynomial of a conjugation by the wall -/

/-- The product of the `1 + u ^ (2 i + 1 - s) X` for `i < s`. -/
def wallPolynomial (u : (RatFunc ℚ)ˣ) (s : ℕ) : Polynomial (RatFunc ℚ) :=
  ∏ i ∈ range s,
    (1 + Polynomial.C ((u ^ (2 * (i : ℤ) + 1 - s) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * Polynomial.X)

lemma natDegree_wallPolynomial_le (u : (RatFunc ℚ)ˣ) (s : ℕ) :
    (wallPolynomial u s).natDegree ≤ s := by
  refine (Polynomial.natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans
    (by simp))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

lemma reflect_prod_one_add (r : ℕ → RatFunc ℚ) (s : ℕ) :
    (∏ i ∈ range s, (1 + Polynomial.C (r i) * Polynomial.X)).reflect s =
      ∏ i ∈ range s, (Polynomial.X + Polynomial.C (r i)) := by
  induction s with
  | zero => simp [Polynomial.reflect_one]
  | succ s ih =>
    have h1 : ∀ i, (1 + Polynomial.C (r i) * Polynomial.X).natDegree ≤ 1 := fun i =>
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    have hs : (∏ i ∈ range s, (1 + Polynomial.C (r i) * Polynomial.X)).natDegree ≤ s :=
      (Polynomial.natDegree_prod_le _ _).trans
        ((sum_le_card_nsmul _ _ 1 fun i _ => h1 i).trans (by simp))
    rw [prod_range_succ, prod_range_succ, Polynomial.reflect_mul _ _ hs (h1 s), ih]
    congr 1
    rw [Polynomial.reflect_add, Polynomial.reflect_one,
      show Polynomial.C (r s) * Polynomial.X = Polynomial.C (r s) * Polynomial.X ^ 1 by
        rw [pow_one],
      Polynomial.reflect_C_mul_X_pow]
    simp [Polynomial.revAt_le]

/-- The polynomial of the wall is palindromic. -/
theorem reflect_wallPolynomial (u : (RatFunc ℚ)ˣ) (s : ℕ) :
    (wallPolynomial u s).reflect s = wallPolynomial u s := by
  set e : ℕ → ℤ := fun i => 2 * (i : ℤ) + 1 - s with he
  have hflip : ∀ i ∈ range s, e (s - 1 - i) = -e i := fun i hi => by
    simp only [mem_range] at hi
    simp only [he]
    omega
  have hsum : ∑ i ∈ range s, e i = 0 := by
    have h := sum_range_reflect e s
    rw [sum_congr rfl hflip, sum_neg_distrib] at h
    omega
  show (∏ i ∈ range s, (1 + Polynomial.C ((u ^ e i : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
    Polynomial.X)).reflect s =
      ∏ i ∈ range s, (1 + Polynomial.C ((u ^ e i : (RatFunc ℚ)ˣ) : RatFunc ℚ) * Polynomial.X)
  rw [reflect_prod_one_add]
  have hfac : ∀ i ∈ range s,
      (Polynomial.X + Polynomial.C ((u ^ e i : (RatFunc ℚ)ˣ) : RatFunc ℚ)) =
        Polynomial.C ((u ^ e i : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
          (1 + Polynomial.C ((u ^ e (s - 1 - i) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * Polynomial.X) :=
    fun i hi => by
      rw [hflip i hi, mul_add, mul_one, ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add]
      simp [add_comm]
  have hprod : ∀ t : Finset ℕ, ∏ i ∈ t, u ^ e i = u ^ ∑ i ∈ t, e i := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add]
  rw [prod_congr rfl hfac, prod_mul_distrib, ← map_prod,
    show (∏ i ∈ range s, ((u ^ e i : (RatFunc ℚ)ˣ) : RatFunc ℚ)) = 1 by
      rw [← Units.coe_prod, hprod, hsum]; simp, map_one, one_mul]
  exact prod_range_reflect
    (fun i => 1 + Polynomial.C ((u ^ e i : (RatFunc ℚ)ˣ) : RatFunc ℚ) * Polynomial.X) s

/-- A series with the functional equation of the wall, rescaled by `u^s` and by `u^-s`. -/
theorem rescale_eq_wallPolynomial_mul {G : PowerSeries (RatFunc ℚ)} (u : (RatFunc ℚ)ˣ)
    (hG : rescale ((u : RatFunc ℚ) ^ 2) G = (1 + PowerSeries.C (u : RatFunc ℚ) * X) * G) (s : ℕ) :
    rescale ((u ^ (s : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) G =
      (wallPolynomial u s : PowerSeries (RatFunc ℚ)) *
        rescale ((u ^ (-(s : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) G := by
  have key : ∀ (m : ℕ) (r : ℤ), rescale ((u ^ (r + 2 * m) : (RatFunc ℚ)ˣ) : RatFunc ℚ) G =
      (∏ i ∈ range m, (1 + PowerSeries.C ((u ^ (r + 2 * i + 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        X)) * rescale ((u ^ r : (RatFunc ℚ)ˣ) : RatFunc ℚ) G := by
    intro m r
    have hC : ∀ a b : RatFunc ℚ, rescale a (PowerSeries.C b) = PowerSeries.C b := fun a b => by
      ext l
      rw [coeff_rescale, PowerSeries.coeff_C]
      split_ifs with h <;> simp [h]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show r + 2 * ((m + 1 : ℕ) : ℤ) = 2 + (r + 2 * m) by push_cast; ring, zpow_add,
        Units.val_mul, ← rescale_rescale, zpow_ofNat, Units.val_pow_eq_pow_val, hG,
        map_mul, ih, prod_range_succ, map_add, map_one, map_mul, rescale_X, hC,
        zpow_add u (r + 2 * (m : ℤ)) 1, zpow_one, Units.val_mul, map_mul]
      ring
  have h := key s (-(s : ℤ))
  rw [show -(s : ℤ) + 2 * s = s by ring] at h
  rw [h, wallPolynomial, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [map_add, map_one, map_mul]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  rw [show 2 * (i : ℤ) + 1 - s = -(s : ℤ) + 2 * i + 1 by ring]

end Canon.QuantumSeed

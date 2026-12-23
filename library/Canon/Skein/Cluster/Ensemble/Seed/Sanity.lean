import Canon.Skein.Cluster.Ensemble.Seed
import Canon.Lemmas.AlgebraicGeometry.PlaneMinusOrigin

/-!
# Tests for feeds and the cluster `A`- and `X`-mutations

Examples (`A₂`, `B₂`, `A₃`), computed values and the first properties of
`ClusterAlgebra.Feed`, `ClusterAlgebra.Feed.mutateACluster`,
`ClusterAlgebra.Feed.mutateXCluster`, `ClusterAlgebra.Feed.relabel` and
`ClusterAlgebra.Feed.ClusterEquivalent`.
-/

namespace ClusterAlgebra.Feed.Sanity

open ClusterAlgebra

variable {I : Type*} [Fintype I]

/-! ### Feeds -/

/-- The feed of type `A₂`: `ε = (0 1; -1 0)`, `d = (1, 1)`. -/
def a2 : Feed (Fin 2) := ⟨!![0, 1; -1, 0], ![1, 1], by decide, by decide⟩

/-- The feed of type `B₂`: `ε = (0 1; -2 0)`, `d = (2, 1)`; its matrix is not skew-symmetric. -/
def b2 : Feed (Fin 2) := ⟨!![0, 1; -2, 0], ![2, 1], by decide, by decide⟩

/-- The feed of type `A₃` with the linear orientation `0 → 1 → 2`. -/
def a3 : Feed (Fin 3) := ⟨!![0, 1, 0; -1, 0, 1; 0, -1, 0], ![1, 1, 1], by decide, by decide⟩

/-- The diagonal of the exchange matrix of a feed vanishes. -/
theorem ε_self (i : Feed I) (a : I) : i.ε a a = 0 := by
  have h := i.skew a a
  have hd := i.d_pos a
  have h2 : i.ε a a * i.d a = 0 := by linarith
  exact (mul_eq_zero.1 h2).resolve_right hd.ne'

/-- The exchange matrix of a feed is sign-skew-symmetric: `sgn ε_ab = - sgn ε_ba`. -/
theorem sign_ε_swap (i : Feed I) (a b : I) : (i.ε a b).sign = -(i.ε b a).sign := by
  have h := i.skew a b
  have ha := i.d_pos a
  have hb := i.d_pos b
  have h1 : (i.ε a b * i.d a).sign = (-(i.ε b a * i.d b)).sign := by rw [h]
  rwa [Int.sign_mul, Int.sign_neg, Int.sign_mul, Int.sign_eq_one_of_pos ha,
    Int.sign_eq_one_of_pos hb, mul_one, mul_one] at h1

/-- With all multipliers equal, the exchange matrix of a feed is skew-symmetric. -/
theorem ε_swap_of_d_eq (i : Feed I) (a b : I) (h : i.d a = i.d b) : i.ε a b = -i.ε b a := by
  have hs := i.skew a b
  have hb := i.d_pos b
  rw [h, ← neg_mul] at hs
  exact mul_right_cancel₀ hb.ne' hs

/-- No feed on two indices has the symmetric exchange matrix `(0 1; 1 0)`. -/
theorem not_exists_feed_symmetric : ¬∃ i : Feed (Fin 2), i.ε = !![0, 1; 1, 0] := by
  rintro ⟨i, hi⟩
  have h := sign_ε_swap i 0 1
  rw [hi] at h
  revert h
  decide

/-- The `B₂` matrix with both multipliers `1` is not a feed: the multipliers of a feed with
`ε = (0 1; -2 0)` satisfy `d₀ = 2 d₁`. -/
theorem b2_d_of_ε (i : Feed (Fin 2)) (hi : i.ε = !![0, 1; -2, 0]) : i.d 0 = 2 * i.d 1 := by
  have h := i.skew 0 1
  rw [hi] at h
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  linarith

/-! ### The `A`-mutation -/

variable [DecidableEq I] {K : Type*} [Field K]

/-- Off the direction `k` the coordinates are unchanged: `μ_k^* A'_a = A_a`. -/
theorem mutateACluster_apply_of_ne (i : Feed I) (k a : I) (x : I → K) (ha : a ≠ k) :
    i.mutateACluster k x a = x a := by
  rw [Feed.mutateACluster, Function.update_of_ne ha]

/-- A natural power with exponent the positive part of `e` is `y ^ e` if `0 < e`, else
`1`. -/
theorem pow_toNat (y : K) (e : ℤ) : y ^ e.toNat = if 0 < e then y ^ e else 1 := by
  split_ifs with he
  · rw [← zpow_natCast, Int.toNat_of_nonneg he.le]
  · rw [Int.toNat_of_nonpos (not_lt.1 he), pow_zero]

/-- The exchange relation in its printed form:
`A_k · μ_k^* A'_k = ∏_{ε_kb > 0} A_b^{ε_kb} + ∏_{ε_kb < 0} A_b^{-ε_kb}` on the torus. -/
theorem mul_mutateACluster_self (i : Feed I) (k : I) (x : I → K) (hx : x k ≠ 0) :
    x k * i.mutateACluster k x k =
      ∏ b ∈ Finset.univ.filter (fun b => 0 < i.ε k b), x b ^ i.ε k b +
        ∏ b ∈ Finset.univ.filter (fun b => i.ε k b < 0), x b ^ (-i.ε k b) := by
  rw [Feed.mutateACluster, Function.update_self, ← mul_assoc, mul_inv_cancel₀ hx, one_mul,
    Finset.prod_filter, Finset.prod_filter]
  congr 1
  · exact Finset.prod_congr rfl fun b _ => pow_toNat _ _
  · exact Finset.prod_congr rfl fun b _ => (pow_toNat _ _).trans (by simp only [Left.neg_pos_iff])

/-- Outside the torus, at `A_k = 0`, the new `k`-coordinate is the stated default `0`. -/
theorem mutateACluster_self_of_eq_zero (i : Feed I) (k : I) (x : I → K) (hx : x k = 0) :
    i.mutateACluster k x k = 0 := by
  rw [Feed.mutateACluster, Function.update_self, hx, inv_zero, zero_mul]

/-- The two monomials of the exchange relation do not involve `A_k`. -/
theorem exchange_sum_update (i : Feed I) (k : I) (x : I → K) (c : K) :
    ∏ b, Function.update x k c b ^ (i.ε k b).toNat +
        ∏ b, Function.update x k c b ^ (-i.ε k b).toNat =
      ∏ b, x b ^ (i.ε k b).toNat + ∏ b, x b ^ (-i.ε k b).toNat := by
  congr 1 <;> refine Finset.prod_congr rfl fun b _ => ?_
  · by_cases hb : b = k
    · subst hb; simp [ε_self]
    · rw [Function.update_of_ne hb]
  · by_cases hb : b = k
    · subst hb; simp [ε_self]
    · rw [Function.update_of_ne hb]

/-- The `A`-mutation is an involution where the exchange sum does not vanish: mutating twice
in the direction `k`, the second time for the mutated feed, gives the coordinates back. -/
theorem mutateACluster_mutateACluster (i : Feed I) (k : I) (x : I → K)
    (hP : ∏ b, x b ^ (i.ε k b).toNat + ∏ b, x b ^ (-i.ε k b).toNat ≠ 0) :
    (i.mutate k).mutateACluster k (i.mutateACluster k x) = x := by
  have hε : ∀ b, (i.mutate k).ε k b = -i.ε k b := fun b => by
    simp [Feed.mutate, Matrix.of_apply]
  have h1 : ∀ y : I → K, (i.mutate k).mutateACluster k y =
      Function.update y k ((y k)⁻¹ *
        (∏ b, y b ^ (i.ε k b).toNat + ∏ b, y b ^ (-i.ε k b).toNat)) := fun y => by
    rw [Feed.mutateACluster]
    simp only [hε, neg_neg]
    rw [add_comm]
  rw [h1, Feed.mutateACluster, Function.update_self, exchange_sum_update, Function.update_idem,
    mul_inv, inv_inv, mul_assoc, inv_mul_cancel₀ hP, mul_one, Function.update_eq_self]

/-- The birational map of the source, by its pullback of coordinates: at the coordinate functions
`A_a` of the split torus over `ℤ`, in `Frac ℤ[A_a]`, the product `A_k · μ_k^* A'_k` is the
exchange binomial, a polynomial with integer coefficients. -/
theorem mul_mutateACluster_generic (i : Feed I) (k : I) :
    algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (MvPolynomial.X k) *
        i.mutateACluster k (fun a => algebraMap (MvPolynomial I ℤ) _ (MvPolynomial.X a)) k =
      algebraMap (MvPolynomial I ℤ) _
        (∏ b ∈ Finset.univ.filter (fun b => 0 < i.ε k b), MvPolynomial.X b ^ (i.ε k b).toNat +
          ∏ b ∈ Finset.univ.filter (fun b => i.ε k b < 0), MvPolynomial.X b ^ (-i.ε k b).toNat) := by
  have hk : algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (MvPolynomial.X k) ≠
      0 := fun h => MvPolynomial.X_ne_zero (R := ℤ) k
    ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective _ _) _ h)
  rw [mul_mutateACluster_self i k (fun a => algebraMap (MvPolynomial I ℤ)
    (FractionRing (MvPolynomial I ℤ)) (MvPolynomial.X a)) hk, map_add, map_prod, map_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun b hb => ?_
  · rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg (Finset.mem_filter.1 hb).2.le]
  · rw [map_pow, ← zpow_natCast,
      Int.toNat_of_nonneg (neg_nonneg.2 (Finset.mem_filter.1 hb).2.le)]

/-! ### Values -/

/-- `A₂`, direction `0`, at `A = (2, 5)`: `A'_0 = (A_1 + 1)/A_0 = 3`. -/
theorem a2_mutateACluster_zero : a2.mutateACluster 0 (![2, 5] : Fin 2 → ℚ) = ![3, 5] := by
  funext a
  fin_cases a <;> simp [Feed.mutateACluster, a2, Fin.prod_univ_two]
  norm_num

/-- `A₂`, direction `1`, at `A = (2, 5)`: `A'_1 = (1 + A_0)/A_1 = 3/5`. -/
theorem a2_mutateACluster_one : a2.mutateACluster 1 (![2, 5] : Fin 2 → ℚ) = ![2, 3 / 5] := by
  funext a
  fin_cases a <;> simp [Feed.mutateACluster, a2, Fin.prod_univ_two]
  norm_num

/-- `B₂`, direction `1`, at `A = (2, 5)`: the row `ε_1b = (-2, 0)` gives
`A'_1 = (1 + A_0²)/A_1 = 1`; the column `ε_b1` would give `3/5`. -/
theorem b2_mutateACluster_one : b2.mutateACluster 1 (![2, 5] : Fin 2 → ℚ) = ![2, 1] := by
  funext a
  fin_cases a <;> simp [Feed.mutateACluster, b2, Fin.prod_univ_two]
  norm_num

/-- `B₂`, direction `0`, at `A = (2, 5)`: the row `ε_0b = (0, 1)` gives
`A'_0 = (A_1 + 1)/A_0 = 3`. -/
theorem b2_mutateACluster_zero : b2.mutateACluster 0 (![2, 5] : Fin 2 → ℚ) = ![3, 5] := by
  funext a
  fin_cases a <;> simp [Feed.mutateACluster, b2, Fin.prod_univ_two]
  norm_num

/-- `A₃`, direction `1`: the exchange relation `A_1 A'_1 = A_2 + A_0`. -/
theorem a3_exchange (x : Fin 3 → K) (hx : x 1 ≠ 0) :
    x 1 * a3.mutateACluster 1 x 1 = x 2 + x 0 := by
  rw [Feed.mutateACluster, Function.update_self, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  simp [a3, Fin.prod_univ_three]

/-- The pentagon: for `A₂`, five alternating mutations starting in the direction `0` exchange
the two coordinates, here at `A = (2, 5)`: `(2,5) ↦ (3,5) ↦ (3,4/5) ↦ (3/5,4/5) ↦ (3/5,2) ↦
(5,2)`. -/
theorem a2_pentagon :
    ((((a2.mutate 0).mutate 1).mutate 0).mutate 1).mutateACluster 0
      ((((a2.mutate 0).mutate 1).mutate 0).mutateACluster 1
        (((a2.mutate 0).mutate 1).mutateACluster 0
          ((a2.mutate 0).mutateACluster 1 (a2.mutateACluster 0 (![2, 5] : Fin 2 → ℚ))))) =
      ![5, 2] := by
  have e1 : (a2.mutate 0).ε = !![0, -1; 1, 0] := by decide
  have e2 : ((a2.mutate 0).mutate 1).ε = !![0, 1; -1, 0] := by decide
  have e3 : (((a2.mutate 0).mutate 1).mutate 0).ε = !![0, -1; 1, 0] := by decide
  have e4 : ((((a2.mutate 0).mutate 1).mutate 0).mutate 1).ε = !![0, 1; -1, 0] := by decide
  rw [a2_mutateACluster_zero]
  have s1 : (a2.mutate 0).mutateACluster 1 (![3, 5] : Fin 2 → ℚ) = ![3, 4 / 5] := by
    funext a
    fin_cases a <;> simp [Feed.mutateACluster, e1, Fin.prod_univ_two]
    norm_num
  have s2 : ((a2.mutate 0).mutate 1).mutateACluster 0 (![3, 4 / 5] : Fin 2 → ℚ) =
      ![3 / 5, 4 / 5] := by
    funext a
    fin_cases a <;> simp [Feed.mutateACluster, e2, Fin.prod_univ_two]
    norm_num
  have s3 : (((a2.mutate 0).mutate 1).mutate 0).mutateACluster 1 (![3 / 5, 4 / 5] : Fin 2 → ℚ) =
      ![3 / 5, 2] := by
    funext a
    fin_cases a <;> simp [Feed.mutateACluster, e3, Fin.prod_univ_two]
    norm_num
  have s4 : ((((a2.mutate 0).mutate 1).mutate 0).mutate 1).mutateACluster 0
      (![3 / 5, 2] : Fin 2 → ℚ) = ![5, 2] := by
    funext a
    fin_cases a <;> simp [Feed.mutateACluster, e4, Fin.prod_univ_two]
    norm_num
  rw [s1, s2, s3, s4]

/-! ### The `X`-mutation -/

/-- In the direction of the mutation the coordinate is inverted: `μ_k^* X'_k = X_k⁻¹`. -/
theorem mutateXCluster_self (i : Feed I) (k : I) (x : I → K) :
    i.mutateXCluster k x k = (x k)⁻¹ := by
  rw [Feed.mutateXCluster, if_pos rfl]

/-- A coordinate `X_a`, `a ≠ k`, with `ε_ak = 0` is unchanged. -/
theorem mutateXCluster_of_eq_zero (i : Feed I) (k a : I) (x : I → K) (ha : a ≠ k)
    (h : i.ε a k = 0) : i.mutateXCluster k x a = x a := by
  rw [Feed.mutateXCluster, if_neg ha, h, neg_zero, zpow_zero, mul_one]

/-- For `ε_ak > 0` the new coordinate is `X_a (1 + X_k⁻¹)^{-ε_ak}`. -/
theorem mutateXCluster_of_pos (i : Feed I) (k a : I) (x : I → K) (h : 0 < i.ε a k) :
    i.mutateXCluster k x a = x a * ((1 + (x k)⁻¹) ^ i.ε a k)⁻¹ := by
  have ha : a ≠ k := fun e => by rw [e, ε_self] at h; exact lt_irrefl _ h
  rw [Feed.mutateXCluster, if_neg ha, Int.sign_eq_one_of_pos h, zpow_neg, zpow_neg, zpow_one]

/-- For `ε_ak < 0` the new coordinate is `X_a (1 + X_k)^{-ε_ak}`, a polynomial in the old
coordinates. -/
theorem mutateXCluster_of_neg (i : Feed I) (k a : I) (x : I → K) (h : i.ε a k < 0) :
    i.mutateXCluster k x a = x a * (1 + x k) ^ (-i.ε a k).toNat := by
  have ha : a ≠ k := fun e => by rw [e, ε_self] at h; exact lt_irrefl _ h
  rw [Feed.mutateXCluster, if_neg ha, Int.sign_eq_neg_one_of_neg h, neg_neg, zpow_one,
    ← zpow_natCast, Int.toNat_of_nonneg (neg_nonneg.2 h.le)]

/-- Outside the torus, at `X_k = 0`, the new `k`-coordinate is the stated default `0`. -/
theorem mutateXCluster_self_of_eq_zero (i : Feed I) (k : I) (x : I → K) (hx : x k = 0) :
    i.mutateXCluster k x k = 0 := by
  rw [mutateXCluster_self, hx, inv_zero]

/-- The `X`-mutation is an involution where `X_k` and `1 + X_k` do not vanish: mutating twice in
the direction `k`, the second time for the mutated feed, gives the coordinates back. -/
theorem mutateXCluster_mutateXCluster (i : Feed I) (k : I) (x : I → K) (hk : x k ≠ 0)
    (hk1 : 1 + x k ≠ 0) : (i.mutate k).mutateXCluster k (i.mutateXCluster k x) = x := by
  funext a
  by_cases ha : a = k
  · subst ha
    rw [mutateXCluster_self, mutateXCluster_self, inv_inv]
  · have hε : (i.mutate k).ε a k = -i.ε a k := by simp [Feed.mutate, Matrix.of_apply]
    have hu : i.ε a k ≠ 0 → 1 + x k ^ (-(i.ε a k).sign) ≠ 0 := fun h0 => by
      rcases lt_or_gt_of_ne h0 with h | h
      · rw [Int.sign_eq_neg_one_of_neg h, neg_neg, zpow_one]
        exact hk1
      · rw [Int.sign_eq_one_of_pos h, zpow_neg, zpow_one]
        intro h1
        apply hk1
        have : (1 + (x k)⁻¹) * x k = 0 := by rw [h1, zero_mul]
        rw [add_mul, one_mul, inv_mul_cancel₀ hk] at this
        rw [add_comm]
        exact this
    rw [Feed.mutateXCluster, if_neg ha, mutateXCluster_self, hε, Feed.mutateXCluster, if_neg ha,
      Int.sign_neg, neg_neg, neg_neg, inv_zpow', mul_assoc]
    by_cases h0 : i.ε a k = 0
    · rw [h0, neg_zero, zpow_zero, mul_one, mul_one]
    · rw [← zpow_add₀ (hu h0), neg_add_cancel, zpow_zero, mul_one]

/-! ### Values of the `X`-mutation -/

/-- `A₂`, direction `0`, at `X = (2, 5)`: `X'_0 = 1/2` and, as `ε_10 = -1`,
`X'_1 = X_1 (1 + X_0) = 15`. -/
theorem a2_mutateXCluster_zero : a2.mutateXCluster 0 (![2, 5] : Fin 2 → ℚ) = ![1 / 2, 15] := by
  funext a
  fin_cases a <;> simp [Feed.mutateXCluster, a2]
  norm_num

/-- `A₂`, direction `1`, at `X = (2, 5)`: `X'_1 = 1/5` and, as `ε_01 = 1`,
`X'_0 = X_0 (1 + X_1⁻¹)⁻¹ = 5/3`. -/
theorem a2_mutateXCluster_one : a2.mutateXCluster 1 (![2, 5] : Fin 2 → ℚ) = ![5 / 3, 1 / 5] := by
  funext a
  fin_cases a <;> simp [Feed.mutateXCluster, a2]
  norm_num

/-- `B₂`, direction `0`, at `X = (2, 5)`: the column entry `ε_10 = -2` gives
`X'_1 = X_1 (1 + X_0)² = 45`; the row entry `ε_01` would give `15`. -/
theorem b2_mutateXCluster_zero : b2.mutateXCluster 0 (![2, 5] : Fin 2 → ℚ) = ![1 / 2, 45] := by
  funext a
  fin_cases a <;> simp [Feed.mutateXCluster, b2, show Int.sign 2 = 1 from rfl]
  norm_num

/-- `A₃`, direction `1`, at `X = (2, 5, 3)`: `X'_0 = 2 (1 + 1/5)⁻¹ = 5/3`, `X'_1 = 1/5`,
`X'_2 = 3 (1 + 5) = 18`. -/
theorem a3_mutateXCluster_one :
    a3.mutateXCluster 1 (![2, 5, 3] : Fin 3 → ℚ) = ![5 / 3, 1 / 5, 18] := by
  funext a
  fin_cases a <;> simp [Feed.mutateXCluster, a3]
  all_goals norm_num

/-- The pentagon: for `A₂`, five alternating `X`-mutations starting in the direction `0` exchange
the two coordinates, here at `X = (2, 5)`: `(2,5) ↦ (1/2,15) ↦ (8,1/15) ↦ (1/8,3/5) ↦
(1/5,5/3) ↦ (5,2)`. -/
theorem a2_pentagon_x :
    ((((a2.mutate 0).mutate 1).mutate 0).mutate 1).mutateXCluster 0
      ((((a2.mutate 0).mutate 1).mutate 0).mutateXCluster 1
        (((a2.mutate 0).mutate 1).mutateXCluster 0
          ((a2.mutate 0).mutateXCluster 1 (a2.mutateXCluster 0 (![2, 5] : Fin 2 → ℚ))))) =
      ![5, 2] := by
  have e1 : (a2.mutate 0).ε = !![0, -1; 1, 0] := by decide
  have e2 : ((a2.mutate 0).mutate 1).ε = !![0, 1; -1, 0] := by decide
  have e3 : (((a2.mutate 0).mutate 1).mutate 0).ε = !![0, -1; 1, 0] := by decide
  have e4 : ((((a2.mutate 0).mutate 1).mutate 0).mutate 1).ε = !![0, 1; -1, 0] := by decide
  rw [a2_mutateXCluster_zero]
  have s1 : (a2.mutate 0).mutateXCluster 1 (![1 / 2, 15] : Fin 2 → ℚ) = ![8, 1 / 15] := by
    funext a
    fin_cases a <;> simp [Feed.mutateXCluster, e1]
    norm_num
  have s2 : ((a2.mutate 0).mutate 1).mutateXCluster 0 (![8, 1 / 15] : Fin 2 → ℚ) =
      ![1 / 8, 3 / 5] := by
    funext a
    fin_cases a <;> simp [Feed.mutateXCluster, e2]
    norm_num
  have s3 : (((a2.mutate 0).mutate 1).mutate 0).mutateXCluster 1 (![1 / 8, 3 / 5] : Fin 2 → ℚ) =
      ![1 / 5, 5 / 3] := by
    funext a
    fin_cases a <;> simp [Feed.mutateXCluster, e3]
    norm_num
  have s4 : ((((a2.mutate 0).mutate 1).mutate 0).mutate 1).mutateXCluster 0
      (![1 / 5, 5 / 3] : Fin 2 → ℚ) = ![5, 2] := by
    funext a
    fin_cases a <;> simp [Feed.mutateXCluster, e4]
    norm_num
  rw [s1, s2, s3, s4]

/-! ### The `X`-mutation and the `A`-mutation -/

/-- The monomial map `p` from `A`-coordinates to `X`-coordinates of a feed,
`p^* X_a = ∏_b A_b^{ε_ab}`. -/
def monomialMap (i : Feed I) (x : I → K) : I → K := fun a => ∏ b, x b ^ i.ε a b

omit [DecidableEq I] in
/-- `p^* X_k` is the quotient of the two monomials of the exchange relation. -/
theorem monomialMap_self (i : Feed I) (k : I) (x : I → K) (hx : ∀ b, x b ≠ 0) :
    monomialMap i x k =
      (∏ b, x b ^ (i.ε k b).toNat) * (∏ b, x b ^ (-i.ε k b).toNat)⁻¹ := by
  rw [monomialMap, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (hx b)]
  congr 1
  have := Int.toNat_sub_toNat_neg (i.ε k b)
  omega

/-- One factor of `p^* X'_a` for the mutated feed and the mutated `A`-coordinates. -/
theorem mutateACluster_zpow_mutate (i : Feed I) (k a b : I) (x : I → K) (hx : ∀ b, x b ≠ 0)
    (ha : a ≠ k) :
    i.mutateACluster k x b ^ (i.mutate k).ε a b =
      x b ^ i.ε a b * (x b ^ (i.ε k b).toNat) ^ max (i.ε a k) 0 *
          ((x b ^ (-i.ε k b).toNat) ^ max (-i.ε a k) 0)⁻¹ *
        if b = k then (∏ c, x c ^ (i.ε k c).toNat + ∏ c, x c ^ (-i.ε k c).toNat) ^ (-i.ε a k)
        else 1 := by
  by_cases hb : b = k
  · subst hb
    have hε : (i.mutate b).ε a b = -i.ε a b := by simp [Feed.mutate, Matrix.of_apply]
    rw [hε, if_pos rfl, Feed.mutateACluster, Function.update_self, mul_zpow, inv_zpow', neg_neg,
      ε_self]
    simp
  · have hε : (i.mutate k).ε a b = i.ε a b + max (i.ε a k) 0 * max (i.ε k b) 0 -
        max (-i.ε a k) 0 * max (-i.ε k b) 0 := by
      simp [Feed.mutate, Matrix.of_apply, ha, hb]
    rw [hε, if_neg hb, mul_one, mutateACluster_apply_of_ne i k b x hb, ← zpow_natCast,
      ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_neg, ← zpow_add₀ (hx b),
      ← zpow_add₀ (hx b), Int.toNat_eq_max, Int.toNat_eq_max]
    congr 1
    ring

/-- The `X`-mutation and the `A`-mutation are intertwined by the monomial map
`p^* X_a = ∏_b A_b^{ε_ab}` of the feed and of its mutation, on the torus and where the
exchange sum does not vanish: `μ_k^X ∘ p_i = p_{μ_k i} ∘ μ_k^A`.  The exchange matrix of the
new coordinates is thus the mutated one. -/
theorem mutateXCluster_monomialMap (i : Feed I) (k : I) (x : I → K) (hx : ∀ b, x b ≠ 0)
    (hP : ∏ b, x b ^ (i.ε k b).toNat + ∏ b, x b ^ (-i.ε k b).toNat ≠ 0) :
    i.mutateXCluster k (monomialMap i x) = monomialMap (i.mutate k) (i.mutateACluster k x) := by
  have hp : ∏ b, x b ^ (i.ε k b).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hx b)
  have hm : ∏ b, x b ^ (-i.ε k b).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hx b)
  funext a
  by_cases ha : a = k
  · subst ha
    rw [mutateXCluster_self, monomialMap, monomialMap, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    have hε : (i.mutate a).ε a b = -i.ε a b := by simp [Feed.mutate, Matrix.of_apply]
    rw [hε, zpow_neg]
    by_cases hb : b = a
    · subst hb
      rw [ε_self, zpow_zero, zpow_zero]
    · rw [mutateACluster_apply_of_ne i a b x hb]
  · have hR : monomialMap (i.mutate k) (i.mutateACluster k x) a =
        monomialMap i x a * (∏ b, x b ^ (i.ε k b).toNat) ^ max (i.ε a k) 0 *
            ((∏ b, x b ^ (-i.ε k b).toNat) ^ max (-i.ε a k) 0)⁻¹ *
          (∏ c, x c ^ (i.ε k c).toNat + ∏ c, x c ^ (-i.ε k c).toNat) ^ (-i.ε a k) := by
      rw [monomialMap, Finset.prod_congr rfl fun b _ => mutateACluster_zpow_mutate i k a b x hx ha]
      simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_zpow,
        Finset.prod_ite_eq', Finset.mem_univ, if_true, monomialMap]
    rw [hR, Feed.mutateXCluster, if_neg ha, monomialMap_self i k x hx]
    rcases lt_trichotomy (i.ε a k) 0 with h | h | h
    · have e1 : (1 : K) + ((∏ b, x b ^ (i.ε k b).toNat) * (∏ b, x b ^ (-i.ε k b).toNat)⁻¹) =
          (∏ b, x b ^ (i.ε k b).toNat + ∏ b, x b ^ (-i.ε k b).toNat) *
            (∏ b, x b ^ (-i.ε k b).toNat)⁻¹ := by
        rw [add_mul, mul_inv_cancel₀ hm, add_comm]
      rw [Int.sign_eq_neg_one_of_neg h, neg_neg, zpow_one, e1, max_eq_right h.le,
        max_eq_left (neg_nonneg.2 h.le), zpow_zero, mul_one, mul_zpow, inv_zpow]
      ring
    · rw [h, neg_zero, zpow_zero, max_self, zpow_zero, zpow_zero]
      simp
    · have e1 : (1 : K) + ((∏ b, x b ^ (i.ε k b).toNat) * (∏ b, x b ^ (-i.ε k b).toNat)⁻¹) ^
            (-(1 : ℤ)) =
          (∏ b, x b ^ (i.ε k b).toNat + ∏ b, x b ^ (-i.ε k b).toNat) *
            (∏ b, x b ^ (i.ε k b).toNat)⁻¹ := by
        rw [zpow_neg, zpow_one, mul_inv, inv_inv, add_mul, mul_inv_cancel₀ hp, mul_comm]
      rw [Int.sign_eq_one_of_pos h, e1, max_eq_left h.le,
        max_eq_right (neg_nonpos.2 h.le), zpow_zero, inv_one, mul_one, mul_zpow, inv_zpow,
        zpow_neg, zpow_neg, inv_inv]
      ring

/-! ### Relabelling and cluster equivalence -/

/-- The feed with `ε = 0` and `d = (1, 1)` (type `A₁ × A₁`). -/
def a1a1 : Feed (Fin 2) := ⟨0, ![1, 1], by decide, by decide⟩

omit [DecidableEq I] in
/-- The rule of a relabelling: `ε'_{σa σb} = ε_ab`. -/
theorem relabel_ε_apply (σ : Equiv.Perm I) (i : Feed I) (a b : I) :
    (i.relabel σ).ε (σ a) (σ b) = i.ε a b := by
  simp [relabel]

omit [DecidableEq I] in
/-- The rule of a relabelling: `d'_{σa} = d_a`. -/
theorem relabel_d_apply (σ : Equiv.Perm I) (i : Feed I) (a : I) :
    (i.relabel σ).d (σ a) = i.d a := by
  simp [relabel]

omit [DecidableEq I] in
/-- Relabelling by the identity changes nothing. -/
theorem relabel_one (i : Feed I) : i.relabel 1 = i :=
  Feed.ext (Matrix.ext fun _ _ => rfl) (funext fun _ => rfl)

omit [DecidableEq I] in
/-- Relabellings compose as a left action of the permutations of `I`. -/
theorem relabel_relabel (σ τ : Equiv.Perm I) (i : Feed I) :
    (i.relabel σ).relabel τ = i.relabel (τ * σ) :=
  Feed.ext (Matrix.ext fun _ _ => rfl) (funext fun _ => rfl)

/-- The swap carries `B₂` to the feed with `ε = (0 -2; 1 0)`: a different feed. -/
theorem b2_relabel_swap_ε : (b2.relabel (Equiv.swap 0 1)).ε = !![0, -2; 1, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

/-- The swap carries the multipliers `(2, 1)` of `B₂` to `(1, 2)`. -/
theorem b2_relabel_swap_d : (b2.relabel (Equiv.swap 0 1)).d = ![1, 2] := by
  funext a
  fin_cases a <;> rfl

/-- A relabelling that is not an involution: under the rotation `a ↦ a + 1` the arrow `0 → 1` of
`A₃` becomes the arrow `1 → 2`, and `1 → 2` becomes `2 → 0`. -/
theorem a3_relabel_finRotate_ε :
    (a3.relabel (finRotate 3)).ε = !![0, 0, -1; 0, 0, 1; 1, -1, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

omit [DecidableEq I] in
/-- A relabelling fixes the feed exactly when the permutation preserves `ε` and `d`, that is,
when it is an automorphism of the feed. -/
theorem relabel_eq_self_iff (i : Feed I) (σ : Equiv.Perm I) :
    i.relabel σ = i ↔ (∀ a b, i.ε (σ a) (σ b) = i.ε a b) ∧ ∀ a, i.d (σ a) = i.d a := by
  constructor
  · intro h
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · have := congrFun (congrFun (congrArg Feed.ε h) (σ a)) (σ b)
      simpa [Feed.relabel] using this.symm
    · have := congrFun (congrArg Feed.d h) (σ a)
      simpa [Feed.relabel] using this.symm
  · rintro ⟨hε, hd⟩
    refine Feed.ext (Matrix.ext fun a b => ?_) (funext fun a => ?_)
    · simpa [Feed.relabel] using (hε (σ.symm a) (σ.symm b)).symm
    · simpa [Feed.relabel] using (hd (σ.symm a)).symm

/-- The swap is not an automorphism of `A₂`: it reverses the arrow. -/
theorem a2_relabel_swap_ne : a2.relabel (Equiv.swap 0 1) ≠ a2 := by
  intro h
  have := congrFun (congrFun (congrArg Feed.ε h) 0) 1
  revert this
  decide

/-- Mutation commutes with relabelling: `μ_{σk}(σ · i) = σ · μ_k(i)`. -/
theorem relabel_mutate (σ : Equiv.Perm I) (i : Feed I) (k : I) :
    (i.relabel σ).mutate (σ k) = (i.mutate k).relabel σ := by
  refine Feed.ext (Matrix.ext fun a b => ?_) rfl
  have h : ∀ c, c = σ k ↔ σ.symm c = k := fun c => by
    rw [Equiv.symm_apply_eq]
  simp only [mutate, relabel, Matrix.of_apply, Matrix.submatrix_apply, h,
    Equiv.symm_apply_apply]

/-- Mutating twice in the same direction gives the feed back. -/
theorem mutate_mutate (i : Feed I) (k : I) : (i.mutate k).mutate k = i := by
  refine Feed.ext ?_ rfl
  ext a b
  by_cases hc : a = k ∨ b = k
  · simp only [Feed.mutate, Matrix.of_apply, if_pos hc, neg_neg]
  · have ha : a ≠ k := fun h => hc (Or.inl h)
    have hb : b ≠ k := fun h => hc (Or.inr h)
    simp only [Feed.mutate, Matrix.of_apply, ha, hb, or_self, if_false, true_or, or_true,
      if_true, neg_neg]
    ring

/-- `A₃` mutated at the middle index is the oriented triangle: the arrows at `1` are reversed and
an arrow `0 → 2` appears. -/
theorem a3_mutate_one_ε : (a3.mutate 1).ε = !![0, -1, 1; 1, 0, -1; -1, 1, 0] := by decide

/-- `B₂` mutated in the direction `0` has the negated exchange matrix and the same multipliers. -/
theorem b2_mutate_zero : (b2.mutate 0).ε = !![0, -1; 2, 0] ∧ (b2.mutate 0).d = ![2, 1] := by
  decide

/-- Away from the row and column of `k` the printed cases: `ε'_ab = ε_ab` if `ε_ak ε_kb ≤ 0`, and
`ε_ab + |ε_ak| ε_kb` otherwise. -/
theorem mutate_ε_of_ne (i : Feed I) (k : I) {a b : I} (ha : a ≠ k) (hb : b ≠ k) :
    (i.mutate k).ε a b = if i.ε a k * i.ε k b ≤ 0 then i.ε a b
      else i.ε a b + |i.ε a k| * i.ε k b := by
  simp only [mutate, Matrix.of_apply, ha, hb, or_self, if_false]
  rcases le_total 0 (i.ε a k) with h1 | h1 <;> rcases le_total 0 (i.ε k b) with h2 | h2
  · rw [max_eq_left h1, max_eq_left h2, max_eq_right (neg_nonpos.2 h1),
      max_eq_right (neg_nonpos.2 h2), abs_of_nonneg h1]
    split_ifs with h
    · have : i.ε a k * i.ε k b = 0 := le_antisymm h (mul_nonneg h1 h2)
      linear_combination this
    · ring
  · rw [max_eq_right h2, max_eq_right (neg_nonpos.2 h1), mul_zero, zero_mul, add_zero, sub_zero,
      if_pos (mul_nonpos_of_nonneg_of_nonpos h1 h2)]
  · rw [max_eq_right h1, max_eq_right (neg_nonpos.2 h2), mul_zero, zero_mul, add_zero, sub_zero,
      if_pos (mul_nonpos_of_nonpos_of_nonneg h1 h2)]
  · rw [max_eq_right h1, max_eq_right h2, max_eq_left (neg_nonneg.2 h1),
      max_eq_left (neg_nonneg.2 h2), abs_of_nonpos h1]
    split_ifs with h
    · have : i.ε a k * i.ε k b = 0 := le_antisymm h (mul_nonneg_of_nonpos_of_nonpos h1 h2)
      linear_combination -this
    · ring

/-- A feed is cluster equivalent to each of its mutations. -/
theorem clusterEquivalent_mutate (i : Feed I) (k : I) : i.ClusterEquivalent (i.mutate k) :=
  Relation.ReflTransGen.single (Or.inl ⟨k, rfl⟩)

/-- A feed is cluster equivalent to each of its relabellings. -/
theorem clusterEquivalent_relabel (i : Feed I) (σ : Equiv.Perm I) :
    i.ClusterEquivalent (i.relabel σ) :=
  Relation.ReflTransGen.single (Or.inr ⟨σ, rfl⟩)

/-- Cluster equivalence is an equivalence relation: mutations are involutions and relabellings
are invertible, so every cluster transformation can be undone. -/
theorem clusterEquivalent_equivalence : Equivalence (ClusterEquivalent (I := I)) := by
  refine ⟨fun _ => Relation.ReflTransGen.refl, fun {i j} h => ?_, fun h h' => h.trans h'⟩
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine Relation.ReflTransGen.head ?_ ih
    rcases hstep with ⟨k, rfl⟩ | ⟨σ, rfl⟩
    · exact Or.inl ⟨k, (mutate_mutate _ k).symm⟩
    · refine Or.inr ⟨σ⁻¹, ?_⟩
      rw [relabel_relabel, inv_mul_cancel, relabel_one]

/-- A composite of two mutations and a relabelling: `A₃` is cluster equivalent to the feed
obtained by mutating at `0`, then at `1`, then rotating the labels. -/
theorem a3_clusterEquivalent :
    a3.ClusterEquivalent (((a3.mutate 0).mutate 1).relabel (finRotate 3)) :=
  ((clusterEquivalent_mutate a3 0).trans (clusterEquivalent_mutate _ 1)).trans
    (clusterEquivalent_relabel _ _)

/-- `B₂` is cluster equivalent to its relabelling by the swap; no composite of mutations gives
this feed, since mutations keep `d = (2, 1)`. -/
theorem b2_clusterEquivalent_relabel_swap :
    b2.ClusterEquivalent (b2.relabel (Equiv.swap 0 1)) :=
  clusterEquivalent_relabel _ _

/-- Cluster equivalent feeds have the same multipliers up to a permutation of `I`. -/
theorem clusterEquivalent_exists_d_eq {i j : Feed I} (h : i.ClusterEquivalent j) :
    ∃ σ : Equiv.Perm I, j.d = i.d ∘ σ := by
  induction h with
  | refl => exact ⟨1, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨τ, hτ⟩ := ih
    rcases hstep with ⟨k, rfl⟩ | ⟨σ, rfl⟩
    · exact ⟨τ, hτ⟩
    · exact ⟨σ.symm.trans τ, funext fun a => congrFun hτ (σ.symm a)⟩

/-- `A₂` and `B₂` are not cluster equivalent: the multipliers `(1, 1)` and `(2, 1)` differ. -/
theorem not_a2_clusterEquivalent_b2 : ¬a2.ClusterEquivalent b2 := by
  intro h
  obtain ⟨σ, hσ⟩ := clusterEquivalent_exists_d_eq h
  have h0 := congrFun hσ 0
  have key : ∀ a : Fin 2, a2.d a = 1 := by decide
  rw [Function.comp_apply, key] at h0
  revert h0
  decide

/-- Mutations and relabellings keep the zero exchange matrix: a feed with `ε = 0` is cluster
equivalent only to feeds with `ε = 0`. -/
theorem clusterEquivalent_ε_eq_zero {i j : Feed I} (h : i.ClusterEquivalent j) (hi : i.ε = 0) :
    j.ε = 0 := by
  induction h with
  | refl => exact hi
  | tail _ hstep ih =>
    rcases hstep with ⟨k, rfl⟩ | ⟨σ, rfl⟩
    · ext a b
      simp [mutate, ih]
    · ext a b
      simp [relabel, ih]

/-- `A₁ × A₁` and `A₂` have the same multipliers but are not cluster equivalent. -/
theorem not_a1a1_clusterEquivalent_a2 : ¬a1a1.ClusterEquivalent a2 := by
  intro h
  have := congrFun (congrFun (clusterEquivalent_ε_eq_zero h rfl) 0) 1
  revert this
  decide

/-- The printed form of a cluster transformation: the relation generated by printed mutations,
a direction `k` with a bijection `μ` of `I` and the three-case rule for `ε'_{μa μb}`, is cluster
equivalence. No separate automorphism step is needed: for nonempty `I` a relabelling is two
printed mutations in one direction. -/
theorem clusterEquivalent_iff_printedMutations (i j : Feed I) :
    i.ClusterEquivalent j ↔ Relation.ReflTransGen (fun s t : Feed I =>
      ∃ (k : I) (μ : Equiv.Perm I), (∀ a, t.d (μ a) = s.d a) ∧ ∀ a b, t.ε (μ a) (μ b) =
        if a = k ∨ b = k then -s.ε a b
        else if s.ε a k * s.ε k b ≤ 0 then s.ε a b else s.ε a b + |s.ε a k| * s.ε k b) i j := by
  have printed : ∀ (s : Feed I) (k : I) (μ : Equiv.Perm I),
      (∀ a, ((s.mutate k).relabel μ).d (μ a) = s.d a) ∧ ∀ a b,
        ((s.mutate k).relabel μ).ε (μ a) (μ b) =
        if a = k ∨ b = k then -s.ε a b
        else if s.ε a k * s.ε k b ≤ 0 then s.ε a b else s.ε a b + |s.ε a k| * s.ε k b := by
    intro s k μ
    refine ⟨fun a => relabel_d_apply μ _ a, fun a b => ?_⟩
    rw [relabel_ε_apply]
    by_cases hab : a = k ∨ b = k
    · simp only [mutate, Matrix.of_apply, if_pos hab]
    · simp only [mutate, Matrix.of_apply, if_neg hab]
      rcases le_total 0 (s.ε a k) with h1 | h1 <;> rcases le_total 0 (s.ε k b) with h2 | h2
      · rw [max_eq_left h1, max_eq_left h2, max_eq_right (neg_nonpos.2 h1),
          max_eq_right (neg_nonpos.2 h2), abs_of_nonneg h1]
        split_ifs with h
        · have : s.ε a k * s.ε k b = 0 := le_antisymm h (mul_nonneg h1 h2)
          linear_combination this
        · ring
      · rw [max_eq_left h1, max_eq_right h2, max_eq_right (neg_nonpos.2 h1),
          max_eq_left (neg_nonneg.2 h2), if_pos (mul_nonpos_of_nonneg_of_nonpos h1 h2)]
        ring
      · rw [max_eq_right h1, max_eq_left h2, max_eq_left (neg_nonneg.2 h1),
          max_eq_right (neg_nonpos.2 h2), if_pos (mul_nonpos_of_nonpos_of_nonneg h1 h2)]
        ring
      · rw [max_eq_right h1, max_eq_right h2, max_eq_left (neg_nonneg.2 h1),
          max_eq_left (neg_nonneg.2 h2), abs_of_nonpos h1]
        split_ifs with h
        · have : s.ε a k * s.ε k b = 0 := le_antisymm h (mul_nonneg_of_nonpos_of_nonpos h1 h2)
          linear_combination -this
        · ring
  have unique : ∀ (s t : Feed I) (k : I) (μ : Equiv.Perm I),
      ((∀ a, t.d (μ a) = s.d a) ∧ ∀ a b, t.ε (μ a) (μ b) =
        if a = k ∨ b = k then -s.ε a b
        else if s.ε a k * s.ε k b ≤ 0 then s.ε a b else s.ε a b + |s.ε a k| * s.ε k b) →
      t = (s.mutate k).relabel μ := by
    rintro s t k μ ⟨hd, hε⟩
    obtain ⟨hd', hε'⟩ := printed s k μ
    refine Feed.ext (Matrix.ext fun a b => ?_) (funext fun a => ?_)
    · have := (hε (μ.symm a) (μ.symm b)).trans (hε' (μ.symm a) (μ.symm b)).symm
      simpa using this
    · have := (hd (μ.symm a)).trans (hd' (μ.symm a)).symm
      simpa using this
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      rcases hstep with ⟨k, rfl⟩ | ⟨σ, rfl⟩
      · refine ih.tail ⟨k, 1, ?_⟩
        have := printed b k 1
        rwa [relabel_one] at this
      · rcases isEmpty_or_nonempty I with hI | ⟨⟨k⟩⟩
        · have hc : b.relabel σ = b :=
            Feed.ext (Matrix.ext fun a => isEmptyElim a) (funext fun a => isEmptyElim a)
          rw [hc]
          exact ih
        · refine (ih.tail (c := b.mutate k) ⟨k, 1, ?_⟩).tail ⟨k, σ, ?_⟩
          · have := printed b k 1
            rwa [relabel_one] at this
          · have := printed (b.mutate k) k σ
            rwa [mutate_mutate] at this
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      obtain ⟨k, μ, hμ⟩ := hstep
      rw [unique b c k μ hμ]
      exact (ih.trans (clusterEquivalent_mutate b k)).trans (clusterEquivalent_relabel _ μ)

end ClusterAlgebra.Feed.Sanity

/-! ### The affine closure of a scheme

Tests of `AlgebraicGeometry.Scheme.affineClosure`: it is affine, has the same regular functions,
receives a canonical morphism that is an isomorphism exactly for affine schemes and is universal
among the morphisms to affine schemes; the affine closure of the plane without the origin is the
plane. -/

namespace AlgebraicGeometry.Scheme.AffineClosureSanity

open CategoryTheory AlgebraicGeometry PlaneMinusOrigin

universe u

/-- The affine closure of a scheme is an affine scheme. -/
theorem isAffine_affineClosure (Y : Scheme.{u}) : IsAffine Y.affineClosure :=
  inferInstanceAs (IsAffine (Spec Γ(Y, ⊤)))

/-- The regular functions on the affine closure are the regular functions on the scheme. -/
noncomputable def globalSectionsIso (Y : Scheme.{u}) : Γ(Y.affineClosure, ⊤) ≅ Γ(Y, ⊤) :=
  Scheme.ΓSpecIso Γ(Y, ⊤)

/-- The canonical morphism from a scheme to its affine closure. -/
noncomputable def toAffineClosure (Y : Scheme.{u}) : Y ⟶ Y.affineClosure :=
  Y.toSpecΓ

/-- On regular functions the canonical morphism to the affine closure is the identification of
the regular functions on the affine closure with those on the scheme. -/
theorem toAffineClosure_appTop (Y : Scheme.{u}) :
    (toAffineClosure Y).appTop = (globalSectionsIso Y).hom :=
  Scheme.toSpecΓ_appTop Y

/-- A scheme is affine exactly when the canonical morphism to its affine closure is an
isomorphism. -/
theorem isIso_toAffineClosure_iff (Y : Scheme.{u}) : IsIso (toAffineClosure Y) ↔ IsAffine Y :=
  ⟨fun h => ⟨h⟩, fun h => h.affine⟩

/-- An affine scheme is its own affine closure. -/
theorem nonempty_iso_affineClosure (Y : Scheme.{u}) [IsAffine Y] : Nonempty (Y ≅ Y.affineClosure) :=
  ⟨Y.isoSpec⟩

/-- The affine closure of the spectrum of a ring is the spectrum of that ring. -/
theorem nonempty_affineClosure_spec_iso (A : CommRingCat.{u}) :
    Nonempty ((Spec A).affineClosure ≅ Spec A) :=
  ⟨(Spec A).isoSpec.symm⟩

/-- A morphism from the spectrum of the regular functions on a scheme to an affine scheme is
determined by its composite with the canonical morphism. -/
theorem eq_specMap_appTop_comp (Y Z : Scheme.{u}) [IsAffine Z] (g : Spec Γ(Y, ⊤) ⟶ Z) :
    g = Spec.map (Y.toSpecΓ ≫ g).appTop ≫ Z.isoSpec.inv := by
  rw [Iso.eq_comp_inv, Scheme.isoSpec_hom, Scheme.toSpecΓ_naturality g, Scheme.Hom.comp_appTop,
    Spec.map_comp, Scheme.toSpecΓ_appTop, SpecMap_ΓSpecIso_hom]

/-- The affine closure is the universal affine scheme under a scheme: every morphism from the
scheme to an affine scheme factors through the affine closure, in one way only. -/
theorem existsUnique_toAffineClosure_comp (Y Z : Scheme.{u}) [IsAffine Z] (f : Y ⟶ Z) :
    ∃! g : Y.affineClosure ⟶ Z, toAffineClosure Y ≫ g = f := by
  refine ⟨Spec.map f.appTop ≫ Z.isoSpec.inv, ?_, fun g hg => ?_⟩
  · show Y.toSpecΓ ≫ Spec.map f.appTop ≫ Z.isoSpec.inv = f
    rw [← Scheme.toSpecΓ_naturality_assoc, ← Scheme.isoSpec_hom, Iso.hom_inv_id, Category.comp_id]
  · subst hg
    exact eq_specMap_appTop_comp Y Z g

/-- The affine closure of the plane without the origin over a field is the plane: the source's
example, over any field. -/
theorem nonempty_affineClosure_punctured_iso (k : Type u) [Field k] :
    Nonempty ((punctured k : Scheme).affineClosure ≅ Spec (R k)) :=
  ⟨Scheme.Spec.mapIso (PlaneMinusOrigin.globalSectionsIso k).symm.op⟩

/-- The affine closure of `ℂ² − {0}` is `ℂ²`. -/
theorem nonempty_affineClosure_punctured_complex_iso :
    Nonempty ((punctured ℂ : Scheme).affineClosure ≅
      Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ))) :=
  nonempty_affineClosure_punctured_iso ℂ

/-- The plane without the origin is not its own affine closure: the canonical morphism, which
is the inclusion into the plane, is not an isomorphism. -/
theorem not_isIso_toAffineClosure_punctured (k : Type u) [Field k] :
    ¬ IsIso (toAffineClosure (punctured k : Scheme)) :=
  fun h => not_isAffine_punctured k ((isIso_toAffineClosure_iff _).mp h)

/-- The affine closure of the rational plane without the origin is affine, although that scheme
is not. -/
theorem isAffine_affineClosure_punctured_rat :
    IsAffine (punctured ℚ : Scheme).affineClosure :=
  isAffine_affineClosure _

/-- The affine closure of the spectrum of the integers has a point. -/
theorem nonempty_affineClosure_spec_int :
    Nonempty (Spec (CommRingCat.of ℤ)).affineClosure := by
  obtain ⟨e⟩ := nonempty_affineClosure_spec_iso (CommRingCat.of ℤ)
  exact ⟨e.inv (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ)⟩

end AlgebraicGeometry.Scheme.AffineClosureSanity

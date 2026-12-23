import Canon.Skein.Cluster.Double.Basic

/-!
# Tests for the mutation of the symplectic double in coordinates

Computed values on the feeds of type `A₂` and `B₂`, the printed form of the new `B`-coordinate,
the involution property, and the compatibility with the map `φ : A × A → D` for
`ClusterAlgebra.Feed.mutateD`.
-/

namespace ClusterAlgebra.Feed.DoubleSanity

open ClusterAlgebra

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

/-- The feed of type `A₂`: `ε = (0 1; -1 0)`, `d = (1, 1)`. -/
def a2 : Feed (Fin 2) := ⟨!![0, 1; -1, 0], ![1, 1], by decide, by decide⟩

/-- The feed of type `B₂`: `ε = (0 1; -2 0)`, `d = (2, 1)`. -/
def b2 : Feed (Fin 2) := ⟨!![0, 1; -2, 0], ![2, 1], by decide, by decide⟩

/-! ### The shape of the mutation -/

/-- The `X`-coordinates of the double transform as on the cluster `X`-torus: the projection
`D_i → X_i` commutes with mutations. -/
theorem mutateD_snd (i : Feed I) (k : I) (p : (I → K) × (I → K)) :
    (i.mutateD k p).2 = i.mutateXCluster k p.2 :=
  rfl

/-- `μ_k^* B'_a = B_a` for `a ≠ k`. -/
theorem mutateD_fst_of_ne (i : Feed I) (k a : I) (p : (I → K) × (I → K)) (ha : a ≠ k) :
    (i.mutateD k p).1 a = p.1 a :=
  Function.update_of_ne ha _ _

/-- A natural power `y ^ e.toNat` is `y ^ e` for `e > 0` and `1` otherwise. -/
theorem pow_toNat (y : K) (e : ℤ) : y ^ e.toNat = if 0 < e then y ^ e else 1 := by
  split_ifs with he
  · rw [← zpow_natCast, Int.toNat_of_nonneg he.le]
  · rw [Int.toNat_of_nonpos (not_lt.1 he), pow_zero]

/-- The printed formula: `μ_k^* B'_k = (B_k⁻ + X_k B_k⁺) / (B_k (1 + X_k))` with
`B_k⁺ = ∏_{ε_kj > 0} B_j^{ε_kj}` and `B_k⁻ = ∏_{ε_kj < 0} B_j^{-ε_kj}`. -/
theorem mutateD_fst_self (i : Feed I) (k : I) (p : (I → K) × (I → K)) :
    (i.mutateD k p).1 k =
      (∏ j ∈ Finset.univ.filter (fun j => i.ε k j < 0), p.1 j ^ (-i.ε k j) +
        p.2 k * ∏ j ∈ Finset.univ.filter (fun j => 0 < i.ε k j), p.1 j ^ i.ε k j) /
      (p.1 k * (1 + p.2 k)) := by
  have h1 : ∏ j, p.1 j ^ (-i.ε k j).toNat =
      ∏ j ∈ Finset.univ.filter (fun j => i.ε k j < 0), p.1 j ^ (-i.ε k j) := by
    rw [Finset.prod_filter]
    exact Finset.prod_congr rfl fun j _ => (pow_toNat _ _).trans (by simp only [Left.neg_pos_iff])
  have h2 : ∏ j, p.1 j ^ (i.ε k j).toNat =
      ∏ j ∈ Finset.univ.filter (fun j => 0 < i.ε k j), p.1 j ^ i.ε k j := by
    rw [Finset.prod_filter]
    exact Finset.prod_congr rfl fun j _ => pow_toNat _ _
  show Function.update p.1 k _ k = _
  rw [Function.update_self, Feed.monomialMinus, Feed.monomialPlus, h1, h2]

/-- Where `1 + X_k = 0` the map is not defined; the new `B_k` is then the default value `0`. -/
theorem mutateD_fst_self_of_add_eq_zero (i : Feed I) (k : I) (p : (I → K) × (I → K))
    (h : 1 + p.2 k = 0) : (i.mutateD k p).1 k = 0 := by
  simp only [Feed.mutateD, Function.update_self, h, mul_zero, div_zero]

/-! ### Values -/

/-- `A₂`, direction `0`, at `B = (2, 3)`, `X = (5, 7)`: `B_0⁺ = B_1 = 3`, `B_0⁻ = 1`, so
`B'_0 = (1 + 5 · 3) / (2 · 6) = 4/3`, and `X' = (1/5, 7 · 6)`. -/
theorem a2_mutateD_zero :
    a2.mutateD 0 ((![2, 3], ![5, 7]) : (Fin 2 → ℚ) × (Fin 2 → ℚ)) =
      (![4 / 3, 3], ![1 / 5, 42]) := by
  refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
  · fin_cases a
    · simp [Feed.mutateD, Feed.monomialPlus, Feed.monomialMinus, a2, Fin.prod_univ_two]
      norm_num
    · simp [Feed.mutateD]
  · fin_cases a
    · simp [Feed.mutateD, Feed.mutateXCluster]
    · simp [Feed.mutateD, Feed.mutateXCluster, a2]
      norm_num

/-- `B₂`, direction `1`, at `B = (2, 3)`, `X = (5, 7)`: `B_1⁺ = 1`, `B_1⁻ = B_0² = 4`, so
`B'_1 = (4 + 7) / (3 · 8) = 11/24`, and `X' = (5 · (1 + 1/7)⁻¹, 1/7)`. -/
theorem b2_mutateD_one :
    b2.mutateD 1 ((![2, 3], ![5, 7]) : (Fin 2 → ℚ) × (Fin 2 → ℚ)) =
      (![2, 11 / 24], ![35 / 8, 1 / 7]) := by
  refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
  · fin_cases a
    · simp [Feed.mutateD]
    · simp [Feed.mutateD, Feed.monomialPlus, Feed.monomialMinus, b2, Fin.prod_univ_two]
      norm_num
  · fin_cases a
    · simp [Feed.mutateD, Feed.mutateXCluster, b2]
      norm_num
    · simp [Feed.mutateD, Feed.mutateXCluster]

/-- The mutation of the double is not the `A`-mutation on the `B`-coordinates: at the point above
the `A`-exchange would give `(1 + 3) / 2 = 2`. -/
theorem a2_mutateD_zero_fst_ne :
    (a2.mutateD 0 ((![2, 3], ![5, 7]) : (Fin 2 → ℚ) × (Fin 2 → ℚ))).1 ≠
      a2.mutateACluster 0 ![2, 3] := by
  rw [a2_mutateD_zero]
  intro h
  have h0 := congrFun h 0
  simp [Feed.mutateACluster, a2, Fin.prod_univ_two] at h0
  norm_num at h0

/-! ### The mutation is an involution -/

omit [DecidableEq I] in
/-- The diagonal of the exchange matrix of a feed vanishes. -/
theorem ε_self (i : Feed I) (a : I) : i.ε a a = 0 := by
  have h := i.skew a a
  have hd := i.d_pos a
  have h2 : i.ε a a * i.d a = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact h3
  · omega

/-- The monomial `B_k⁺` of the mutated feed is the monomial `B_k⁻` of the feed, and it does not
see the `k`-th coordinate. -/
theorem monomialPlus_mutate_update (i : Feed I) (k : I) (x : I → K) (c : K) :
    (i.mutate k).monomialPlus k (Function.update x k c) = i.monomialMinus k x := by
  rw [Feed.monomialPlus, Feed.monomialMinus]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hε : (i.mutate k).ε k j = -i.ε k j := by simp [Feed.mutate, Matrix.of_apply]
  by_cases hj : j = k
  · subst hj
    rw [hε, ε_self, neg_zero, Int.toNat_zero, pow_zero, pow_zero]
  · rw [hε, Function.update_of_ne hj]

/-- The monomial `B_k⁻` of the mutated feed is the monomial `B_k⁺` of the feed. -/
theorem monomialMinus_mutate_update (i : Feed I) (k : I) (x : I → K) (c : K) :
    (i.mutate k).monomialMinus k (Function.update x k c) = i.monomialPlus k x := by
  rw [Feed.monomialPlus, Feed.monomialMinus]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hε : (i.mutate k).ε k j = -i.ε k j := by simp [Feed.mutate, Matrix.of_apply]
  by_cases hj : j = k
  · subst hj
    rw [hε, ε_self, neg_zero, neg_zero, Int.toNat_zero, pow_zero, pow_zero]
  · rw [hε, neg_neg, Function.update_of_ne hj]

/-- The `X`-mutation is an involution where `X_k` and `1 + X_k` do not vanish. -/
theorem mutateXCluster_mutateXCluster (i : Feed I) (k : I) (x : I → K) (hk : x k ≠ 0)
    (hk1 : 1 + x k ≠ 0) : (i.mutate k).mutateXCluster k (i.mutateXCluster k x) = x := by
  have hself : ∀ (j : Feed I) (y : I → K), j.mutateXCluster k y k = (y k)⁻¹ := fun j y => by
    rw [Feed.mutateXCluster, if_pos rfl]
  funext a
  by_cases ha : a = k
  · subst ha
    rw [hself, hself, inv_inv]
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
    rw [Feed.mutateXCluster, if_neg ha, hself, hε, Feed.mutateXCluster, if_neg ha,
      Int.sign_neg, neg_neg, neg_neg, inv_zpow', mul_assoc]
    by_cases h0 : i.ε a k = 0
    · rw [h0, neg_zero, zpow_zero, mul_one, mul_one]
    · rw [← zpow_add₀ (hu h0), neg_add_cancel, zpow_zero, mul_one]

/-- The mutation of the double is an involution on the open set where it is defined with
nonzero new coordinate: mutating twice in the direction `k`, the second time for the mutated
feed, gives the point back. -/
theorem mutateD_mutateD (i : Feed I) (k : I) (p : (I → K) × (I → K)) (hB : p.1 k ≠ 0)
    (hX : p.2 k ≠ 0) (hX1 : 1 + p.2 k ≠ 0)
    (hN : i.monomialMinus k p.1 + p.2 k * i.monomialPlus k p.1 ≠ 0) :
    (i.mutate k).mutateD k (i.mutateD k p) = p := by
  obtain ⟨B, X⟩ := p
  simp only at hB hX hX1 hN
  have hXk : i.mutateXCluster k X k = (X k)⁻¹ := by rw [Feed.mutateXCluster, if_pos rfl]
  have key : (i.monomialPlus k B + (X k)⁻¹ * i.monomialMinus k B) /
      ((i.monomialMinus k B + X k * i.monomialPlus k B) / (B k * (1 + X k)) *
        (1 + (X k)⁻¹)) = B k := by
    have h1 : (1 : K) + (X k)⁻¹ ≠ 0 := by
      intro h
      apply hX1
      have : (1 + (X k)⁻¹) * X k = 0 := by rw [h, zero_mul]
      rw [add_mul, one_mul, inv_mul_cancel₀ hX] at this
      rw [add_comm]
      exact this
    have hden : (i.monomialMinus k B + X k * i.monomialPlus k B) / (B k * (1 + X k)) *
        (1 + (X k)⁻¹) ≠ 0 := mul_ne_zero (div_ne_zero hN (mul_ne_zero hB hX1)) h1
    rw [div_eq_iff hden]
    field_simp
    ring
  refine Prod.ext ?_ (mutateXCluster_mutateXCluster i k X hX hX1)
  show Function.update (Function.update B k
      ((i.monomialMinus k B + X k * i.monomialPlus k B) / (B k * (1 + X k)))) k
      (((i.mutate k).monomialMinus k (Function.update B k
          ((i.monomialMinus k B + X k * i.monomialPlus k B) / (B k * (1 + X k)))) +
        i.mutateXCluster k X k * (i.mutate k).monomialPlus k (Function.update B k
          ((i.monomialMinus k B + X k * i.monomialPlus k B) / (B k * (1 + X k))))) /
      (Function.update B k
          ((i.monomialMinus k B + X k * i.monomialPlus k B) / (B k * (1 + X k))) k *
        (1 + i.mutateXCluster k X k))) = B
  rw [Function.update_idem, monomialMinus_mutate_update, monomialPlus_mutate_update,
    Function.update_self, hXk, key, Function.update_eq_self]

/-! ### Compatibility with `φ : A × A → D` -/

/-- The map `φ : A × A → D` in the coordinates of the feed `i`: `φ^* B_a = A°_a / A_a` and
`φ^* X_a = ∏_b A_b^{ε_ab}`. -/
def phi (i : Feed I) (A A' : I → K) : (I → K) × (I → K) :=
  (fun a => A' a / A a, fun a => ∏ b, A b ^ i.ε a b)

/-- The map `φ` is given by the same formulas in every cluster coordinate system: on `A₂`, in the
direction `0`, the mutation of the double carries `φ(A, A°)` to `φ` of the mutated pair of
`A`-coordinates. -/
theorem a2_mutateD_phi (A A' : Fin 2 → K) (hA : ∀ a, A a ≠ 0) (hA' : ∀ a, A' a ≠ 0)
    (h1 : 1 + A 1 ≠ 0) :
    a2.mutateD 0 (phi a2 A A') =
      phi (a2.mutate 0) (a2.mutateACluster 0 A) (a2.mutateACluster 0 A') := by
  have h0 := hA 0
  have h1' := hA 1
  have h0' := hA' 0
  have h1'' := hA' 1
  have h1b : A 1 + 1 ≠ 0 := by rwa [add_comm]
  have e00 : a2.ε 0 0 = 0 := rfl
  have e01 : a2.ε 0 1 = 1 := rfl
  have e10 : a2.ε 1 0 = -1 := rfl
  have e11 : a2.ε 1 1 = 0 := rfl
  have m00 : (a2.mutate 0).ε 0 0 = 0 := by decide
  have m01 : (a2.mutate 0).ε 0 1 = -1 := by decide
  have m10 : (a2.mutate 0).ε 1 0 = 1 := by decide
  have m11 : (a2.mutate 0).ε 1 1 = 0 := by decide
  refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
  · fin_cases a
    · simp [Feed.mutateD, phi, Feed.monomialPlus, Feed.monomialMinus, Feed.mutateACluster,
        Fin.prod_univ_two, e00, e01]
      field_simp
      ring
    · simp [Feed.mutateD, phi, Feed.mutateACluster]
  · fin_cases a
    · simp [Feed.mutateD, phi, Feed.mutateXCluster, Feed.mutateACluster, Fin.prod_univ_two,
        e00, e01, m00, m01]
    · simp [Feed.mutateD, phi, Feed.mutateXCluster, Feed.mutateACluster, Fin.prod_univ_two,
        e00, e01, e10, e11, m10, m11]
      field_simp
      exact Or.inl (add_comm _ _)

end ClusterAlgebra.Feed.DoubleSanity

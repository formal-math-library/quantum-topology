import Canon.Skein.Cluster.FockGoncharov.Seed


noncomputable section

namespace ClusterEnsemble.Seed

variable {I : Type*} [Fintype I] (s : Seed I)

theorem aPlus_eq_prod_filter_exchangeExponent_pos {M : Type*} [CommMonoid M] (k : I)
    (hk : k ∉ s.frozen) (A : I → M) :
    s.aPlus k (Seed.integral_row hk) A = ∏ i ∈ Finset.univ.filter (fun i => 0 < s.exchangeExponent k (Seed.integral_row hk) i),
      A i ^ (s.exchangeExponent k (Seed.integral_row hk) i).toNat := by
  rw [Finset.prod_filter, aPlus]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [Int.toNat_of_nonpos (not_lt.mp h), pow_zero]

theorem aPlus_eq_prod_filter_ε_pos {M : Type*} [CommMonoid M] (k : I) (hk : k ∉ s.frozen)
    (A : I → M) :
    s.aPlus k (Seed.integral_row hk) A = ∏ i ∈ Finset.univ.filter (fun i => 0 < s.ε k i),
      A i ^ (s.exchangeExponent k (Seed.integral_row hk) i).toNat := by
  rw [s.aPlus_eq_prod_filter_exchangeExponent_pos k hk A]
  refine Finset.prod_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
  rw [← s.exchangeExponent_cast k (Seed.integral_row hk) i, Int.cast_pos]

theorem aMinus_eq_prod_filter_exchangeExponent_neg {M : Type*} [CommMonoid M] (k : I)
    (hk : k ∉ s.frozen) (A : I → M) :
    s.aMinus k (Seed.integral_row hk) A = ∏ i ∈ Finset.univ.filter (fun i => s.exchangeExponent k (Seed.integral_row hk) i < 0),
      A i ^ (-s.exchangeExponent k (Seed.integral_row hk) i).toNat := by
  rw [Finset.prod_filter, aMinus]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [Int.toNat_of_nonpos (neg_nonpos.mpr (not_lt.mp h)), pow_zero]

theorem aMinus_eq_prod_filter_ε_neg {M : Type*} [CommMonoid M] (k : I) (hk : k ∉ s.frozen)
    (A : I → M) :
    s.aMinus k (Seed.integral_row hk) A = ∏ i ∈ Finset.univ.filter (fun i => s.ε k i < 0),
      A i ^ (-s.exchangeExponent k (Seed.integral_row hk) i).toNat := by
  rw [s.aMinus_eq_prod_filter_exchangeExponent_neg k hk A]
  refine Finset.prod_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
  rw [← s.exchangeExponent_cast k (Seed.integral_row hk) i, Int.cast_lt_zero]

theorem aPlus_eq_prod_filter_zpow {G : Type*} [CommGroup G] (k : I) (hk : k ∉ s.frozen)
    (A : I → G) :
    s.aPlus k (Seed.integral_row hk) A = ∏ i ∈ Finset.univ.filter (fun i => 0 < s.ε k i),
      A i ^ s.exchangeExponent k (Seed.integral_row hk) i := by
  rw [s.aPlus_eq_prod_filter_ε_pos k hk A]
  refine Finset.prod_congr rfl fun i hi => ?_
  have h : 0 < s.exchangeExponent k (Seed.integral_row hk) i := by
    rw [← Int.cast_pos (R := ℚ), s.exchangeExponent_cast k (Seed.integral_row hk) i]
    exact (Finset.mem_filter.mp hi).2
  rw [← zpow_natCast, Int.toNat_of_nonneg h.le]

theorem aMinus_eq_prod_filter_zpow {G : Type*} [CommGroup G] (k : I) (hk : k ∉ s.frozen)
    (A : I → G) :
    s.aMinus k (Seed.integral_row hk) A = ∏ i ∈ Finset.univ.filter (fun i => s.ε k i < 0),
      A i ^ (-s.exchangeExponent k (Seed.integral_row hk) i) := by
  rw [s.aMinus_eq_prod_filter_ε_neg k hk A]
  refine Finset.prod_congr rfl fun i hi => ?_
  have h : s.exchangeExponent k (Seed.integral_row hk) i < 0 := by
    rw [← Int.cast_lt_zero (R := ℚ), s.exchangeExponent_cast k (Seed.integral_row hk) i]
    exact (Finset.mem_filter.mp hi).2
  rw [← zpow_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr h.le)]

end ClusterEnsemble.Seed

end

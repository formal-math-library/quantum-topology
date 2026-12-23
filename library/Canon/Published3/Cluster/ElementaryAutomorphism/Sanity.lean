import Canon.Published3.Cluster.ElementaryAutomorphism
import Canon.Published3.Cluster.WallCrossing.Sanity
import Canon.Published3.Cluster.WallDerivation.Sanity

/-!
# Tests for the elementary wall-crossing automorphisms

* The coefficients are binomial coefficients, the monomials on the hyperplane of `n` are fixed, and
  the automorphism respects the product of monomials.
* For a wall with the function `(1 + X) ^ c` it is the wall-crossing automorphism.
* The composite of the automorphisms of `c` and `c'` is that of `c + c'`, and the term of first
  order is given by the derivation `z ^ p*(n) ∂_n`.
* In type `A₂` the pentagon identity holds, and the automorphisms of `e₁` and `e₂` do not commute.
-/

namespace Published3.Cluster.ElementaryAutomorphism.Sanity

open _root_.Cluster _root_.Cluster.WallSanity _root_.Cluster.DiagramSanity
open _root_.Cluster.ConsistentSanity

section General

variable {ι R k : Type*} [Fintype ι] {ex : Finset ι} [CommRing R] [BinomialRing R] [CommRing k]
  [Algebra R k]

/-- Value. The coefficient at `j • n` is the binomial coefficient of `c ⟨n, m⟩` and `j`. -/
theorem coeff_nsmul {n : ex →₀ ℕ} (hn : n ≠ 0) (c : R) (m : ι → ℤ) (j : ℕ) :
    MvPowerSeries.coeff (j • n) (elementaryAutomorphism k n c m) =
      algebraMap R k (Ring.choose (c * wallHeight n m) j) := by
  classical
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 hn
  rw [elementaryAutomorphism, if_neg hn, PowerSeries.coeff_subst (.monomial hn 1),
    finsum_eq_single _ j]
  · rw [MvPowerSeries.monomial_pow, one_pow, MvPowerSeries.coeff_monomial_same,
      PowerSeries.binomialSeries_coeff, Algebra.algebraMap_eq_smul_one]
    simp
  · intro i hi
    rw [MvPowerSeries.monomial_pow, MvPowerSeries.coeff_monomial, if_neg, smul_zero]
    exact fun h =>
      hi (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ha) (DFunLike.congr_fun h a)).symm

/-- Property. The image of `z ^ m` only has terms `z ^ (m + j • p*(n))`. -/
theorem coeff_eq_zero {n ν : ex →₀ ℕ} (hν : ∀ j : ℕ, ν ≠ j • n) (c : R) (m : ι → ℤ) :
    MvPowerSeries.coeff ν (elementaryAutomorphism k n c m) = 0 := by
  classical
  by_cases hn : n = 0
  · rw [elementaryAutomorphism, if_pos hn, MvPowerSeries.coeff_one, if_neg fun h => hν 0 (by simpa)]
  · rw [elementaryAutomorphism, if_neg hn, PowerSeries.coeff_subst (.monomial hn 1),
      finsum_eq_zero_of_forall_eq_zero]
    intro i
    rw [MvPowerSeries.monomial_pow, MvPowerSeries.coeff_monomial, if_neg (hν i), smul_zero]

/-- Property. The monomials on the hyperplane of `n` are fixed. -/
theorem eq_one_of_wallHeight_eq_zero (n : ex →₀ ℕ) (c : R) {m : ι → ℤ} (h : wallHeight n m = 0) :
    elementaryAutomorphism k n c m = 1 := by
  rw [elementaryAutomorphism, h, Int.cast_zero, mul_zero, PowerSeries.binomialSeries_zero]
  split_ifs with hn
  · rfl
  · rw [← PowerSeries.coe_substAlgHom (.monomial hn 1), map_one]

/-- Property. For `n = 0` the automorphism is the identity. -/
theorem zero_left (c : R) (m : ι → ℤ) :
    elementaryAutomorphism k (0 : ex →₀ ℕ) c m = 1 := by
  rw [elementaryAutomorphism, if_pos rfl]

/-- Property. The image of the product of two monomials is the product of their images. -/
theorem map_add (n : ex →₀ ℕ) (c : R) (m m' : ι → ℤ) :
    elementaryAutomorphism k n c (m + m') =
      elementaryAutomorphism k n c m * elementaryAutomorphism k n c m' := by
  have h : wallHeight n (m + m') = wallHeight n m + wallHeight n m' := by
    simp [wallHeight, add_dotProduct]
  rw [elementaryAutomorphism, elementaryAutomorphism, elementaryAutomorphism, h, Int.cast_add,
    mul_add, PowerSeries.binomialSeries_add]
  split_ifs with hn
  · rw [one_mul]
  · rw [← PowerSeries.coe_substAlgHom (.monomial hn 1), map_mul]

/-- Value. For the exponent `c = 1` a monomial of height `1` is multiplied by `1 + z ^ p*(n)`. -/
theorem one_of_wallHeight_eq_one {n : ex →₀ ℕ} (hn : n ≠ 0) {m : ι → ℤ} (h : wallHeight n m = 1) :
    elementaryAutomorphism k n (1 : R) m = 1 + MvPowerSeries.monomial n 1 := by
  have h1 : PowerSeries.binomialSeries k (1 : R) = 1 + PowerSeries.X := by
    simpa using PowerSeries.binomialSeries_nat (R := R) (A := k) 1
  rw [elementaryAutomorphism, if_neg hn, h, Int.cast_one, mul_one, h1,
    ← PowerSeries.coe_substAlgHom (.monomial hn 1), _root_.map_add, map_one,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_X (.monomial hn 1)]

/-- Property. The image of `z ^ m` depends on the height of `m` alone. -/
theorem congr_wallHeight (n : ex →₀ ℕ) (c : R) {m m' : ι → ℤ}
    (h : wallHeight n m = wallHeight n m') :
    elementaryAutomorphism k n c m = elementaryAutomorphism k n c m' := by
  rw [elementaryAutomorphism, elementaryAutomorphism, h]

/-- Property. The composite of the automorphisms of `c` and `c'` is that of `c + c'`. -/
theorem comp [DecidableEq ι] {B : Matrix ι ex ℤ} (hB : ∀ i j : ex, B i j = -B j i) (n : ex →₀ ℕ)
    (c c' : R) : crossingComp B (elementaryAutomorphism k n c') (elementaryAutomorphism k n c) =
      elementaryAutomorphism k n (c + c') := by
  have hmul (m : ι → ℤ) : elementaryAutomorphism k n (c + c') m =
      elementaryAutomorphism k n c m * elementaryAutomorphism k n c' m := by
    rw [elementaryAutomorphism, elementaryAutomorphism, elementaryAutomorphism, add_mul,
      PowerSeries.binomialSeries_add]
    split_ifs with hn
    · rw [one_mul]
    · rw [← PowerSeries.coe_substAlgHom (.monomial hn 1), map_mul]
  funext m
  ext ν
  rw [hmul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : ∃ j : ℕ, p.1 = j • n
  · obtain ⟨j, hj⟩ := hp
    rw [hj, congr_wallHeight n c' (wallHeight_add_nsmul hB n m j)]
  · rw [coeff_eq_zero (fun j h => hp ⟨j, h⟩), zero_mul, zero_mul]

/-- Property. The automorphisms of `c` and `-c` are inverse to each other. -/
theorem comp_neg [DecidableEq ι] {B : Matrix ι ex ℤ} (hB : ∀ i j : ex, B i j = -B j i)
    (n : ex →₀ ℕ) (c : R) :
    crossingComp B (elementaryAutomorphism k n (-c)) (elementaryAutomorphism k n c) =
      fun _ => 1 := by
  rw [comp hB, add_neg_cancel]
  funext m
  rw [elementaryAutomorphism, zero_mul, PowerSeries.binomialSeries_zero]
  split_ifs with hn
  · rfl
  · rw [← PowerSeries.coe_substAlgHom (.monomial hn 1), map_one]

/-- Property. The term of first order of the automorphism of `c` is `c` times the derivation
`z ^ p*(n) ∂_n`. -/
theorem coeff_self (B : Matrix ι ex ℤ) {n : ex →₀ ℕ} (hn : n ≠ 0) (c : R) (m : ι → ℤ) :
    AddMonoidAlgebra.single (m + wallExponent B n)
        (MvPowerSeries.coeff n (elementaryAutomorphism k n c m)) =
      algebraMap R k c • wallDerivation k B (fun j => n j) (AddMonoidAlgebra.single m 1) := by
  have h := coeff_nsmul (k := k) hn c m 1
  rw [one_smul, Ring.choose_one_right] at h
  rw [h, WallDerivation.Sanity.wallDerivation_natCast, AddMonoidAlgebra.smul_single, map_mul,
    map_intCast, smul_eq_mul]

end General

section Wall

variable {ι R k : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  [CommRing R] [BinomialRing R] [CommRing k] [Algebra R k]

/-- A power with a natural exponent of the binomial series of `c`. -/
theorem binomialSeries_pow (c : R) (s : ℕ) :
    PowerSeries.binomialSeries k c ^ s = PowerSeries.binomialSeries k (c * s) := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, PowerSeries.binomialSeries_add]

/-- The series by which a wall with the function `(1 + X) ^ c` multiplies a monomial of height `s`,
for a path to the negative side, is `(1 + X) ^ (c s)`. -/
theorem crossingSeries_binomialSeries (c : R) (s : ℤ) :
    crossingSeries (1 : kˣ) (PowerSeries.binomialSeries k c) s (-1) =
      PowerSeries.binomialSeries k (c * s) := by
  obtain hs | hs := le_or_gt 0 s
  · rw [crossingSeries_of_ne, wallFactor_one_units, binomialSeries_pow, ← Int.cast_natCast,
      Int.natAbs_of_nonneg hs]
    intro h
    have h1 := sign_eq_neg_one_iff.1 h.symm
    omega
  · have h := crossingSeries_sign_mul_wallFactor (1 : kˣ)
      (PowerSeries.binomialSeries_constantCoeff (A := k) c) s
    rw [sign_neg hs, wallFactor_one_units, binomialSeries_pow] at h
    have h1 : PowerSeries.binomialSeries k (c * s) *
        PowerSeries.binomialSeries k (c * (s.natAbs : R)) = 1 := by
      rw [← PowerSeries.binomialSeries_add, ← mul_add, ← Int.cast_natCast, ← Int.cast_add,
        Int.ofNat_natAbs_of_nonpos hs.le, add_neg_cancel, Int.cast_zero, mul_zero,
        PowerSeries.binomialSeries_zero]
    exact left_inv_eq_right_inv h (mul_comm (PowerSeries.binomialSeries k (c * s)) _ ▸ h1)

/-- Property. **The automorphism of a wall.** For a wall with the function `(1 + X) ^ c`, the
wall-crossing automorphism of a path to the negative side is the elementary one of the normal and
the exponent `c`. -/
theorem wallAutomorphism_eq (W : Wall B k) (c : R)
    (hW : W.series = PowerSeries.binomialSeries k c) :
    wallAutomorphism W 1 (-1) = elementaryAutomorphism k W.normal c := by
  have hn : W.normal ≠ 0 := fun h => by
    have h1 := W.normal_primitive
    rw [h, Finset.gcd_eq_zero_iff.2 fun j _ => Finsupp.zero_apply (a := j)] at h1
    exact zero_ne_one h1
  funext m
  ext ν
  by_cases hν : ∃ j : ℕ, ν = j • W.normal
  · obtain ⟨j, rfl⟩ := hν
    rw [coeff_nsmul hn, wallAutomorphism, W.coeff_crossing_nsmul, one_zpow, Units.val_one, one_mul,
      hW, crossingSeries_binomialSeries, PowerSeries.binomialSeries_coeff,
      Algebra.algebraMap_eq_smul_one]
  · rw [coeff_eq_zero (fun j h => hν ⟨j, h⟩), wallAutomorphism,
      W.coeff_crossing_eq_zero _ _ _ fun j h => hν ⟨j, h⟩]

/-- Property. A wall with the function `1 + X` has the elementary automorphism of `c = 1`. -/
theorem wallAutomorphism_eq_one (W : Wall B k) (hW : W.series = 1 + PowerSeries.X) :
    wallAutomorphism W 1 (-1) = elementaryAutomorphism k W.normal (1 : ℤ) := by
  refine wallAutomorphism_eq W 1 ?_
  rw [hW]
  simpa using (PowerSeries.binomialSeries_nat (R := ℤ) (A := k) 1).symm

end Wall

section TypeA2

/-- Value. In type `A₂` the automorphism of `e₂` and the exponent `3` multiplies `z ^ (0, 2)` by the
sixth power of `1 + z ^ p*(e₂)`: the third coefficient is `20`. -/
theorem a2_value : MvPowerSeries.coeff (3 • secondLineNormal)
    (elementaryAutomorphism ℚ secondLineNormal (3 : ℤ) ![0, 2]) = 20 := by
  rw [coeff_nsmul secondLineNormal_ne_zero, wallHeight_secondLineNormal]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_ofNat]
  rw [show (3 * 2 : ℤ) = ((6 : ℕ) : ℤ) by norm_num, Ring.choose_natCast]
  decide

/-- Example. **The pentagon identity** of type `A₂`: the automorphism of `e₂`, then that of
`e₁ + e₂` and then that of `e₁` are together that of `e₁` and then that of `e₂`. -/
theorem a2_pentagon :
    crossingComp a2B (elementaryAutomorphism ℚ (a2e 0) (1 : ℤ))
        (crossingComp a2B (elementaryAutomorphism ℚ (a2e 0 + a2e 1) (1 : ℤ))
          (elementaryAutomorphism ℚ (a2e 1) (1 : ℤ))) =
      crossingComp a2B (elementaryAutomorphism ℚ (a2e 1) (1 : ℤ))
        (elementaryAutomorphism ℚ (a2e 0) (1 : ℤ)) := by
  have h := Cluster.WallCrossingSanity.crossingProduct_pentagon 1
  simp only [Cluster.WallCrossingSanity.crossingProduct_cons,
    Cluster.WallCrossingSanity.crossingProduct_nil, crossingComp_one_left,
    wallAutomorphism_eq_one a2Wall1 rfl, wallAutomorphism_eq_one a2Wall2 rfl,
    wallAutomorphism_eq_one a2Wall3 rfl] at h
  rw [Cluster.crossingComp_assoc]
  exact h

/-- Non-example. The automorphisms of `e₁` and `e₂` do not commute. -/
theorem a2_not_commute :
    crossingComp lineB (elementaryAutomorphism ℚ secondLineNormal (1 : ℤ))
        (elementaryAutomorphism ℚ lineNormal (1 : ℤ)) ≠
      crossingComp lineB (elementaryAutomorphism ℚ lineNormal (1 : ℤ))
        (elementaryAutomorphism ℚ secondLineNormal (1 : ℤ)) := by
  have h := Cluster.WallCrossingSanity.crossingProduct_ne_swap
  simp only [Cluster.WallCrossingSanity.crossingProduct_cons,
    Cluster.WallCrossingSanity.crossingProduct_nil, crossingComp_one_left,
    wallAutomorphism_eq_one lineWall rfl, wallAutomorphism_eq_one secondLineWall rfl] at h
  exact h

end TypeA2

end Published3.Cluster.ElementaryAutomorphism.Sanity

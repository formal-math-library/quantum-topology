/-
Tests of the part of `B(∞)` that gives the crystal of an integrable highest weight module.
-/
import Canon.Published3.Crystal.HighestWeightSubset
import Canon.Published3.Crystal.InfinityCrystal.Sanity
import Canon.Published3.Crystal.Surviving.Sanity
import Canon.Lemmas.Links3.Crystal.StarString

/-!
# The crystal `B(λ)` inside `B(∞)`, tested

For the class `b` of an element `x` of `L(∞)`, the number `ε*_i(b)` is the largest `k` for which
`ẽ_i ^ k x*` is not in `q L(∞)`.  The members `b` of `B(∞)` with `ε*_i(b) ≤ ⟨h_i, λ⟩` for all `i`
are those whose element `G(b)` of the global crystal basis does not kill the highest weight vector
of `V(λ)`, and they correspond to the members of `B(λ)`.  The class of `θ_i^(n)` has `ε*_i = n`, so
it is one of them exactly when `n ≤ ⟨h_i, λ⟩`.  For two indices with `⟨h_i, α_j⟩ < 0` the class of
`θ_i θ_j` has `ε_i ≠ 0` and `ε*_i = 0`.
-/

namespace Published3.HighestWeightSubsetSanity

open QuantumGroup QuantumGroup.LusztigAlgebraB BasisCrystal
open scoped Pointwise

variable {I P : Type*} [AddCommGroup P] {C : CartanDatum I}

/-- For the class `b` of an element `x` of `L(∞)`, the number `ε*_i(b)` is the largest `k` for which
`ẽ_i ^ k x*` is not in `q L(∞)`. -/
theorem isGreatest_epsilonStar (i : I) (b : crystal C) (x : crystalLattice C)
    (hx : Submodule.Quotient.mk x = b.1) :
    IsGreatest {k : ℕ | (kashiwaraE C i ^ k) (star C x) ∉
      (RatFunc.X : RatFunc ℚ) • crystalLattice C} (epsilonStar i b) := by
  have h := IntegrableModule.RootForm.loopOutput C
  have h1 := isGreatest_pow_apply_ne_zero
    (onClasses (kashiwaraE C i) (h.lusztigIsCrystalBasis.stable_e i))
    (x := onClasses (star C) (fun _ => h.star_mem_crystalLattice) b.1) ?_ ?_
  · have h2 : {k : ℕ | (onClasses (kashiwaraE C i) (h.lusztigIsCrystalBasis.stable_e i) ^ k)
          (onClasses (star C) (fun _ => h.star_mem_crystalLattice) b.1) ≠ 0} =
        {k : ℕ | (kashiwaraE C i ^ k) (star C x) ∉
          (RatFunc.X : RatFunc ℚ) • crystalLattice C} := by
      ext k
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hx, onClasses_mk, onClasses_pow_mk, ne_eq,
        Submodule.Quotient.mk_eq_zero]
      rfl
    rw [h2] at h1
    rw [epsilonStar, h2]
    exact h1
  · intro h0
    rw [← hx, onClasses_mk, Submodule.Quotient.mk_eq_zero] at h0
    have h3 : star C (star C (x : LusztigAlgebraB C)) ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C := h.star_mem_X_smul_crystalLattice h0
    rw [star_star] at h3
    refine h.lusztigIsCrystalBasis.zero_notMem ?_
    have h4 : (Submodule.Quotient.mk x : ↥(crystalLattice C) ⧸ Submodule.comap
        (crystalLattice C).subtype ((RatFunc.X : RatFunc ℚ) • crystalLattice C)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr h3
    exact h4 ▸ hx ▸ b.2
  · obtain ⟨ν, y, hy, hyb⟩ := h.lusztigIsCrystalBasis.basis_mem b b.2
    refine ⟨ν i + 1, ?_⟩
    rw [← hyb, onClasses_mk, onClasses_pow_mk, Submodule.Quotient.mk_eq_zero]
    change (kashiwaraE C i ^ (ν i + 1)) (star C y) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C
    rw [kashiwaraE_pow_eq_zero i (star_mem_weightSpace C hy) (Nat.lt_succ_self (ν i))]
    exact zero_mem _

/-- One has `ε*_i(b) ≤ m` exactly when `ẽ_i ^ (m + 1) x*` is in `q L(∞)`, for the class `b` of an
element `x` of `L(∞)`. -/
theorem epsilonStar_le_iff (i : I) (m : ℕ) (b : crystal C) (x : crystalLattice C)
    (hx : Submodule.Quotient.mk x = b.1) :
    epsilonStar i b ≤ m ↔ (kashiwaraE C i ^ (m + 1)) (star C x) ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
  have h1 := isGreatest_epsilonStar i b x hx
  refine ⟨fun hle => ?_, fun hmem => not_lt.mp fun hlt => h1.1 ?_⟩
  · by_contra hne
    exact absurd (h1.2 hne) (by omega)
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hlt)
    rw [ht, pow_add, Module.End.mul_apply]
    exact kashiwaraE_pow_mem_X_smul (IntegrableModule.RootForm.loopOutput C) i t hmem

/-- The members `b` of `B(∞)` with `ε*_i(b) ≤ ⟨h_i, λ⟩` for all `i` are those that survive in
`V(λ)`. -/
theorem highestWeightSubset_eq_surviving (W : WeightLattice C P) (lam : P)
    (hlam : W.IsDominant lam) : highestWeightSubset W lam = surviving W lam hlam := by
  ext b
  obtain ⟨h1, h2, y, hy, hyb⟩ := (eq_globalElement_iff b _).mp rfl
  have hG : (y : LusztigAlgebraB C) ∈ globalBasis C := by
    rw [← IntegralGlobalBasisSanity.eq_globalBasis]
    exact ⟨hy ▸ h1, y.2, hy ▸ h2, y, rfl, hyb ▸ b.2⟩
  have h3 := smul_vector_eq_zero_iff_of_mem_globalBasis (IntegrableModule.labels W lam) hG
  change (∀ i, (epsilonStar i b : ℤ) ≤ W.coroot i lam) ↔
    globalElement b • IntegrableModule.RootForm.vector C (IntegrableModule.labels W lam) ≠ 0
  rw [← hy, ne_eq, h3, not_exists]
  refine forall_congr' fun i => ?_
  rw [not_not, ← epsilonStar_le_iff i _ b y hyb, IntegrableModule.le_labels_iff W hlam i]

/-- For a weight `λ` that is not dominant the subset is empty. -/
theorem highestWeightSubset_eq_empty (W : WeightLattice C P) (lam : P)
    (hlam : ¬ W.IsDominant lam) : highestWeightSubset W lam = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hb => hlam fun i => (Int.natCast_nonneg _).trans (hb i)

/-- For a dominant weight `λ` the class of `1` lies in the subset for `λ`. -/
theorem one_mem_highestWeightSubset (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)
    (b : crystal C) (x : crystalLattice C) (hx : (x : LusztigAlgebraB C) = 1)
    (hb : Submodule.Quotient.mk x = b.1) : b ∈ highestWeightSubset W lam := by
  rw [highestWeightSubset_eq_surviving W lam hlam]
  exact SurvivingSanity.one_mem_surviving W lam hlam b x hx hb

/-- For a dominant weight `λ` the class of `θ_i^(n)` lies in the subset for `λ` exactly when
`n ≤ ⟨h_i, λ⟩`. -/
theorem dividedPower_mem_highestWeightSubset_iff (W : WeightLattice C P) (lam : P)
    (hlam : W.IsDominant lam) (i : I) (n : ℕ) (b : crystal C) (x : crystalLattice C)
    (hx : (x : LusztigAlgebraB C) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n)
    (hb : Submodule.Quotient.mk x = b.1) :
    b ∈ highestWeightSubset W lam ↔ (n : ℤ) ≤ W.coroot i lam := by
  rw [highestWeightSubset_eq_surviving W lam hlam]
  exact SurvivingSanity.dividedPower_mem_surviving_iff W lam hlam i n b x hx hb

/-- The class of `θ_i^(n)` has `ε*_i = n`. -/
theorem epsilonStar_dividedPower (i : I) (n : ℕ) (b : crystal C) (x : crystalLattice C)
    (hx : (x : LusztigAlgebraB C) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n)
    (hb : Submodule.Quotient.mk x = b.1) : epsilonStar i b = n := by
  refine le_antisymm ?_ ((isGreatest_epsilonStar i b x hb).2 ?_)
  · rw [epsilonStar_le_iff i n b x hb, hx, star_dividedPower,
      kashiwaraE_pow_eq_zero i (dividedPower_theta_mem_weightSpace C _ i n) (by simp)]
    exact zero_mem _
  · have h := kashiwaraE_pow_dividedPower_mul C i n (der_one C i)
    rw [mul_one] at h
    rw [Set.mem_ofPred_eq, hx, star_dividedPower, h]
    exact one_not_mem_smul_monomialSpan C

/-- For two indices with `⟨h_i, α_j⟩ < 0` the class of `θ_i θ_j` has `ε_i ≠ 0` and `ε*_i = 0`. -/
theorem epsilonStar_theta_mul_theta {i j : I} (hij : C.cartan i j < 0) (b : crystal C)
    (x : crystalLattice C) (hx : (x : LusztigAlgebraB C) = theta C i * theta C j)
    (hb : Submodule.Quotient.mk x = b.1) :
    epsilon (IntegrableModule.RootForm.loopOutput C).lusztigIsCrystalBasis i b ≠ 0 ∧
      epsilonStar i b = 0 := by
  have h := IntegrableModule.RootForm.loopOutput C
  have hne : j ≠ i := by
    rintro rfl
    rw [C.cartan_diag] at hij
    exact absurd hij (by norm_num)
  refine ⟨fun h0 => ?_, ?_⟩
  · have h1 : ∀ k, (kashiwaraE C i ^ k) (x : LusztigAlgebraB C) ∉
        (RatFunc.X : RatFunc ℚ) • crystalLattice C → k ≤ 0 := fun k hk =>
      h0 ▸ (InfinityCrystalSanity.isGreatest_epsilon h.lusztigIsCrystalBasis i b x hb).2 hk
    refine absurd (h1 1 fun hj => ?_) (by norm_num)
    rw [pow_one, hx, kashiwaraE_theta_mul_theta_of_ne C hne] at hj
    have h2 := h.kashiwaraE_mem_X_smul j hj
    rw [kashiwaraE_theta] at h2
    exact one_not_mem_smul_monomialSpan C h2
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -C.pairing i j = (m : ℤ) + 1 := by
      have h1 : C.pairing i j < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast C.d_pos i) hij
      exact ⟨(-C.pairing i j - 1).toNat, by omega⟩
    have h2 : theta C j ∈ crystalLattice C :=
      dividedPower_theta_one C j ▸ dividedPower_theta_mem_monomialSpan C j 1
    rw [← Nat.le_zero, epsilonStar_le_iff i 0 b x hb, hx, zero_add, pow_one,
      LusztigAlgebraB.star_mul, star_theta, star_theta, kashiwaraE_theta_mul_theta_of_ne' C hne, hm,
      zpow_add_one₀ RatFunc.X_ne_zero, zpow_natCast, mul_smul]
    exact Submodule.smul_mem _ (⟨_, pow_mem Crystal.X_mem_regularAtZero m⟩ : Crystal.regularAtZero)
      (Submodule.smul_mem_pointwise_smul _ _ _ h2)

end Published3.HighestWeightSubsetSanity

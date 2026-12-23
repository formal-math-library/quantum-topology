import Canon.Skein.Cluster.FockGoncharov.EnsembleProjection

noncomputable section

namespace ClusterEnsemble.EnsembleProjectionSanity

open Module LatticeSeed

/-- The lattice seed of `(I, I₀, ε, d)` has exchange function `ε`. -/
theorem toLatticeSeed_ε {I : Type} [Fintype I] [DecidableEq I] (t : Seed I) (i j : I) :
    t.toLatticeSeed.toSeed.ε i j = t.ε i j := by
  have hj : (t.d j : ℚ) ≠ 0 := by exact_mod_cast (t.d_pos j).ne'
  change t.toLatticeSeed.form (Pi.basisFun ℤ I i) (Pi.basisFun ℤ I j) * t.d j = _
  simp only [Seed.toLatticeSeed, Pi.basisFun_apply, LinearMap.mk₂_apply, Pi.single_apply,
    Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [div_mul_cancel₀ _ hj]

/-- Rank two, `I₀ = ∅`, `d = (1, 2)`, `ε_01 = 2`, `ε_10 = −1` (the seed `B₂`): `ε` is not
skew-symmetric, so its transpose is not its negative. -/
def seedB2 : Seed (Fin 2) where
  frozen := ∅
  ε := !![0, 2; -1, 0]
  ε_int i j _ := ⟨!![0, 2; -1, 0] i j, by fin_cases i <;> fin_cases j <;> norm_num⟩
  d := ![1, 2]
  d_pos i := by fin_cases i <;> decide
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The lattice seed of `B₂`. -/
abbrev B2 : LatticeSeed (Fin 2) (Fin 2 → ℤ) := seedB2.toLatticeSeed

/-- `B₂`: `p^* e_0 = ⌊ε_00⌋ f_0 + ⌊ε_01⌋ f_1 = 2 f_1`, i.e. `p^* X_0 = A_1^2`. -/
theorem pLattice_B2 : pLattice B2 (B2.basis 0) = (2 : ℤ) • B2.quasidualBasis 1 := by
  have h00 : B2.toSeed.ε 0 0 = 0 := toSeed_ε_self _ 0
  have h01 : B2.toSeed.ε 0 1 = 2 := by rw [toLatticeSeed_ε]; rfl
  rw [pLattice_basis, Fin.sum_univ_two, h00, h01, Int.floor_zero, zero_smul, zero_add,
    show ⌊(2 : ℚ)⌋ = 2 by norm_num]

/-- Off the regime: `I = I₀ = {0, 1}`, `d = 1`, `ε_01 = 1/2 = −ε_10`. -/
def halfSeed : Seed (Fin 2) where
  frozen := Set.univ
  ε := !![0, 1 / 2; -1 / 2, 0]
  ε_int _ _ h := absurd ⟨trivial, trivial⟩ h
  d _ := 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- `halfSeed`: `p^* e_1 = ⌊ε_10⌋ f_0 + ⌊ε_11⌋ f_1 = −f_0`, the floor of (11)'s `A_0^{-1/2}`. -/
theorem halfSeed_pLattice :
    pLattice halfSeed.toLatticeSeed (halfSeed.toLatticeSeed.basis 1) =
      -halfSeed.toLatticeSeed.quasidualBasis 0 := by
  have h10 : halfSeed.toLatticeSeed.toSeed.ε 1 0 = -1 / 2 := by rw [toLatticeSeed_ε]; rfl
  have h11 : halfSeed.toLatticeSeed.toSeed.ε 1 1 = 0 := toSeed_ε_self _ 1
  rw [pLattice_basis, Fin.sum_univ_two, h10, h11, Int.floor_zero, zero_smul, add_zero,
    show ⌊(-1 / 2 : ℚ)⌋ = -1 by norm_num [Int.floor_eq_iff], neg_one_smul]

end ClusterEnsemble.EnsembleProjectionSanity

#print axioms ClusterEnsemble.EnsembleProjectionSanity.pLattice_B2
#print axioms ClusterEnsemble.EnsembleProjectionSanity.halfSeed_pLattice

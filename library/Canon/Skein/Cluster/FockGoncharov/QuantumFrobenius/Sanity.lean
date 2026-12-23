import Canon.Skein.Cluster.FockGoncharov.QuantumFrobenius

noncomputable section

open LinearMap.BilinForm LinearMap.BilinForm.QuantumTorus

namespace QuantumFrobeniusSanity

section General

variable {R : Type*} [CommRing R] {Λ : Type*} [AddCommGroup Λ] {q : Rˣ}
  {B : LinearMap.BilinForm ℤ Λ} {N : ℕ}

/-- `X_a X_b = q^{(a,b)} X_{a+b}`. -/
theorem monomial_mul (a b : Λ) : monomial R q B a * monomial R q B b =
    algebraMap R _ ↑(q ^ B a b) * monomial R q B (a + b) := by
  simp only [monomial]
  rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

/-- `X_0 = 1`. -/
theorem monomial_zero : monomial R q B 0 = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

/-- `X_v^n = X_{nv}` when `(v, v) = 0`. -/
theorem monomial_pow {v : Λ} (hv : B v v = 0) (n : ℕ) :
    monomial R q B v ^ n = monomial R q B (n • v) := by
  induction n with
  | zero => rw [pow_zero, zero_smul, monomial_zero]
  | succ n ih =>
    rw [pow_succ, ih, monomial_mul, succ_nsmul]
    simp only [map_nsmul, LinearMap.smul_apply, hv, smul_zero, zpow_zero, Units.val_one, map_one,
      one_mul]

/-- `F_N^* Y_v = X_{Nv}`. -/
theorem frobeniusMap_single (hN : q ^ N = 1) (v : Λ) :
    frobeniusMap q B N hN (AddMonoidAlgebra.single v 1) = monomial R q B (N • v) := by
  rw [frobeniusMap, AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- `q^{(Nv, w)} = q^{(w, Nv)} = 1` when `q^N = 1`. -/
theorem zpow_nsmul_eq_one (hN : q ^ N = 1) (v w : Λ) :
    q ^ B (N • v) w = 1 ∧ q ^ B w (N • v) = 1 := by
  simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
  rw [zpow_mul, zpow_natCast, hN, one_zpow, zpow_mul, zpow_natCast, hN, one_zpow]
  exact ⟨rfl, rfl⟩

/-- FG's defining formula: if `(v, v) = 0` (every `v`, for a skew form), then
`F_N^* Y_v = X_v^N`. -/
theorem frobeniusMap_single_eq_pow (hN : q ^ N = 1) {v : Λ} (hv : B v v = 0) :
    frobeniusMap q B N hN (AddMonoidAlgebra.single v 1) = monomial R q B v ^ N := by
  rw [frobeniusMap_single, monomial_pow hv]

/-- Agreement with Korinman's Frobenius `Fr_ω : T_{q^{N²}} → T_q`: both send the generator of
weight `v` to `X_{Nv}`. -/
theorem frobeniusMap_single_eq_frobenius (hN : q ^ N = 1) (v : Λ) :
    frobeniusMap q B N hN (AddMonoidAlgebra.single v 1) =
      frobenius q B N (monomial R (q ^ ((N : ℤ) ^ 2)) B v) := by
  rw [frobeniusMap_single]
  simp only [QuantumTorus.frobenius, QuantumTorus.map, monomial,
    RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, AddMonoidHom.mk'_apply]

/-- The image of `F_N^*` commutes with every generator `X_w` of `T_Λ`, for any form. -/
theorem frobeniusMap_mul_comm (hN : q ^ N = 1) (v w : Λ) :
    frobeniusMap q B N hN (AddMonoidAlgebra.single v 1) * monomial R q B w =
      monomial R q B w * frobeniusMap q B N hN (AddMonoidAlgebra.single v 1) := by
  rw [frobeniusMap_single, monomial_mul, monomial_mul, (zpow_nsmul_eq_one hN v w).1,
    (zpow_nsmul_eq_one hN v w).2, add_comm]

end General

section RankTwo

/-- The unit `q = 2` of `ZMod 7`, a primitive cube root of unity. -/
def q7 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

theorem q7_pow_three : q7 ^ 3 = 1 := Units.ext (by decide)

/-- The rank-two form `(e₁, e₂) = 1`. -/
abbrev form2 : LinearMap.BilinForm ℤ (Fin 2 → ℤ) := Matrix.toBilin' !![0, 1; -1, 0]

/-- `X₁ = X_{e₁}` in the rank-two torus over `ZMod 7` at `q = 2`. -/
abbrev X₁ : QuantumTorus (ZMod 7) q7 form2 := monomial (ZMod 7) q7 form2 (Pi.single 0 1)

/-- `X₂ = X_{e₂}` in the rank-two torus over `ZMod 7` at `q = 2`. -/
abbrev X₂ : QuantumTorus (ZMod 7) q7 form2 := monomial (ZMod 7) q7 form2 (Pi.single 1 1)

/-- The preferred basis of `T_q` is the family of monomials. -/
theorem basis_apply (k : Fin 2 → ℤ) : basis q7 form2 k = monomial (ZMod 7) q7 form2 k := by
  rw [basis, Module.Basis.coe_mk]

/-- Test (FG p. 33): for `q = 2 ∈ ZMod 7` and `N = 3`, `F_3^* Y₁ = X₁³`. -/
theorem rankTwo_frobeniusMap_Y₁ :
    rankTwoFrobeniusMap (ZMod 7) q7 3 q7_pow_three (AddMonoidAlgebra.single (Pi.single 0 1) 1) =
      X₁ ^ 3 :=
  frobeniusMap_single_eq_pow q7_pow_three (by
    simp only [Int.reduceNeg, Fin.isValue, Matrix.toBilin'_single, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one])

/-- For `q = 2 ∈ ZMod 7` and `N = 3`, `F_3^* Y₁` commutes with `X₂`, but `X₁` itself does not:
`X₁ X₂ = q² X₂ X₁` with `q² = 4 ≠ 1`. -/
theorem rankTwo_frobeniusMap_central_not_X₁ :
    rankTwoFrobeniusMap (ZMod 7) q7 3 q7_pow_three (AddMonoidAlgebra.single (Pi.single 0 1) 1) *
        X₂ = X₂ *
      rankTwoFrobeniusMap (ZMod 7) q7 3 q7_pow_three (AddMonoidAlgebra.single (Pi.single 0 1) 1) ∧
    X₁ * X₂ ≠ X₂ * X₁ := by
  refine ⟨frobeniusMap_mul_comm q7_pow_three _ _, fun h => ?_⟩
  rw [monomial_mul, monomial_mul, add_comm (Pi.single 1 1), ← Algebra.smul_def,
    ← Algebra.smul_def, ← basis_apply] at h
  have h' := congrArg (fun x => (basis q7 form2).repr x (Pi.single 0 1 + Pi.single 1 1)) h
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, Finsupp.single_eq_same,
    form2, Matrix.toBilin'_single] at h'
  revert h'
  simp only [q7, Int.reduceNeg, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, zpow_ofNat, pow_one,
    smul_eq_mul, mul_one, zpow_neg, Units.inv_mk, imp_false]
  decide

/-- Non-instance: `F_3^* Y₁ ≠ X₁`: the Frobenius map is not the naive identification `Y_v ↦ X_v`. -/
theorem rankTwo_frobeniusMap_ne_X₁ :
    rankTwoFrobeniusMap (ZMod 7) q7 3 q7_pow_three (AddMonoidAlgebra.single (Pi.single 0 1) 1) ≠
      X₁ := by
  rw [rankTwoFrobeniusMap, frobeniusMap_single, X₁, ← basis_apply, ← basis_apply]
  intro h
  have : Fact (1 < 7) := ⟨by decide⟩
  have := congrFun ((basis q7 form2).injective h) 0
  simp only [Fin.isValue, Pi.smul_apply, Pi.single_eq_same, Int.nsmul_eq_mul, Nat.cast_ofNat,
    mul_one, OfNat.ofNat_ne_one] at this

end RankTwo

end QuantumFrobeniusSanity

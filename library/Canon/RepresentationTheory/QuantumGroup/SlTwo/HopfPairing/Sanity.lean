import Canon.RepresentationTheory.QuantumGroup.SlTwo.HopfPairing
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.Core

noncomputable section

open TensorProduct QuantumSl2.DrinfeldJimbo

namespace SlTwoHopfPairing.Sanity

variable {k : Type*} [Field k]

/-- `O_{q²}(SL₂)` at `q² = 1` satisfies the classical determinant relation `ad - bc = 1`.
Catalogue: qt-def-quantum-coordinate-ring-of-sl-2. -/
theorem det_eq_one_of_q_eq_one :
    (QuantumSLTwo.gen 0 0 * QuantumSLTwo.gen 1 1 - QuantumSLTwo.gen 0 1 * QuantumSLTwo.gen 1 0 :
      QuantumSLTwo k ((1 : kˣ) ^ 2)) = 1 := by
  have h := RingQuot.mkAlgHom_rel k (QuantumSLTwo.Rel.ad (k := k) (q := (1 : kˣ) ^ 2))
  simp only [map_mul, map_add, map_one, one_pow, inv_one, Units.val_one, one_smul] at h
  rw [h, add_sub_cancel_right]

/-- `E = 1!·E⁽¹⁾`: the first divided power is the generator itself.
Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem dividedPower_one (q : kˣ) {B : Type*} [Ring B] [Algebra k B] (x : B) :
    dividedPower q x 1 = x := by
  simp [dividedPower, balancedFactorial, balancedInt]

/-- `[2]! = q² + q⁻²`: `(q² + q⁻²) E⁽²⁾ = E²`; fails for the factorial in `q` instead of `q²`.
Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem dividedPower_two (q : kˣ) (h : (q : k) ^ 4 ≠ -1) {B : Type*} [Ring B] [Algebra k B]
    (x : B) : ((q : k) ^ 2 + (q : k)⁻¹ ^ 2) • dividedPower q x 2 = x ^ 2 := by
  have hq : (q : k) ≠ 0 := q.ne_zero
  have hv : balancedFactorial (q ^ 2) 2 = (q : k) ^ 2 + (q : k)⁻¹ ^ 2 := by
    simp [balancedFactorial, balancedInt, Finset.prod_range_succ, Finset.sum_range_succ]
    try ring
  have hne : (q : k) ^ 2 + (q : k)⁻¹ ^ 2 ≠ 0 := by
    intro h0
    apply h
    field_simp at h0
    linear_combination h0
  rw [dividedPower, hv, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- `dividedPower` is the Habiro–Lê divided power `balancedDividedPower` at `v = q`, `d = 2`:
both are `([n]_{q²}!)⁻¹ • xⁿ`, so the two definitions agree (not a redefinition in disguise).
Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem dividedPower_eq_balancedDividedPower (q : kˣ) {B : Type*} [Ring B] [Algebra k B] (x : B)
    (n : ℕ) : dividedPower q x n = QuantumGroup.balancedDividedPower q 2 x n := by
  simp only [dividedPower, QuantumGroup.balancedDividedPower]
  norm_cast

/-- Induction over `O_{q²}(SL₂)` over `ℚ` at `q = 1`: scalars, generators, products, sums.
Catalogue: qt-def-quantum-coordinate-ring-of-sl-2. -/
theorem induction_O_of_q_eq_one {P : QuantumSLTwo ℚ ((1 : ℚˣ) ^ 2) → Prop}
    (h0 : ∀ r, P (algebraMap ℚ _ r))
    (h1 : ∀ i j, P (QuantumSLTwo.gen i j)) (hmul : ∀ a b, P a → P b → P (a * b))
    (hadd : ∀ a b, P a → P b → P (a + b)) (y : QuantumSLTwo ℚ ((1 : ℚˣ) ^ 2)) : P y := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ (QuantumSLTwo.Rel ℚ ((1 : ℚˣ) ^ 2)) y
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact h0 r
  | grade1 ij => exact h1 ij.1 ij.2
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb

section Transmutation

variable {R : Type*} [CommRing R] {H : Type*} [Ring H] [HopfAlgebra R H]

/-- Agreement of `HopfAlgebra.transmutedMul` with CL (104), Example 4.16: if
`(Δ ⊗ id) Δ x = x₁ ⊗ x₂ ⊗ x₃` and `Δ y = y₁ ⊗ y₂` then `x ∗ y = x₂ y₂ ρ(S(x₁) x₃ ⊗ S(y₁))`
(reading the source's `S(x''x'''''')` as `S(x₁) x₃`, Majid's covariantized product).
Catalogue: qt-def-transmutation-braided-group-associated-to-a-dual-quasitriang. -/
theorem transmutedMul_agreement (r : H →ₗ[R] H →ₗ[R] R) {x x' x₁ x₂ x₃ y y₁ y₂ : H}
    (hx : Coalgebra.comul (R := R) x = x₁ ⊗ₜ x') (hx' : Coalgebra.comul (R := R) x' = x₂ ⊗ₜ x₃)
    (hy : Coalgebra.comul (R := R) y = y₁ ⊗ₜ y₂) :
    HopfAlgebra.transmutedMul r (x ⊗ₜ y) =
      r (HopfAlgebra.antipode R x₁ * x₃) (HopfAlgebra.antipode R y₁) • (x₂ * y₂) := by
  simp only [HopfAlgebra.transmutedMul, HopfAlgebra.sandwichComul, LinearMap.comp_apply,
    TensorProduct.map_tmul, hx, LinearMap.lTensor_tmul, hx']
  simp [hy]

/-- Agreement of `HopfAlgebra.sandwichComul (μ ∘ (S ⊗ id))` with the coaction (103): if
`(Δ ⊗ id) Δ x = x₁ ⊗ x₂ ⊗ x₃` then it sends `x` to `x₂ ⊗ S(x₁) x₃`.
Catalogue: qt-def-transmutation-braided-group-associated-to-a-dual-quasitriang. -/
theorem sandwichComul_agreement {x x' x₁ x₂ x₃ : H}
    (hx : Coalgebra.comul (R := R) x = x₁ ⊗ₜ x') (hx' : Coalgebra.comul (R := R) x' = x₂ ⊗ₜ x₃) :
    HopfAlgebra.sandwichComul
        (LinearMap.mul' R H ∘ₗ TensorProduct.map (HopfAlgebra.antipode R) LinearMap.id) x =
      x₂ ⊗ₜ (HopfAlgebra.antipode R x₁ * x₃) := by
  simp only [HopfAlgebra.sandwichComul, LinearMap.comp_apply, hx, LinearMap.lTensor_tmul, hx']
  simp

/-- Agreement of `HopfAlgebra.transmutedMul` with the covariantized product (104) of CL
Example 4.16, stated with the coproduct written as a typed map: if
`(Δ ⊗ id) Δ x = x₁ ⊗ x₂ ⊗ x₃` and `Δ y = y₁ ⊗ y₂` then `x ∗ y = ρ(S(x₁) x₃ ⊗ S(y₁)) x₂ y₂`.
Catalogue: qt-def-transmutation-braided-group-associated-to-a-dual-quasitriang. -/
theorem transmutedMul_tmul_agreement (r : H →ₗ[R] H →ₗ[R] R) {x x' x₁ x₂ x₃ y y₁ y₂ : H}
    (hx : (Coalgebra.comul : H →ₗ[R] H ⊗[R] H) x = x₁ ⊗ₜ x')
    (hx' : (Coalgebra.comul : H →ₗ[R] H ⊗[R] H) x' = x₂ ⊗ₜ x₃)
    (hy : (Coalgebra.comul : H →ₗ[R] H ⊗[R] H) y = y₁ ⊗ₜ y₂) :
    HopfAlgebra.transmutedMul r (x ⊗ₜ y) =
      r (HopfAlgebra.antipode R x₁ * x₃) (HopfAlgebra.antipode R y₁) • (x₂ * y₂) :=
  transmutedMul_agreement r hx hx' hy

end Transmutation

/-- At `q = 2` over `ℚ`, the second divided power of `3` is `3² / [2]_{q²}! = 9 / (17/4)`
`= 36/17`. The plain power gives `9`, the classical `9/2`, and the factorial in `q` in place of
`q²` gives `9 / (q + q⁻¹) = 18/5`.
Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem dividedPower_three_sq_at_two :
    dividedPower (Units.mk0 (2 : ℚ) two_ne_zero) (3 : ℚ) 2 = 36 / 17 := by
  simp [dividedPower, balancedFactorial, balancedInt, Finset.prod_range_succ,
    Finset.sum_range_succ]
  norm_num

namespace BaseChange

/-- The Cartan matrix `(2)` of `sl₂`. -/
abbrev cartanA : Matrix Unit Unit ℤ := .of fun _ _ => 2

/-- The symmetriser `d = 2` of `lusztigFormAt`. -/
abbrev symD : Unit → ℕ := fun _ => 2

variable (k : Type) [Field k]

/-- `[2]_{v²} = v² + v⁻²` in `k(v)`. -/
abbrev two2 : RatFunc k := RatFunc.X ^ 2 + RatFunc.X⁻¹ ^ 2

/-- The matrices of `E`, `F`, `K^{±1}` on `V(2)` over `k(v)`. -/
def v2Gen : QuantumGroup.Gen Unit → Matrix (Fin 3) (Fin 3) (RatFunc k)
  | .E _ => !![0, two2 k, 0; 0, 0, 1; 0, 0, 0]
  | .F _ => !![0, 0, 0; 1, 0, 0; 0, two2 k, 0]
  | .K _ => !![RatFunc.X ^ 4, 0, 0; 0, 1, 0; 0, 0, RatFunc.X⁻¹ ^ 4]
  | .Kinv _ => !![RatFunc.X⁻¹ ^ 4, 0, 0; 0, 1, 0; 0, 0, RatFunc.X ^ 4]

/-- `V(2)` as a representation of `U_v^rat`: the matrices respect the relations. -/
def v2Rep :
    QuantumGroup.Uvrat k cartanA symD →ₐ[RatFunc k] Matrix (Fin 3) (Fin 3) (RatFunc k) :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (v2Gen k), by
    have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    rintro _ _ ⟨⟩
    all_goals first
      | (exfalso; exact ‹_ ≠ _› (Subsingleton.elim _ _))
      | (ext i j; fin_cases i <;> fin_cases j <;>
          simp [v2Gen, QuantumGroup.ratParam, Matrix.mul_apply, Fin.sum_univ_three] <;>
          field_simp <;> (try simp) <;> (try ring_nf) <;> (try simp))⟩

/-- `V(2)` on a generator. -/
theorem v2Rep_gen (g : QuantumGroup.Gen Unit) :
    v2Rep k (QuantumGroup.UqAt.gen cartanA symD (QuantumGroup.ratParam k) g) = v2Gen k g := by
  simp [v2Rep, QuantumGroup.UqAt.gen]

/-- `E² = [2] e₀₂` on `V(2)`. -/
theorem v2E_sq : v2Gen k (.E ()) ^ 2 = two2 k • !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [v2Gen, sq, Matrix.mul_apply, Fin.sum_univ_three]

/-- `E³ = 0` on `V(2)`. -/
theorem v2E_cube : v2Gen k (.E ()) ^ 3 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [v2Gen, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

/-- `F² = [2] e₂₀` on `V(2)`. -/
theorem v2F_sq : v2Gen k (.F ()) ^ 2 = two2 k • !![0, 0, 0; 0, 0, 0; 1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [v2Gen, sq, Matrix.mul_apply, Fin.sum_univ_three]

/-- `F³ = 0` on `V(2)`. -/
theorem v2F_cube : v2Gen k (.F ()) ^ 3 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [v2Gen, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

/-- `[2]_{v²}! = v² + v⁻²`. -/
theorem bf_two : balancedFactorial (QuantumGroup.ratParam k ^ symD ()) 2 = two2 k := by
  simp [balancedFactorial, balancedInt, Finset.prod_range_succ, Finset.sum_range_succ,
    QuantumGroup.ratParam]
  try ring

/-- `v² + v⁻² ≠ 0` in `k(v)`: `v² (v² + v⁻²) = v⁴ + 1` is a nonzero polynomial. -/
theorem two2_ne_zero : two2 k ≠ 0 := by
  intro h
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have e : (RatFunc.X : RatFunc k) ^ 2 * two2 k = RatFunc.X ^ 4 + 1 := by
    simp only [two2]
    field_simp
    try ring
  rw [h, mul_zero] at e
  have hp : (Polynomial.X ^ 4 + 1 : Polynomial k) ≠ 0 := fun hp => by
    simpa using congrArg (Polynomial.coeff · 0) hp
  apply hp
  apply RatFunc.algebraMap_injective k
  rw [map_add, map_pow, RatFunc.algebraMap_X, map_one, map_zero]
  exact e.symm

variable {k}

/-- `v` is regular at `q`. -/
theorem X_mem_regularAt (q : kˣ) :
    (RatFunc.X : RatFunc k) ∈ QuantumGroup.regularAt k (q : k) := by
  change Polynomial.eval₂ _ _ (RatFunc.denom (RatFunc.X : RatFunc k)) ≠ 0
  simp only [RatFunc.denom_X, Polynomial.eval₂_one, ne_eq, one_ne_zero, not_false_eq_true]

/-- `v⁻¹` is regular at a unit `q`. -/
theorem X_inv_mem_regularAt (q : kˣ) :
    (RatFunc.X⁻¹ : RatFunc k) ∈ QuantumGroup.regularAt k (q : k) := by
  have hq : (q : k) ≠ 0 := q.ne_zero
  change Polynomial.eval₂ _ _ (RatFunc.denom (RatFunc.X⁻¹ : RatFunc k)) ≠ 0
  intro h
  have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _
    (RatFunc.denom_inv_dvd RatFunc.X_ne_zero) h
  simp only [RatFunc.num_X, Polynomial.eval₂_X, hq] at this

/-- The matrices over the functions regular at `q`, inside `M₃(k(v))`. -/
abbrev regMat (q : kˣ) : Matrix (Fin 3) (Fin 3) (QuantumGroup.regularAt k (q : k)) →ₐ[k]
    Matrix (Fin 3) (Fin 3) (RatFunc k) :=
  (QuantumGroup.regularAt k (q : k)).val.mapMatrix

/-- Forgetting regularity is injective on matrices. -/
theorem regMat_injective (q : kˣ) : Function.Injective (regMat (k := k) q) := fun _ _ h =>
  Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)

/-- A matrix with entries regular at `q` lies in the image of `regMat q`. -/
theorem mem_range_regMat (q : kˣ) (M : Matrix (Fin 3) (Fin 3) (RatFunc k))
    (h : ∀ i j, M i j ∈ QuantumGroup.regularAt k (q : k)) : M ∈ (regMat q).range :=
  ⟨Matrix.of fun i j => ⟨M i j, h i j⟩, Matrix.ext fun _ _ => rfl⟩

/-- The generators act on `V(2)` by matrices with entries regular at `q`. -/
theorem v2Gen_mem (q : kˣ) (g : QuantumGroup.Gen Unit) : v2Gen k g ∈ (regMat q).range := by
  have hX := X_mem_regularAt (k := k) q
  have hXi := X_inv_mem_regularAt (k := k) q
  apply mem_range_regMat
  intro i j
  rcases g with _ | _ | _ | _ <;> fin_cases i <;> fin_cases j <;>
    simp [v2Gen, -inv_pow] <;>
    first
      | exact pow_mem hX _
      | exact pow_mem hXi _
      | exact add_mem (pow_mem hX _) (pow_mem hXi _)

variable (k) in
/-- `V(2)` restricted to the generic form `U_v^L`. -/
def v2Res : QuantumGroup.lusztigForm k cartanA symD →ₐ[k] Matrix (Fin 3) (Fin 3) (RatFunc k) :=
  ((v2Rep k).restrictScalars k).comp (QuantumGroup.lusztigForm k cartanA symD).val

/-- `U_v^L` acts on `V(2)` by matrices with entries regular at `q`: true of `v^{±1}`, of
`K^{±n}`, and of the divided powers, which are `1`, `E`, a matrix unit, then `0`. -/
theorem v2Res_mem (q : kˣ) (x : QuantumGroup.lusztigForm k cartanA symD) :
    v2Res k x ∈ (regMat q).range := by
  obtain ⟨x, hx⟩ := x
  suffices h : QuantumGroup.lusztigForm k cartanA symD ≤
      ((regMat q).range).comap ((v2Rep k).restrictScalars k) from h hx
  refine Algebra.adjoin_le ?_
  rintro x ((rfl | rfl) | ⟨⟨g, n⟩, rfl⟩)
  · show (v2Rep k).restrictScalars k (algebraMap (RatFunc k) _ RatFunc.X) ∈ (regMat q).range
    rw [AlgHom.restrictScalars_apply, AlgHom.commutes]
    exact mem_range_regMat q _ fun i j => by
      simp only [Matrix.algebraMap_matrix_apply, Algebra.algebraMap_self, RingHom.id_apply]
      split_ifs
      · exact X_mem_regularAt q
      · exact zero_mem _
  · show (v2Rep k).restrictScalars k (algebraMap (RatFunc k) _ RatFunc.X⁻¹) ∈ (regMat q).range
    rw [AlgHom.restrictScalars_apply, AlgHom.commutes]
    exact mem_range_regMat q _ fun i j => by
      simp only [Matrix.algebraMap_matrix_apply, Algebra.algebraMap_self, RingHom.id_apply]
      split_ifs
      · exact X_inv_mem_regularAt q
      · exact zero_mem _
  · show (v2Rep k).restrictScalars k (QuantumGroup.Uvrat.dividedPower k cartanA symD g n) ∈
      (regMat q).range
    rw [AlgHom.restrictScalars_apply]
    rcases g with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
    · simp only [QuantumGroup.Uvrat.dividedPower, map_smul, map_pow, v2Rep_gen]
      rcases n with _ | _ | _ | n
      · simp [balancedFactorial]
      · simpa [balancedFactorial, balancedInt] using v2Gen_mem q (.E ())
      · rw [bf_two, v2E_sq, smul_smul, inv_mul_cancel₀ (two2_ne_zero k), one_smul]
        exact mem_range_regMat q _ fun i j => by fin_cases i <;> fin_cases j <;> simp
      · rw [show n + 1 + 1 + 1 = n + 3 by ring, pow_add, v2E_cube, mul_zero, smul_zero]
        exact zero_mem _
    · simp only [QuantumGroup.Uvrat.dividedPower, map_smul, map_pow, v2Rep_gen]
      rcases n with _ | _ | _ | n
      · simp [balancedFactorial]
      · simpa [balancedFactorial, balancedInt] using v2Gen_mem q (.F ())
      · rw [bf_two, v2F_sq, smul_smul, inv_mul_cancel₀ (two2_ne_zero k), one_smul]
        exact mem_range_regMat q _ fun i j => by fin_cases i <;> fin_cases j <;> simp
      · rw [show n + 1 + 1 + 1 = n + 3 by ring, pow_add, v2F_cube, mul_zero, smul_zero]
        exact zero_mem _
    · simp only [QuantumGroup.Uvrat.dividedPower, map_pow, v2Rep_gen]
      exact pow_mem (v2Gen_mem q _) n
    · simp only [QuantumGroup.Uvrat.dividedPower, map_pow, v2Rep_gen]
      exact pow_mem (v2Gen_mem q _) n

/-- `V(2)` on `U_v^L`, with entries regular at `q`. -/
def v2Reg (q : kˣ) : QuantumGroup.lusztigForm k cartanA symD →ₐ[k]
    Matrix (Fin 3) (Fin 3) (QuantumGroup.regularAt k (q : k)) :=
  (AlgEquiv.ofInjective (regMat q) (regMat_injective q)).symm.toAlgHom.comp
    ((v2Res k).codRestrict _ (v2Res_mem q))

/-- `v2Reg` is `v2Res` with regularity remembered. -/
theorem regMat_v2Reg (q : kˣ) (x : QuantumGroup.lusztigForm k cartanA symD) :
    regMat q (v2Reg q x) = v2Res k x := by
  have := AlgEquiv.ofInjective_apply (regMat q) (regMat_injective q)
    ((AlgEquiv.ofInjective _ (regMat_injective q)).symm ⟨v2Res k x, v2Res_mem q x⟩)
  rw [AlgEquiv.apply_symm_apply] at this
  exact this.symm

/-- `V(2)` on `U_v^L`, evaluated at `v = q`. -/
def v2At (q : kˣ) : QuantumGroup.lusztigForm k cartanA symD →ₐ[k] Matrix (Fin 3) (Fin 3) k :=
  (QuantumGroup.evalAt k (q : k)).mapMatrix.comp (v2Reg q)

/-- The entries of `v2At q x` are those of `V(2)` evaluated at `v = q`. -/
theorem v2At_apply (q : kˣ) (x : QuantumGroup.lusztigForm k cartanA symD) (i j : Fin 3) :
    v2At q x i j = RatFunc.eval (RingHom.id k) (q : k) (v2Res k x i j) := by
  rw [← regMat_v2Reg q x]
  rfl

/-- `V(2)` as a representation of the base change `lusztigFormAt k q`: `v` and `q` act alike. -/
def v2Spec (q : kˣ) : lusztigFormAt k q →ₐ[k] Matrix (Fin 3) (Fin 3) k :=
  RingQuot.liftAlgHom k ⟨v2At q, fun a b ⟨ha, hb⟩ => by
    ext i j
    rw [v2At_apply, v2At_apply]
    change RatFunc.eval _ _ (v2Rep k (a : QuantumGroup.Uvrat k cartanA symD) i j) =
      RatFunc.eval _ _ (v2Rep k (b : QuantumGroup.Uvrat k cartanA symD) i j)
    rw [ha, hb, AlgHom.commutes,
      IsScalarTower.algebraMap_apply k (RatFunc k) (QuantumGroup.Uvrat k cartanA symD),
      AlgHom.commutes]
    simp only [Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp [RatFunc.algebraMap_eq_C]⟩

/-- `V(2)` sends `E⁽²⁾` of `lusztigFormAt k q` to the matrix unit `e₀₂`. -/
theorem v2Spec_E_two_apply (q : kˣ) :
    v2Spec q (RingQuot.mkAlgHom k _ ⟨QuantumGroup.Uvrat.dividedPower k cartanA symD (.E ()) 2,
      Algebra.subset_adjoin (Or.inr ⟨(.E (), 2), rfl⟩)⟩) 0 2 = 1 := by
  simp only [v2Spec, RingQuot.liftAlgHom_mkAlgHom_apply]
  rw [v2At_apply]
  change RatFunc.eval _ _
    (v2Rep k (QuantumGroup.Uvrat.dividedPower k cartanA symD (.E ()) 2) 0 2) = 1
  rw [QuantumGroup.Uvrat.dividedPower, map_smul, map_pow, v2Rep_gen, bf_two, v2E_sq, smul_smul,
    inv_mul_cancel₀ (two2_ne_zero k), one_smul]
  simp

end BaseChange

/-- `E⁽²⁾ ≠ 0` in the base change `lusztigFormAt k q`, for every field `k` and unit `q`: `V(2)`
reduced at `v = q` sends it to the matrix unit `e₀₂`. Fails for a form that sets `E⁽ⁿ⁾ = 0`
where `[n]_{q²}! = 0`, as `lusztigForm` does.
Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem lusztigFormAt_E_two_ne_zero {k : Type} [Field k] (q : kˣ) :
    (RingQuot.mkAlgHom k _ ⟨QuantumGroup.Uvrat.dividedPower k
      (.of fun _ _ => 2 : Matrix Unit Unit ℤ) (fun _ => 2) (.E ()) 2,
        Algebra.subset_adjoin (Or.inr ⟨(.E (), 2), rfl⟩)⟩ : lusztigFormAt k q) ≠ 0 := fun h => by
  have h1 := congrArg (fun x => BaseChange.v2Spec q x 0 2) h
  simp only [BaseChange.v2Spec_E_two_apply, map_zero, Matrix.zero_apply] at h1
  exact one_ne_zero h1

/-- At the generic point `q = 2` over `ℝ` the base change has `E⁽²⁾ ≠ 0`, as Lusztig's form at
a `q` with every `[n]_{q²}! ≠ 0` must (there `lusztigForm` has `E⁽²⁾ ≠ 0` too). The zero
algebra fails. (Over `ℚ` the statement meets two instances of `Algebra ℚ ℚ(v)`.)
Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem lusztigFormAt_E_two_ne_zero_at_two :
    (RingQuot.mkAlgHom ℝ _ ⟨QuantumGroup.Uvrat.dividedPower ℝ
      (.of fun _ _ => 2 : Matrix Unit Unit ℤ) (fun _ => 2) (.E ()) 2,
        Algebra.subset_adjoin (Or.inr ⟨(.E (), 2), rfl⟩)⟩ :
          lusztigFormAt ℝ (Units.mk0 (2 : ℝ) two_ne_zero)) ≠ 0 :=
  lusztigFormAt_E_two_ne_zero _

/-- `E² = (q² + q⁻²) E⁽²⁾` in `lusztigFormAt k q`: the factorial `[2]` is taken at `v²` before
`v ↦ q`, as in Lusztig's form at `q²`. Fails for the normalisation `d = 1` at `v ↦ q`, where
`E² = (q + q⁻¹) E⁽²⁾`; the two differ at `q = 2`.
Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem lusztigFormAt_E_sq {k : Type} [Field k] (q : kˣ) :
    (RingQuot.mkAlgHom k _ ⟨QuantumGroup.Uvrat.dividedPower k
      BaseChange.cartanA BaseChange.symD (.E ()) 1,
        Algebra.subset_adjoin (Or.inr ⟨(.E (), 1), rfl⟩)⟩ : lusztigFormAt k q) ^ 2 =
      ((q : k) ^ 2 + ((q⁻¹ : kˣ) : k) ^ 2) •
        (RingQuot.mkAlgHom k _ ⟨QuantumGroup.Uvrat.dividedPower k
          BaseChange.cartanA BaseChange.symD (.E ()) 2,
            Algebra.subset_adjoin (Or.inr ⟨(.E (), 2), rfl⟩)⟩ : lusztigFormAt k q) := by
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hx : algebraMap (RatFunc k) (QuantumGroup.Uvrat k BaseChange.cartanA BaseChange.symD)
      RatFunc.X ∈ QuantumGroup.lusztigForm k BaseChange.cartanA BaseChange.symD :=
    Algebra.subset_adjoin (Or.inl (Or.inl rfl))
  have hxi : algebraMap (RatFunc k) (QuantumGroup.Uvrat k BaseChange.cartanA BaseChange.symD)
      RatFunc.X⁻¹ ∈ QuantumGroup.lusztigForm k BaseChange.cartanA BaseChange.symD :=
    Algebra.subset_adjoin (Or.inl (Or.inr rfl))
  have key : (⟨QuantumGroup.Uvrat.dividedPower k BaseChange.cartanA BaseChange.symD (.E ()) 1,
        Algebra.subset_adjoin (Or.inr ⟨(.E (), 1), rfl⟩)⟩ :
          QuantumGroup.lusztigForm k BaseChange.cartanA BaseChange.symD) ^ 2 =
      ((⟨_, hx⟩ : QuantumGroup.lusztigForm k BaseChange.cartanA BaseChange.symD) ^ 2 +
        ⟨_, hxi⟩ ^ 2) *
        ⟨QuantumGroup.Uvrat.dividedPower k BaseChange.cartanA BaseChange.symD (.E ()) 2,
          Algebra.subset_adjoin (Or.inr ⟨(.E (), 2), rfl⟩)⟩ := by
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow, Subalgebra.coe_mul, Subalgebra.coe_add,
      QuantumGroup.Uvrat.dividedPower]
    rw [BaseChange.bf_two, ← map_pow, ← map_pow, ← map_add, ← Algebra.smul_def, smul_smul,
      mul_inv_cancel₀ (BaseChange.two2_ne_zero k), one_smul]
    simp [balancedFactorial, balancedInt]
  have hmx : RingQuot.mkAlgHom k
      (fun a b : QuantumGroup.lusztigForm k BaseChange.cartanA BaseChange.symD =>
        (a : QuantumGroup.Uvrat k BaseChange.cartanA BaseChange.symD) =
            algebraMap _ _ (RatFunc.X : RatFunc k) ∧
          (b : QuantumGroup.Uvrat k BaseChange.cartanA BaseChange.symD) = algebraMap k _ q)
        ⟨_, hx⟩ = algebraMap k (lusztigFormAt k q) (q : k) := by
    refine Eq.trans (b := RingQuot.mkAlgHom k _ (algebraMap k
      (QuantumGroup.lusztigForm k BaseChange.cartanA BaseChange.symD) (q : k))) ?_
      (AlgHom.commutes _ _)
    exact RingQuot.mkAlgHom_rel k ⟨rfl, rfl⟩
  have hxx : (⟨_, hxi⟩ : QuantumGroup.lusztigForm k BaseChange.cartanA BaseChange.symD) *
      ⟨_, hx⟩ = 1 := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one]
    rw [← map_mul, inv_mul_cancel₀ hX, map_one]
  have hmxi : RingQuot.mkAlgHom k
      (fun a b : QuantumGroup.lusztigForm k BaseChange.cartanA BaseChange.symD =>
        (a : QuantumGroup.Uvrat k BaseChange.cartanA BaseChange.symD) =
            algebraMap _ _ (RatFunc.X : RatFunc k) ∧
          (b : QuantumGroup.Uvrat k BaseChange.cartanA BaseChange.symD) = algebraMap k _ q)
        ⟨_, hxi⟩ = algebraMap k (lusztigFormAt k q) ((q⁻¹ : kˣ) : k) := by
    have h1 := congrArg (RingQuot.mkAlgHom k
      (fun a b : QuantumGroup.lusztigForm k BaseChange.cartanA BaseChange.symD =>
        (a : QuantumGroup.Uvrat k BaseChange.cartanA BaseChange.symD) =
            algebraMap _ _ (RatFunc.X : RatFunc k) ∧
          (b : QuantumGroup.Uvrat k BaseChange.cartanA BaseChange.symD) = algebraMap k _ q)) hxx
    rw [map_mul, hmx, map_one] at h1
    calc _ = RingQuot.mkAlgHom k _ ⟨_, hxi⟩ * (algebraMap k (lusztigFormAt k q) (q : k) *
          algebraMap k _ ((q⁻¹ : kˣ) : k)) := by
            rw [← map_mul, Units.mul_inv, map_one, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  have h := congrArg (RingQuot.mkAlgHom k
      (fun a b : QuantumGroup.lusztigForm k BaseChange.cartanA BaseChange.symD =>
        (a : QuantumGroup.Uvrat k BaseChange.cartanA BaseChange.symD) =
            algebraMap _ _ (RatFunc.X : RatFunc k) ∧
          (b : QuantumGroup.Uvrat k BaseChange.cartanA BaseChange.symD) = algebraMap k _ q)) key
  rw [map_mul, map_add, map_pow, map_pow, map_pow, hmx, hmxi] at h
  rw [h, Algebra.smul_def, map_add, map_pow, map_pow]

/-- At `q = 2` over `ℝ`: `E² = (17/4) E⁽²⁾` in `lusztigFormAt`, not `(q + q⁻¹) E⁽²⁾ = (5/2) E⁽²⁾`,
as `E⁽²⁾ ≠ 0`. Fails for Lusztig's form at the parameter `q` itself (`d = 1`, `v ↦ q`).
Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem lusztigFormAt_E_sq_ne_at_two :
    (RingQuot.mkAlgHom ℝ _ ⟨QuantumGroup.Uvrat.dividedPower ℝ
      BaseChange.cartanA BaseChange.symD (.E ()) 1,
        Algebra.subset_adjoin (Or.inr ⟨(.E (), 1), rfl⟩)⟩ :
          lusztigFormAt ℝ (Units.mk0 (2 : ℝ) two_ne_zero)) ^ 2 ≠
      ((2 : ℝ) + 2⁻¹) •
        (RingQuot.mkAlgHom ℝ _ ⟨QuantumGroup.Uvrat.dividedPower ℝ
          BaseChange.cartanA BaseChange.symD (.E ()) 2,
            Algebra.subset_adjoin (Or.inr ⟨(.E (), 2), rfl⟩)⟩ :
              lusztigFormAt ℝ (Units.mk0 (2 : ℝ) two_ne_zero)) := fun h => by
  rw [lusztigFormAt_E_sq] at h
  have hs : ((Units.mk0 (2 : ℝ) two_ne_zero : ℝˣ) : ℝ) ^ 2 +
      (((Units.mk0 (2 : ℝ) two_ne_zero)⁻¹ : ℝˣ) : ℝ) ^ 2 = 17 / 4 := by
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
    norm_num
  rw [hs] at h
  have h2 := congrArg (fun x => (17 / 4 - ((2 : ℝ) + 2⁻¹))⁻¹ • x) (sub_eq_zero.mpr h)
  simp only [← sub_smul, smul_smul, smul_zero] at h2
  rw [inv_mul_cancel₀ (by norm_num), one_smul] at h2
  exact lusztigFormAt_E_two_ne_zero _ h2

end SlTwoHopfPairing.Sanity

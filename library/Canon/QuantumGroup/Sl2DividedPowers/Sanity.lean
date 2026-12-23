/-
Tests for the divided powers of quantum `sl₂` over `ℚ(q)`.
-/
import Canon.QuantumGroup.Sl2DividedPowers
import Canon.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tests for `QuantumGroup.RatSl2.dividedPowers`

* the algebra `U`: the five relations hold between `E`, `F`, `K`, `K⁻¹`, and `U` is universal
  for them;
* the quantum integers `[0] = 0`, `[1] = 1`, `[2] = q + q⁻¹`, `[-a] = -[a]`, `[a] ≠ 0` for
  `a ≠ 0`; the quantum factorials `[0]! = 1`, `[a + 1]! = [a]! [a + 1]`, `[a]! ≠ 0`; both are the
  quantum integers and factorials of `Canon.QuantumGroup.QNumber` at `v = q`;
* the divided powers: `E^(0) = 1 = F^(0)`, `E^(1) = E`, `F^(1) = F`,
  `E^(2) = E ^ 2 / (q + q⁻¹)`, `[a]! E^(a) = E ^ a`, `[a]! [b]! E^(a) E^(b) = [a + b]! E^(a + b)`;
  they are the divided powers `dividedPowerB` of `Canon.QuantumGroup.DividedPower`;
* a representation of `U` on the functions `ℤ → ℚ(q)` in which no power of `E` or of `F` acts
  by zero: so `E^(a) ≠ 0 ≠ F^(a)`, `E^(a) ≠ F^(a)` for `a ≥ 1`, and `E^(2)` is not `E ^ 2 / 2`.
-/

namespace Sl2DividedPowersSanity

open QuantumGroup.RatSl2

/-! ### The algebra `U` -/

/-- The generator `K` of `U_q(sl₂)`. -/
noncomputable def K : Uq :=
  RingQuot.mkAlgHom (RatFunc ℚ) Rel genK

/-- The generator `K⁻¹` of `U_q(sl₂)`. -/
noncomputable def Kinv : Uq :=
  RingQuot.mkAlgHom (RatFunc ℚ) Rel genKinv

/-- `K K⁻¹ = 1`. -/
theorem K_mul_Kinv : K * Kinv = 1 := by
  unfold K Kinv
  rw [← map_mul, RingQuot.mkAlgHom_rel (RatFunc ℚ)
    (show Rel (genK * genKinv) 1 from Or.inl ⟨rfl, rfl⟩), map_one]

/-- `K⁻¹ K = 1`. -/
theorem Kinv_mul_K : Kinv * K = 1 := by
  unfold K Kinv
  rw [← map_mul, RingQuot.mkAlgHom_rel (RatFunc ℚ)
    (show Rel (genKinv * genK) 1 from Or.inr (Or.inl ⟨rfl, rfl⟩)), map_one]

/-- `K E = q² E K`. -/
theorem K_mul_E : K * E = q ^ 2 • (E * K) := by
  unfold K E
  rw [← map_mul, RingQuot.mkAlgHom_rel (RatFunc ℚ)
    (show Rel (genK * genE) (q ^ 2 • (genE * genK)) from Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
    map_smul, map_mul]

/-- `K F = q⁻² F K`. -/
theorem K_mul_F : K * F = (q ^ 2)⁻¹ • (F * K) := by
  unfold K F
  rw [← map_mul, RingQuot.mkAlgHom_rel (RatFunc ℚ)
    (show Rel (genK * genF) ((q ^ 2)⁻¹ • (genF * genK)) from
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
    map_smul, map_mul]

/-- `E F - F E = (K - K⁻¹) / (q - q⁻¹)`. -/
theorem E_mul_F_sub : E * F - F * E = (q - q⁻¹)⁻¹ • (K - Kinv) := by
  unfold K Kinv E F
  rw [← map_mul, ← map_mul, ← map_sub, RingQuot.mkAlgHom_rel (RatFunc ℚ)
    (show Rel (genE * genF - genF * genE) ((q - q⁻¹)⁻¹ • (genK - genKinv)) from
      Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))),
    map_smul, map_sub]

section Lift

variable {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A]

/-- The algebra map out of `U` given by four elements that satisfy the five relations. -/
noncomputable def lift (e f k k' : A) (h1 : k * k' = 1) (h2 : k' * k = 1)
    (h3 : k * e = q ^ 2 • (e * k)) (h4 : k * f = (q ^ 2)⁻¹ • (f * k))
    (h5 : e * f - f * e = (q - q⁻¹)⁻¹ • (k - k')) : Uq →ₐ[RatFunc ℚ] A :=
  RingQuot.liftAlgHom (RatFunc ℚ) ⟨FreeAlgebra.lift (RatFunc ℚ) ![e, f, k, k'], by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simpa [genK, genKinv] using h1
    · simpa [genK, genKinv] using h2
    · simpa [genK, genE] using h3
    · simpa [genK, genF] using h4
    · simpa [genK, genKinv, genE, genF] using h5⟩

variable (e f k k' : A) (h1 : k * k' = 1) (h2 : k' * k = 1)
  (h3 : k * e = q ^ 2 • (e * k)) (h4 : k * f = (q ^ 2)⁻¹ • (f * k))
  (h5 : e * f - f * e = (q - q⁻¹)⁻¹ • (k - k'))

/-- The map `lift` sends `E`, `F`, `K`, `K⁻¹` to the four given elements. -/
theorem lift_apply :
    lift e f k k' h1 h2 h3 h4 h5 E = e ∧ lift e f k k' h1 h2 h3 h4 h5 F = f ∧
      lift e f k k' h1 h2 h3 h4 h5 K = k ∧ lift e f k k' h1 h2 h3 h4 h5 Kinv = k' := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [lift, E, F, K, Kinv, genE, genF, genK, genKinv, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- The universal property of `U`: four elements of a `ℚ(q)`-algebra that satisfy the five
relations are the images of `E`, `F`, `K`, `K⁻¹` under exactly one algebra map. -/
theorem existsUnique_algHom (e f k k' : A) (h1 : k * k' = 1) (h2 : k' * k = 1)
    (h3 : k * e = q ^ 2 • (e * k)) (h4 : k * f = (q ^ 2)⁻¹ • (f * k))
    (h5 : e * f - f * e = (q - q⁻¹)⁻¹ • (k - k')) :
    ∃! φ : Uq →ₐ[RatFunc ℚ] A, φ E = e ∧ φ F = f ∧ φ K = k ∧ φ Kinv = k' := by
  refine ⟨lift e f k k' h1 h2 h3 h4 h5, lift_apply e f k k' h1 h2 h3 h4 h5, ?_⟩
  rintro ψ ⟨hE, hF, hK, hK'⟩
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext i
  obtain ⟨hE', hF', hK₂, hK₃⟩ := lift_apply e f k k' h1 h2 h3 h4 h5
  fin_cases i
  · exact hE.trans hE'.symm
  · exact hF.trans hF'.symm
  · exact hK.trans hK₂.symm
  · exact hK'.trans hK₃.symm

end Lift

/-! ### Quantum integers and factorials -/

/-- The indeterminate is not zero. -/
theorem q_ne_zero : q ≠ 0 :=
  RatFunc.X_ne_zero

/-- No positive power of the indeterminate is `1`. -/
theorem q_pow_ne_one {n : ℕ} (hn : n ≠ 0) : q ^ n ≠ 1 := by
  intro h
  have h1 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ n) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 := by
    rw [map_pow, RatFunc.algebraMap_X, map_one]
    exact h
  have h2 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h1)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h2
  exact hn h2

/-- No nonzero integer power of the indeterminate is `1`. -/
theorem q_zpow_ne_one {a : ℤ} (ha : a ≠ 0) : q ^ a ≠ 1 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · rw [zpow_natCast]
    exact q_pow_ne_one (by omega)
  · rw [zpow_neg, zpow_natCast, Ne, inv_eq_one]
    exact q_pow_ne_one (by omega)

/-- `q - q⁻¹ ≠ 0`. -/
theorem q_sub_inv_ne_zero : q - q⁻¹ ≠ 0 := by
  intro h
  have h1 : q ^ 2 = 1 := by
    have h2 : q = q⁻¹ := sub_eq_zero.mp h
    rw [pow_two]
    nth_rewrite 2 [h2]
    exact mul_inv_cancel₀ q_ne_zero
  exact q_pow_ne_one (by decide) h1

/-- `[0] = 0`. -/
theorem qInt_zero : qInt 0 = 0 := by
  simp [qInt]

/-- `[1] = 1`. -/
theorem qInt_one : qInt 1 = 1 := by
  rw [qInt, zpow_one, zpow_neg, zpow_one, div_self q_sub_inv_ne_zero]

/-- `[2] = q + q⁻¹`. -/
theorem qInt_two : qInt 2 = q + q⁻¹ := by
  rw [qInt, div_eq_iff q_sub_inv_ne_zero]
  have h := q_ne_zero
  rw [zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- `[-a] = -[a]`. -/
theorem qInt_neg (a : ℤ) : qInt (-a) = -qInt a := by
  rw [qInt, qInt, neg_neg, ← neg_div, neg_sub]

/-- `[a] ≠ 0` for `a ≠ 0`. -/
theorem qInt_ne_zero {a : ℤ} (ha : a ≠ 0) : qInt a ≠ 0 := by
  rw [qInt]
  refine div_ne_zero (fun h => ?_) q_sub_inv_ne_zero
  have h1 : q ^ (a + a) = 1 := by
    rw [zpow_add₀ q_ne_zero]
    nth_rewrite 2 [sub_eq_zero.mp h]
    rw [← zpow_add₀ q_ne_zero, add_neg_cancel, zpow_zero]
  exact q_zpow_ne_one (by omega) h1

/-- `[0]! = 1`, the empty product. -/
theorem qFactorial_zero : qFactorial 0 = 1 := by
  simp [qFactorial]

/-- `[a + 1]! = [a]! [a + 1]`. -/
theorem qFactorial_succ (a : ℕ) : qFactorial (a + 1) = qFactorial a * qInt (a + 1) := by
  rw [qFactorial, qFactorial, Finset.prod_Icc_succ_top (by omega)]
  push_cast
  rfl

/-- `[1]! = 1` and `[2]! = q + q⁻¹`. -/
theorem qFactorial_one_two : qFactorial 1 = 1 ∧ qFactorial 2 = q + q⁻¹ := by
  have h1 : qFactorial 1 = 1 := by
    rw [qFactorial_succ, qFactorial_zero, one_mul]
    exact qInt_one
  refine ⟨h1, ?_⟩
  rw [qFactorial_succ, h1, one_mul]
  exact qInt_two

/-- `[a]! ≠ 0`. -/
theorem qFactorial_ne_zero (a : ℕ) : qFactorial a ≠ 0 := by
  induction a with
  | zero => rw [qFactorial_zero]; exact one_ne_zero
  | succ a ih =>
    rw [qFactorial_succ]
    exact mul_ne_zero ih (qInt_ne_zero (by omega))

/-- The indeterminate `q` as a unit of `ℚ(q)`. -/
noncomputable def qUnit : (RatFunc ℚ)ˣ :=
  Units.mk0 q q_ne_zero

/-- The quantum integers are those of `Canon.QuantumGroup.QNumber` at `v = q`. -/
theorem qInt_eq (a : ℤ) : qInt a = QuantumGroup.qInt qUnit a :=
  (QuantumGroup.qInt_eq_div qUnit q_sub_inv_ne_zero a).symm

/-- The quantum factorials are those of `Canon.QuantumGroup.QNumber` at `v = q`. -/
theorem qFactorial_eq (a : ℕ) : qFactorial a = QuantumGroup.qFactorial qUnit a := by
  induction a with
  | zero => rw [qFactorial_zero, QuantumGroup.qFactorial_zero]
  | succ a ih => rw [qFactorial_succ, QuantumGroup.qFactorial_succ, ih, qInt_eq]

/-! ### The divided powers -/

/-- `E^(0) = 1` and `F^(0) = 1`. -/
theorem dividedPowers_zero : dividedPowers 0 = (1, 1) := by
  simp [dividedPowers, qFactorial_zero]

/-- `E^(1) = E` and `F^(1) = F`. -/
theorem dividedPowers_one : dividedPowers 1 = (E, F) := by
  simp [dividedPowers, qFactorial_one_two.1]

/-- `E^(2) = E ^ 2 / (q + q⁻¹)` and `F^(2) = F ^ 2 / (q + q⁻¹)`. -/
theorem dividedPowers_two :
    dividedPowers 2 = ((q + q⁻¹)⁻¹ • E ^ 2, (q + q⁻¹)⁻¹ • F ^ 2) := by
  rw [dividedPowers, qFactorial_one_two.2]

/-- `[a]! E^(a) = E ^ a` and `[a]! F^(a) = F ^ a`. -/
theorem qFactorial_smul_dividedPowers (a : ℕ) :
    qFactorial a • dividedPowers a = (E ^ a, F ^ a) := by
  rw [dividedPowers, Prod.smul_mk, smul_smul, smul_smul, mul_inv_cancel₀ (qFactorial_ne_zero a),
    one_smul, one_smul]

/-- The divided powers are the only elements `x`, `y` with `[a]! x = E ^ a`, `[a]! y = F ^ a`. -/
theorem eq_dividedPowers_of_smul_eq (a : ℕ) (x : Uq × Uq)
    (h : qFactorial a • x = (E ^ a, F ^ a)) : x = dividedPowers a := by
  have h1 := congrArg (fun y => (qFactorial a)⁻¹ • y)
    (h.trans (qFactorial_smul_dividedPowers a).symm)
  simpa [smul_smul, inv_mul_cancel₀ (qFactorial_ne_zero a)] using h1

/-- `[a]! [b]! E^(a) E^(b) = [a + b]! E^(a + b)`, and the same for `F`. -/
theorem dividedPowers_mul (a b : ℕ) :
    (qFactorial a * qFactorial b) • ((dividedPowers a).1 * (dividedPowers b).1) =
        qFactorial (a + b) • (dividedPowers (a + b)).1 ∧
      (qFactorial a * qFactorial b) • ((dividedPowers a).2 * (dividedPowers b).2) =
        qFactorial (a + b) • (dividedPowers (a + b)).2 := by
  have ha := qFactorial_ne_zero a
  have hb := qFactorial_ne_zero b
  have hab := qFactorial_ne_zero (a + b)
  constructor
  · change (qFactorial a * qFactorial b) •
        (((qFactorial a)⁻¹ • E ^ a) * ((qFactorial b)⁻¹ • E ^ b)) =
      qFactorial (a + b) • ((qFactorial (a + b))⁻¹ • E ^ (a + b))
    rw [smul_mul_smul_comm, smul_smul, smul_smul, mul_inv_cancel₀ hab, one_smul, ← pow_add]
    rw [show qFactorial a * qFactorial b * ((qFactorial a)⁻¹ * (qFactorial b)⁻¹) = 1 by
      field_simp, one_smul]
  · change (qFactorial a * qFactorial b) •
        (((qFactorial a)⁻¹ • F ^ a) * ((qFactorial b)⁻¹ • F ^ b)) =
      qFactorial (a + b) • ((qFactorial (a + b))⁻¹ • F ^ (a + b))
    rw [smul_mul_smul_comm, smul_smul, smul_smul, mul_inv_cancel₀ hab, one_smul, ← pow_add]
    rw [show qFactorial a * qFactorial b * ((qFactorial a)⁻¹ * (qFactorial b)⁻¹) = 1 by
      field_simp, one_smul]

/-- The divided powers are the divided powers `dividedPowerB` of `Canon.QuantumGroup.DividedPower`
of the elements `E` and `F`, at `v = q`. -/
theorem dividedPowers_eq (a : ℕ) :
    dividedPowers a =
      (QuantumGroup.dividedPowerB qUnit E a, QuantumGroup.dividedPowerB qUnit F a) := by
  rw [dividedPowers, QuantumGroup.dividedPowerB, QuantumGroup.dividedPowerB, ← qFactorial_eq,
    Ring.inverse_eq_inv']

/-! ### A representation in which no power of `E` or of `F` acts by zero -/

/-- The space of the representation: all functions `ℤ → ℚ(q)`. -/
abbrev V : Type :=
  ℤ → RatFunc ℚ

/-- The action of `E`: `(E φ)(n) = φ(n - 1)`. -/
noncomputable def opE : Module.End (RatFunc ℚ) V where
  toFun φ n := φ (n - 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The action of `F`: `(F φ)(n) = -[n + 1]² φ(n + 1)`. -/
noncomputable def opF : Module.End (RatFunc ℚ) V where
  toFun φ n := -(qInt (n + 1)) ^ 2 * φ (n + 1)
  map_add' φ ψ := by
    funext n
    simp [mul_add]
  map_smul' c φ := by
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The action of `K`: `(K φ)(n) = q ^ (2n + 1) φ(n)`. -/
noncomputable def opK : Module.End (RatFunc ℚ) V where
  toFun φ n := q ^ (2 * n + 1) * φ n
  map_add' φ ψ := by
    funext n
    simp [mul_add]
  map_smul' c φ := by
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The action of `K⁻¹`: `(K⁻¹ φ)(n) = q ^ (-(2n + 1)) φ(n)`. -/
noncomputable def opKinv : Module.End (RatFunc ℚ) V where
  toFun φ n := q ^ (-(2 * n + 1)) * φ n
  map_add' φ ψ := by
    funext n
    simp [mul_add]
  map_smul' c φ := by
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem opK_mul_opKinv : opK * opKinv = 1 := by
  refine LinearMap.ext fun φ => funext fun n => ?_
  change q ^ (2 * n + 1) * (q ^ (-(2 * n + 1)) * φ n) = φ n
  rw [← mul_assoc, ← zpow_add₀ q_ne_zero, add_neg_cancel, zpow_zero, one_mul]

theorem opKinv_mul_opK : opKinv * opK = 1 := by
  refine LinearMap.ext fun φ => funext fun n => ?_
  change q ^ (-(2 * n + 1)) * (q ^ (2 * n + 1) * φ n) = φ n
  rw [← mul_assoc, ← zpow_add₀ q_ne_zero, neg_add_cancel, zpow_zero, one_mul]

theorem opK_mul_opE : opK * opE = q ^ 2 • (opE * opK) := by
  refine LinearMap.ext fun φ => funext fun n => ?_
  change q ^ (2 * n + 1) * φ (n - 1) = q ^ 2 * (q ^ (2 * (n - 1) + 1) * φ (n - 1))
  rw [← mul_assoc, ← zpow_natCast q 2, ← zpow_add₀ q_ne_zero]
  congr 2
  push_cast
  ring

theorem opK_mul_opF : opK * opF = (q ^ 2)⁻¹ • (opF * opK) := by
  refine LinearMap.ext fun φ => funext fun n => ?_
  change q ^ (2 * n + 1) * (-(qInt (n + 1)) ^ 2 * φ (n + 1)) =
    (q ^ 2)⁻¹ * (-(qInt (n + 1)) ^ 2 * (q ^ (2 * (n + 1) + 1) * φ (n + 1)))
  have h : q ^ (2 * (n + 1) + 1) = q ^ 2 * q ^ (2 * n + 1) := by
    rw [← zpow_natCast q 2, ← zpow_add₀ q_ne_zero]
    congr 1
    push_cast
    ring
  have hq := q_ne_zero
  rw [h]
  field_simp

/-- `[n + 1]² - [n]² = (q ^ (2n + 1) - q ^ (-(2n + 1))) / (q - q⁻¹)`. -/
theorem qInt_succ_sq_sub (n : ℤ) :
    qInt (n + 1) ^ 2 - qInt n ^ 2 = (q - q⁻¹)⁻¹ * (q ^ (2 * n + 1) - q ^ (-(2 * n + 1))) := by
  have hq := q_ne_zero
  have hx : q ^ n ≠ 0 := zpow_ne_zero n hq
  have h1 : q ^ (n + 1) = q ^ n * q := zpow_add_one₀ hq n
  have h2 : q ^ (2 * n + 1) = q ^ n * q ^ n * q := by
    rw [show 2 * n + 1 = n + n + 1 by ring, zpow_add_one₀ hq, zpow_add₀ hq]
  have h3 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (q_pow_ne_one (by decide))
  have h4 : q - q⁻¹ = (q ^ 2 - 1) / q := by
    field_simp
  rw [qInt, qInt, zpow_neg, zpow_neg, zpow_neg, h1, h2, h4]
  field_simp
  ring

theorem opE_mul_opF_sub : opE * opF - opF * opE = (q - q⁻¹)⁻¹ • (opK - opKinv) := by
  refine LinearMap.ext fun φ => funext fun n => ?_
  change -(qInt (n - 1 + 1)) ^ 2 * φ (n - 1 + 1) - -(qInt (n + 1)) ^ 2 * φ (n + 1 - 1) =
    (q - q⁻¹)⁻¹ * (q ^ (2 * n + 1) * φ n - q ^ (-(2 * n + 1)) * φ n)
  rw [sub_add_cancel, add_sub_cancel_right]
  linear_combination φ n * qInt_succ_sq_sub n

/-- The representation of `U` on the functions `ℤ → ℚ(q)`. -/
noncomputable def rep : Uq →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) V :=
  lift opE opF opK opKinv opK_mul_opKinv opKinv_mul_opK opK_mul_opE opK_mul_opF opE_mul_opF_sub

/-- The algebra `U` acts on the functions `ℤ → ℚ(q)` with `E`, `F`, `K`, `K⁻¹` acting by the
four operators above. -/
theorem exists_rep :
    ∃ ρ : Uq →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) V,
      ρ E = opE ∧ ρ F = opF ∧ ρ K = opK ∧ ρ Kinv = opKinv :=
  ⟨rep, lift_apply opE opF opK opKinv opK_mul_opKinv opKinv_mul_opK opK_mul_opE opK_mul_opF
    opE_mul_opF_sub⟩

theorem rep_E : rep E = opE :=
  (lift_apply opE opF opK opKinv opK_mul_opKinv opKinv_mul_opK opK_mul_opE opK_mul_opF
    opE_mul_opF_sub).1

theorem rep_F : rep F = opF :=
  (lift_apply opE opF opK opKinv opK_mul_opKinv opKinv_mul_opK opK_mul_opE opK_mul_opF
    opE_mul_opF_sub).2.1

theorem opE_pow_apply (a : ℕ) (φ : V) (n : ℤ) : (opE ^ a) φ n = φ (n - a) := by
  induction a generalizing φ with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    change φ (n - a - 1) = φ (n - (a + 1 : ℕ))
    congr 1
    push_cast
    ring

theorem opF_pow_apply (a : ℕ) (n : ℤ) (hn : 0 ≤ n) :
    ∃ c : RatFunc ℚ, c ≠ 0 ∧ ∀ φ : V, (opF ^ a) φ n = c * φ (n + a) := by
  induction a with
  | zero => exact ⟨1, one_ne_zero, fun φ => by simp⟩
  | succ a ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c * -(qInt (n + a + 1)) ^ 2,
      mul_ne_zero hc (neg_ne_zero.mpr (pow_ne_zero 2 (qInt_ne_zero (by omega)))), fun φ => ?_⟩
    rw [pow_succ, Module.End.mul_apply, h]
    change c * (-(qInt (n + a + 1)) ^ 2 * φ (n + a + 1)) =
      c * -(qInt (n + a + 1)) ^ 2 * φ (n + (a + 1 : ℕ))
    rw [mul_assoc]
    congr 3
    push_cast
    ring

/-- No power of `E` is zero in `U`. -/
theorem E_pow_ne_zero (a : ℕ) : E ^ a ≠ 0 := by
  intro h
  have h1 : (opE ^ a) (Pi.single 0 1) (a : ℤ) = 0 := by
    rw [← rep_E, ← map_pow, h, map_zero]
    rfl
  rw [opE_pow_apply, sub_self, Pi.single_eq_same] at h1
  exact one_ne_zero h1

/-- No power of `F` is zero in `U`. -/
theorem F_pow_ne_zero (a : ℕ) : F ^ a ≠ 0 := by
  intro h
  obtain ⟨c, hc, hφ⟩ := opF_pow_apply a 0 le_rfl
  have h1 : (opF ^ a) (Pi.single (a : ℤ) 1) 0 = 0 := by
    rw [← rep_F, ← map_pow, h, map_zero]
    rfl
  rw [hφ, zero_add, Pi.single_eq_same, mul_one] at h1
  exact hc h1

/-- The divided powers `E^(a)` and `F^(a)` are not zero. -/
theorem dividedPowers_ne_zero (a : ℕ) : (dividedPowers a).1 ≠ 0 ∧ (dividedPowers a).2 ≠ 0 :=
  ⟨smul_ne_zero (inv_ne_zero (qFactorial_ne_zero a)) (E_pow_ne_zero a),
    smul_ne_zero (inv_ne_zero (qFactorial_ne_zero a)) (F_pow_ne_zero a)⟩

/-- The generators `E = E^(1)` and `F = F^(1)` are different. -/
theorem dividedPowers_one_fst_ne_snd : (dividedPowers 1).1 ≠ (dividedPowers 1).2 := by
  rw [dividedPowers_one]
  intro h
  have h' : E = F := h
  have h1 : opE (Pi.single 0 1) 1 = opF (Pi.single 0 1) 1 := by
    rw [← rep_E, ← rep_F, h']
  have h2 : opE (Pi.single 0 1) 1 = (1 : RatFunc ℚ) := by
    change (Pi.single (0 : ℤ) (1 : RatFunc ℚ) : V) (1 - 1) = 1
    rw [sub_self, Pi.single_eq_same]
  have h3 : opF (Pi.single 0 1) 1 = (0 : RatFunc ℚ) := by
    change -(qInt (1 + 1)) ^ 2 * (Pi.single (0 : ℤ) (1 : RatFunc ℚ) : V) (1 + 1) = 0
    rw [Pi.single_eq_of_ne (by decide), mul_zero]
  rw [h2, h3] at h1
  exact one_ne_zero h1

/-- The divided power `E^(2)` is not `E ^ 2 / 2`: the quantum factorial is not the factorial. -/
theorem dividedPowers_two_ne : (dividedPowers 2).1 ≠ (2 : RatFunc ℚ)⁻¹ • E ^ 2 := by
  rw [dividedPowers_two]
  intro h
  have h' : (q + q⁻¹)⁻¹ • E ^ 2 = (2 : RatFunc ℚ)⁻¹ • E ^ 2 := h
  have h1 : ((q + q⁻¹)⁻¹ - 2⁻¹) • E ^ 2 = 0 := by
    have h0 := sub_smul (q + q⁻¹)⁻¹ (2 : RatFunc ℚ)⁻¹ (E ^ 2)
    rw [h', sub_self] at h0
    exact h0
  rcases smul_eq_zero.mp h1 with h2 | h2
  · have h3 : (q + q⁻¹)⁻¹ = 2⁻¹ := sub_eq_zero.mp h2
    have h4 : q + q⁻¹ = 2 := inv_injective h3
    have hq := q_ne_zero
    have h5 : (q - 1) ^ 2 = 0 := by
      field_simp at h4
      linear_combination h4
    have h6 : q ^ 1 = 1 := by
      rw [pow_one]
      exact sub_eq_zero.mp (pow_eq_zero_iff (by decide) |>.mp h5)
    exact q_pow_ne_one (by decide) h6
  · exact E_pow_ne_zero 2 h2

/-! ### The relations with `K` and with each other, for the divided powers -/

/-- `K E ^ a = q ^ (2a) E ^ a K`. -/
theorem K_mul_E_pow (a : ℕ) : K * E ^ a = q ^ (2 * a) • (E ^ a * K) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, K_mul_E, mul_smul_comm, smul_smul,
      ← mul_assoc]
    congr 1
    ring

/-- `K F ^ a = q ^ (-2a) F ^ a K`. -/
theorem K_mul_F_pow (a : ℕ) : K * F ^ a = (q ^ (2 * a))⁻¹ • (F ^ a * K) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, K_mul_F, mul_smul_comm, smul_smul,
      ← mul_assoc]
    congr 1
    rw [← mul_inv]
    congr 1
    ring

/-- A non-zero element `x` of `U` with `K x = q ^ m x K` has no other weight: `K x = q ^ n x K`
only for `n = m`. -/
theorem eq_of_K_mul_eq {x : Uq} (hx : x ≠ 0) {m n : ℤ} (hm : K * x = q ^ m • (x * K))
    (hn : K * x = q ^ n • (x * K)) : n = m := by
  have hxK : x * K ≠ 0 := fun h => hx (by
    have h1 := congrArg (· * Kinv) h
    simpa [mul_assoc, K_mul_Kinv] using h1)
  have h1 : (q ^ n - q ^ m) • (x * K) = 0 := by
    have h0 := sub_smul (q ^ n) (q ^ m) (x * K)
    rw [← hm, ← hn, sub_self] at h0
    exact h0
  rcases smul_eq_zero.mp h1 with h2 | h2
  · by_contra hne
    refine q_zpow_ne_one (sub_ne_zero.mpr hne) ?_
    rw [zpow_sub₀ q_ne_zero, sub_eq_zero.mp h2, div_self (zpow_ne_zero _ q_ne_zero)]
  · exact absurd h2 hxK

/-- The divided powers are weight vectors for `K`, of weights `2a` and `-2a` and of no other:
`K E^(a) = q ^ n E^(a) K` exactly when `n = 2a`, and `K F^(a) = q ^ n F^(a) K` exactly when
`n = -2a`.  For `a = 1` these are the relations `K E = q² E K` and `K F = q⁻² F K`. -/
theorem K_mul_dividedPowers_iff (a : ℕ) (n : ℤ) :
    (K * (dividedPowers a).1 = q ^ n • ((dividedPowers a).1 * K) ↔ n = 2 * a) ∧
      (K * (dividedPowers a).2 = q ^ n • ((dividedPowers a).2 * K) ↔ n = -(2 * a)) := by
  have hE : K * (dividedPowers a).1 = q ^ (2 * a : ℤ) • ((dividedPowers a).1 * K) := by
    change K * ((qFactorial a)⁻¹ • E ^ a) = q ^ (2 * a : ℤ) • (((qFactorial a)⁻¹ • E ^ a) * K)
    rw [mul_smul_comm, K_mul_E_pow, smul_mul_assoc, smul_comm]
    norm_cast
  have hF : K * (dividedPowers a).2 = q ^ (-(2 * a) : ℤ) • ((dividedPowers a).2 * K) := by
    change K * ((qFactorial a)⁻¹ • F ^ a) = q ^ (-(2 * a) : ℤ) • (((qFactorial a)⁻¹ • F ^ a) * K)
    rw [mul_smul_comm, K_mul_F_pow, smul_mul_assoc, smul_comm, zpow_neg]
    norm_cast
  refine ⟨⟨fun h => eq_of_K_mul_eq (dividedPowers_ne_zero a).1 hE h, ?_⟩,
    ⟨fun h => eq_of_K_mul_eq (dividedPowers_ne_zero a).2 hF h, ?_⟩⟩
  · rintro rfl
    exact hE
  · rintro rfl
    exact hF

/-- The commutator of the first divided powers: `E^(1) F^(1) - F^(1) E^(1)` is
`(K - K⁻¹) / (q - q⁻¹)`. -/
theorem dividedPowers_one_commutator :
    (dividedPowers 1).1 * (dividedPowers 1).2 - (dividedPowers 1).2 * (dividedPowers 1).1 =
      (q - q⁻¹)⁻¹ • (K - Kinv) := by
  rw [dividedPowers_one]
  exact E_mul_F_sub

/-- The first divided powers `E^(1)` and `F^(1)` do not commute: in the representation, the two
products differ on the function that is `1` at `0` and `0` elsewhere. -/
theorem dividedPowers_one_not_commute :
    (dividedPowers 1).1 * (dividedPowers 1).2 ≠ (dividedPowers 1).2 * (dividedPowers 1).1 := by
  rw [dividedPowers_one]
  intro h
  have h' : E * F = F * E := h
  have h1 : opE * opF = opF * opE := by
    rw [← rep_E, ← rep_F, ← map_mul, ← map_mul, h']
  have h2 := congrArg (fun T : Module.End (RatFunc ℚ) V => T (Pi.single 0 1) 0) h1
  have h3 : -(qInt (0 - 1 + 1)) ^ 2 * (Pi.single (0 : ℤ) (1 : RatFunc ℚ) : V) (0 - 1 + 1) =
      -(qInt (0 + 1)) ^ 2 * (Pi.single (0 : ℤ) (1 : RatFunc ℚ) : V) (0 + 1 - 1) := h2
  norm_num [qInt_zero, qInt_one] at h3

end Sl2DividedPowersSanity

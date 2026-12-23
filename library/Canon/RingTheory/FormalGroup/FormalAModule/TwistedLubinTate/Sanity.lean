import Canon.RingTheory.FormalGroup.FormalAModule.TwistedLubinTate
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Nat.Cast.Prod
import Mathlib.Tactic.NormNum.NatLog

noncomputable section

open PowerSeries

namespace FormalGroup.TwistedLubinTate.Sanity

section General

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (D : Data A K)
  {L : Type*} [CommRing L] [Algebra K L]

/-- `m_0 = 1`: the empty twisted product. -/
theorem twistedPow_zero : D.twistedPow 0 = 1 := by
  simp [Data.twistedPow]

/-- `m_1 = π`. -/
theorem twistedPow_one : ((D.twistedPow 1 : Kˣ) : K) = algebraMap A K D.π := by
  simp [Data.twistedPow]

theorem one_lt_q : 1 < D.q := by
  obtain ⟨r, hr, hq⟩ := D.exists_q_eq
  rw [hq]
  exact lt_of_lt_of_le D.p_prime.one_lt (le_self_pow D.p_prime.one_lt.le hr.ne')

/-- The logarithm of `e_π` is a unit for the product of logarithms: `e_π · γ = i^σ_π(γ)`. -/
theorem logMul_logOne (x : PowerSeries L) : D.logMul D.logOne x = D.qPart x := by
  ext n
  simp only [Data.logMul, Data.logOne, Data.qPart, coeff_mk]
  split_ifs
  · rw [← map_mul, Units.mul_inv, map_one, one_mul]
  · rfl

/-- `{1}_F e_π = e_π` on logarithms: the structure map `A → 𝒞_q(F; -)` sends `1` to the unit. -/
theorem logSMul_one_logOne : D.logSMul 1 (D.logOne (L := L)) = D.logOne := by
  ext n
  simp only [Data.logSMul, Data.logOne, coeff_mk, map_one, one_mul]
  split_ifs <;> rfl

/-- `f^σ_q(e_π) = e_π` on logarithms: `σⁱ(π) m_{i+1}⁻¹ = m_i⁻¹`. -/
theorem logFrobenius_logOne : D.logFrobenius (D.logOne (L := L)) = D.logOne := by
  ext n
  simp only [Data.logFrobenius, Data.logOne, coeff_mk]
  by_cases h : D.q ^ Nat.log D.q n = n
  · obtain ⟨k, rfl⟩ : ∃ k, D.q ^ k = n := ⟨_, h⟩
    have hq := one_lt_q D
    rw [← pow_succ', Nat.log_pow hq, Nat.log_pow hq, if_pos rfl, if_pos rfl, if_pos rfl,
      ← map_mul]
    congr 1
    have hu : (D.σ ^ k) (algebraMap A K D.π) =
        ((Units.map (D.σ ^ k : K →+* K).toMonoidHom D.isUnit_π.unit : Kˣ) : K) := by
      rw [Units.coe_map, IsUnit.unit_spec]
      rfl
    rw [hu, Data.twistedPow, Data.twistedPow, Finset.prod_range_succ, mul_inv, Units.val_mul,
      mul_left_comm, Units.mul_inv, mul_one]
  · rw [if_neg h, if_neg h]

variable {D} (F : TwistedLubinTate D)

/-- `w^q_{π,0}(Z) = Z_0`. -/
theorem wittPolynomial_zero : F.wittPolynomial 0 = MvPolynomial.X 0 := by
  simp [wittPolynomial, twistedPow_zero, F.coeff_one_log]

/-- `w^q_{π,1}(Z) = π (Z_1 + a_q Z_0^q)`. -/
theorem wittPolynomial_one : F.wittPolynomial 1 = MvPolynomial.C (algebraMap A K D.π) *
    (MvPolynomial.X 1 + MvPolynomial.C (coeff D.q F.log) * MvPolynomial.X 0 ^ D.q) := by
  simp [wittPolynomial, Finset.sum_range_succ, twistedPow_one, F.coeff_one_log]

end General

theorem mul_inv_23 : ((2, 3) : ℚ × ℚ) * (1 / 2, 1 / 3) = 1 := by
  norm_num [Prod.ext_iff]

/-- `A = K = ℚ × ℚ`, `π = (2, 3)`, `σ` the swap, `p = q = 2`. -/
def testData : Data (ℚ × ℚ) (ℚ × ℚ) where
  injective := fun _ _ h ↦ h
  π := (2, 3)
  isUnit_π := ⟨⟨(2, 3), (1 / 2, 1 / 3), mul_inv_23, by rw [mul_comm, mul_inv_23]⟩, rfl⟩
  σ := (RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ).toRingHom
  p := 2
  q := 2
  p_prime := Nat.prime_two
  exists_q_eq := ⟨1, by norm_num⟩
  frobenius a := ⟨(1 / 2, 1 / 3) * ((RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ).toRingHom a - a ^ 2),
    by
      change _ = ((2, 3) : ℚ × ℚ) * ((1 / 2, 1 / 3) * _)
      rw [← mul_assoc, mul_inv_23, one_mul]
      rfl⟩
  p_mem := Ideal.mem_span_singleton.mpr ⟨(1, 2 / 3), by norm_num [Prod.ext_iff]⟩
  exists_σ_π_eq := ⟨⟨(3 / 2, 2 / 3), (2 / 3, 3 / 2), by norm_num [Prod.ext_iff],
    by norm_num [Prod.ext_iff]⟩, by
      change ((3, 2) : ℚ × ℚ) = (3 / 2, 2 / 3) * (2, 3)
      norm_num [Prod.ext_iff]⟩

/-- The logarithm `f(X) = X` over the test set up (the additive law). -/
def testLaw : TwistedLubinTate testData where
  log := X
  constantCoeff_log := constantCoeff_X
  coeff_one_log := coeff_one_X
  funEq _ := ⟨_, (Algebra.algebraMap_self_apply _).symm⟩

@[simp] theorem testData_q : testData.q = 2 := rfl
@[simp] theorem testData_π : testData.π = (2, 3) := rfl
@[simp] theorem testData_σ_apply (x : ℚ × ℚ) : testData.σ x = (x.2, x.1) := rfl
@[simp] theorem testData_σ_iterate_two (x : ℚ × ℚ) : testData.σ^[2] x = x := rfl
@[simp] theorem testLaw_log : testLaw.log = X := rfl

theorem twistedPow_one_test : ((testData.twistedPow 1 : (ℚ × ℚ)ˣ) : ℚ × ℚ) = (2, 3) := by
  rw [twistedPow_one]
  rfl

theorem twistedPow_two_test : ((testData.twistedPow 2 : (ℚ × ℚ)ˣ) : ℚ × ℚ) = (6, 6) := by
  norm_num [Data.twistedPow, Finset.prod_range_succ, Prod.ext_iff]

theorem log_two_two : Nat.log 2 2 = 1 := by norm_num

theorem log_two_four : Nat.log 2 4 = 2 := by norm_num

theorem epsilon_eq_of_iff {α : Type*} [Nonempty α] {P : α → Prop} {a : α}
    (h : ∀ x, P x ↔ x = a) : Classical.epsilon P = a :=
  (h _).1 (Classical.epsilon_spec ⟨a, (h a).2 rfl⟩)

theorem map_map_id {n : ℕ} (x : PowerSeries (MvPolynomial (Fin n × ℕ) (ℚ × ℚ))) :
    x.map (MvPolynomial.map (algebraMap (ℚ × ℚ) (ℚ × ℚ))) = x := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [coeff_map, Algebra.algebraMap_self, MvPolynomial.map_id]

theorem logCurve_test {n : ℕ} (x : PowerSeries (MvPolynomial (Fin n × ℕ) (ℚ × ℚ)))
    (hx : x.constantCoeff = 0) : testLaw.logCurve x = x :=
  subst_X (HasSubst.of_constantCoeff_zero' hx)

theorem constantCoeff_univCurve {n : ℕ} (j : Fin n) :
    (univCurve (ℚ × ℚ) n j).constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, univCurve, coeff_mk, if_pos rfl]

theorem constantCoeff_test {L : Type*} [CommRing L] (c : ℕ → L) :
    PowerSeries.constantCoeff
      (PowerSeries.mk fun n ↦ if testData.q ^ Nat.log testData.q n = n then c n else 0) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  simp

/-- Over the test set up, an operation is its logarithm formula on the universal curves, pushed
along the classifying map. -/
theorem liftOp_test {B : Type*} [CommRing B] [Algebra (ℚ × ℚ) B] {n : ℕ}
    (Φ : (Fin n → PowerSeries (MvPolynomial (Fin n × ℕ) (ℚ × ℚ))) →
      PowerSeries (MvPolynomial (Fin n × ℕ) (ℚ × ℚ)))
    (hΦ : (Φ (univCurve (ℚ × ℚ) n)).constantCoeff = 0) (γ : Fin n → PowerSeries B) :
    testLaw.liftOp Φ γ = (Φ (univCurve (ℚ × ℚ) n)).map
      (MvPolynomial.aeval fun jk : Fin n × ℕ ↦ coeff jk.2 (γ jk.1) :
        MvPolynomial (Fin n × ℕ) (ℚ × ℚ) →ₐ[ℚ × ℚ] B).toRingHom := by
  have hu : (fun j ↦ testLaw.logCurve ((univCurve (ℚ × ℚ) n j).map
      (MvPolynomial.map (algebraMap (ℚ × ℚ) (ℚ × ℚ))))) = univCurve (ℚ × ℚ) n := by
    funext j
    rw [map_map_id, logCurve_test _ (constantCoeff_univCurve j)]
  have key : ∀ δ : PowerSeries (MvPolynomial (Fin n × ℕ) (ℚ × ℚ)), (δ.constantCoeff = 0 ∧
      testLaw.logCurve (δ.map (MvPolynomial.map (algebraMap (ℚ × ℚ) (ℚ × ℚ)))) =
        Φ fun j ↦ testLaw.logCurve ((univCurve (ℚ × ℚ) n j).map
          (MvPolynomial.map (algebraMap (ℚ × ℚ) (ℚ × ℚ))))) ↔
      δ = Φ (univCurve (ℚ × ℚ) n) := by
    intro δ
    rw [hu, map_map_id]
    constructor
    · rintro ⟨h0, h⟩
      rwa [logCurve_test _ h0] at h
    · rintro rfl
      exact ⟨hΦ, logCurve_test _ hΦ⟩
  rw [liftOp]
  congr 1
  exact epsilon_eq_of_iff key

theorem coeff_qTypification (γ : PowerSeries (ℚ × ℚ)) (n : ℕ) :
    coeff n (testLaw.qTypification γ) = if 2 ^ Nat.log 2 n = n then coeff n γ else 0 := by
  rw [qTypification, liftOp_test, coeff_map]
  · simp only [Data.qPart, univCurve, coeff_mk, testData_q]
    split_ifs <;> simp_all
  · exact constantCoeff_test _

theorem coeff_curveMul (γ δ : PowerSeries (ℚ × ℚ)) (n : ℕ) :
    coeff n (testLaw.curveMul γ δ) = if 2 ^ Nat.log 2 n = n then
      ((testData.twistedPow (Nat.log 2 n) : (ℚ × ℚ)ˣ) : ℚ × ℚ) * coeff n γ * coeff n δ
      else 0 := by
  rw [curveMul, liftOp_test, coeff_map]
  · simp only [Data.logMul, univCurve, coeff_mk, testData_q]
    split_ifs <;> simp_all
  · exact constantCoeff_test _

theorem coeff_curveOne (n : ℕ) :
    coeff n (testLaw.curveOne (ℚ × ℚ)) = if 2 ^ Nat.log 2 n = n then
      (((testData.twistedPow (Nat.log 2 n))⁻¹ : (ℚ × ℚ)ˣ) : ℚ × ℚ) else 0 := by
  rw [curveOne, liftOp_test, coeff_map]
  · simp only [Data.logOne, coeff_mk, testData_q]
    split_ifs <;> simp_all
  · exact constantCoeff_test _

theorem coeff_curveSMul (a : ℚ × ℚ) (γ : PowerSeries (ℚ × ℚ)) (n : ℕ) :
    coeff n (testLaw.curveSMul a γ) =
      if 2 ^ Nat.log 2 n = n then (testData.σ ^ Nat.log 2 n) a * coeff n γ else 0 := by
  rw [curveSMul, liftOp_test, coeff_map]
  · simp only [Data.logSMul, univCurve, coeff_mk, testData_q]
    split_ifs <;> simp_all
  · exact constantCoeff_test _

theorem coeff_frobenius (γ : PowerSeries (ℚ × ℚ)) (n : ℕ) :
    coeff n (testLaw.frobenius γ) =
      if 2 ^ Nat.log 2 n = n then (testData.σ ^ Nat.log 2 n) (2, 3) * coeff (2 * n) γ
      else 0 := by
  rw [frobenius, liftOp_test, coeff_map]
  · simp only [Data.logFrobenius, univCurve, coeff_mk, testData_q]
    split_ifs <;> simp_all
  · exact constantCoeff_test _

/-- q-typification keeps the terms `t = t^{q⁰}` and `t⁴ = t^{q²}` and removes `t⁶` (`q = 2`). -/
theorem coeff_qTypification_values (γ : PowerSeries (ℚ × ℚ)) :
    coeff 1 (testLaw.qTypification γ) = coeff 1 γ ∧
      coeff 4 (testLaw.qTypification γ) = coeff 4 γ ∧ coeff 6 (testLaw.qTypification γ) = 0 := by
  simp only [coeff_qTypification]
  norm_num

/-- The curve `t` is q-typical. -/
theorem X_mem_qTypicalCurves : X ∈ testLaw.qTypicalCurves (ℚ × ℚ) := by
  refine ⟨X, PowerSeries.ext fun n ↦ ?_⟩
  rw [coeff_qTypification, coeff_X]
  split_ifs <;> simp_all

/-- The curve `t + t³` is not q-typical (`q = 2`). -/
theorem X_add_X_pow_three_not_mem_qTypicalCurves :
    X + X ^ 3 ∉ testLaw.qTypicalCurves (ℚ × ℚ) := by
  rintro ⟨γ, hγ⟩
  have h := congrArg (coeff 3) hγ
  rw [coeff_qTypification] at h
  norm_num [coeff_X, coeff_X_pow] at h

/-- For `f(X) = X` the law is additive: `γ +_F δ = γ + δ` in degrees `≥ 1`. -/
theorem coeff_curveAdd (γ δ : PowerSeries (ℚ × ℚ)) (n : ℕ) (hn : n ≠ 0) :
    coeff n (testLaw.curveAdd γ δ) = coeff n γ + coeff n δ := by
  rw [curveAdd, liftOp_test, coeff_map]
  · simp [univCurve, hn]
  · simp [constantCoeff_univCurve]

/-- The logarithm `f(X) = X + X³` over the test set up (`funEq` is trivial as `A = K`). -/
def testLaw3 : TwistedLubinTate testData where
  log := X + X ^ 3
  constantCoeff_log := by simp
  coeff_one_log := by simp [coeff_X_pow]
  funEq _ := ⟨_, (Algebra.algebraMap_self_apply _).symm⟩

theorem logCurve_test3 {n : ℕ} (x : PowerSeries (MvPolynomial (Fin n × ℕ) (ℚ × ℚ)))
    (hx : x.constantCoeff = 0) : testLaw3.logCurve x = x + x ^ 3 := by
  have ha := HasSubst.of_constantCoeff_zero' hx
  change (X + X ^ 3 : PowerSeries (ℚ × ℚ)).subst x = _
  rw [subst_add ha, subst_pow ha, subst_X ha]

theorem coeff_pow_three {R : Type*} [CommRing R] (x : PowerSeries R)
    (hx : x.constantCoeff = 0) :
    coeff 1 (x ^ 3) = 0 ∧ coeff 3 (x ^ 3) = coeff 1 x ^ 3 := by
  obtain ⟨y, rfl⟩ := X_dvd_iff.mpr hx
  rw [mul_pow, coeff_X_pow_mul', coeff_X_pow_mul', if_neg (by norm_num), if_pos le_rfl,
    Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_pow,
    show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  exact ⟨rfl, rfl⟩

/-- Over the test set up with `f(X) = X + X³`, the `t³` coefficient of an operation with
logarithm `y` is `y₃ - y₁³`, pushed along the classifying map. -/
theorem coeff_three_liftOp_test3 {B : Type*} [CommRing B] [Algebra (ℚ × ℚ) B] {n : ℕ}
    (Φ : (Fin n → PowerSeries (MvPolynomial (Fin n × ℕ) (ℚ × ℚ))) →
      PowerSeries (MvPolynomial (Fin n × ℕ) (ℚ × ℚ)))
    (hΦ : (Φ fun j ↦ testLaw3.logCurve ((univCurve (ℚ × ℚ) n j).map
      (MvPolynomial.map (algebraMap (ℚ × ℚ) (ℚ × ℚ))))).constantCoeff = 0)
    (γ : Fin n → PowerSeries B) :
    coeff 3 (testLaw3.liftOp Φ γ) =
      (MvPolynomial.aeval fun jk : Fin n × ℕ ↦ coeff jk.2 (γ jk.1) :
        MvPolynomial (Fin n × ℕ) (ℚ × ℚ) →ₐ[ℚ × ℚ] B)
      (coeff 3 (Φ fun j ↦ testLaw3.logCurve ((univCurve (ℚ × ℚ) n j).map
        (MvPolynomial.map (algebraMap (ℚ × ℚ) (ℚ × ℚ))))) -
       coeff 1 (Φ fun j ↦ testLaw3.logCurve ((univCurve (ℚ × ℚ) n j).map
        (MvPolynomial.map (algebraMap (ℚ × ℚ) (ℚ × ℚ))))) ^ 3) := by
  rw [liftOp, coeff_map]
  set y := Φ fun j ↦ testLaw3.logCurve ((univCurve (ℚ × ℚ) n j).map
    (MvPolynomial.map (algebraMap (ℚ × ℚ) (ℚ × ℚ))))
  have hy : HasSubst y := HasSubst.of_constantCoeff_zero' hΦ
  have hu : IsUnit (coeff 1 testLaw3.log) := by rw [testLaw3.coeff_one_log]; exact isUnit_one
  have hex : ∃ δ : PowerSeries (MvPolynomial (Fin n × ℕ) (ℚ × ℚ)), δ.constantCoeff = 0 ∧
      testLaw3.logCurve (δ.map (MvPolynomial.map (algebraMap (ℚ × ℚ) (ℚ × ℚ)))) = y := by
    refine ⟨(testLaw3.log.substInvOfIsUnit hu).subst y,
      constantCoeff_subst_eq_zero hΦ _ (constantCoeff_substInvOfIsUnit _ _), ?_⟩
    rw [map_map_id, logCurve, ← subst_comp_subst_apply (HasSubst.substInvOfIsUnit _ _) hy,
      subst_substInvOfIsUnit_right _ testLaw3.constantCoeff_log, subst_X hy]
  set ε := Classical.epsilon fun δ : PowerSeries (MvPolynomial (Fin n × ℕ) (ℚ × ℚ)) ↦
    δ.constantCoeff = 0 ∧
      testLaw3.logCurve (δ.map (MvPolynomial.map (algebraMap (ℚ × ℚ) (ℚ × ℚ)))) = y
  obtain ⟨h0, h⟩ : ε.constantCoeff = 0 ∧ _ := Classical.epsilon_spec hex
  rw [map_map_id, logCurve_test3 _ h0] at h
  obtain ⟨h1, h3⟩ := coeff_pow_three _ h0
  rw [← h, map_add, map_add, h1, h3, _root_.add_zero, add_sub_cancel_right]
  rfl

theorem coeff_logCurve_univCurve_test3 {n : ℕ} (j : Fin n) :
    coeff 1 (testLaw3.logCurve ((univCurve (ℚ × ℚ) n j).map
      (MvPolynomial.map (algebraMap (ℚ × ℚ) (ℚ × ℚ))))) = MvPolynomial.X (j, 1) ∧
    coeff 3 (testLaw3.logCurve ((univCurve (ℚ × ℚ) n j).map
      (MvPolynomial.map (algebraMap (ℚ × ℚ) (ℚ × ℚ))))) =
      MvPolynomial.X (j, 3) + MvPolynomial.X (j, 1) ^ 3 := by
  obtain ⟨h1, h3⟩ := coeff_pow_three _ (constantCoeff_univCurve (n := n) j)
  rw [map_map_id, logCurve_test3 _ (constantCoeff_univCurve j), map_add, map_add, h1, h3]
  simp [univCurve]

/-- For `f(X) = X + X³`: `i^σ_π(t) = f⁻¹(t) = t - t³ + ⋯` (the `t³` term of `f(t)` is removed),
so the `t³` coefficient is `-1`, not `0` as for `f(X) = X`. -/
theorem coeff_three_qTypification_X :
    coeff 3 (testLaw3.qTypification (X : PowerSeries (ℚ × ℚ))) = -1 := by
  rw [qTypification, coeff_three_liftOp_test3]
  · have h31 : Nat.log 2 3 = 1 := by norm_num
    simp only [Data.qPart, coeff_mk, testData_q, h31, Nat.log_one_right,
      (coeff_logCurve_univCurve_test3 _).1]
    simp [coeff_X]
  · exact constantCoeff_test _

/-- For `f(X) = X + X³`: `t +_F t = f⁻¹(2t + 2t³) = 2t - 6t³ + ⋯`, so the `t³` coefficient is
`-6`, not `0` as for `t + t`. -/
theorem coeff_three_curveAdd_X_X :
    coeff 3 (testLaw3.curveAdd (X : PowerSeries (ℚ × ℚ)) X) = -6 := by
  rw [curveAdd, coeff_three_liftOp_test3]
  · simp only [map_add, (coeff_logCurve_univCurve_test3 _).1,
      (coeff_logCurve_univCurve_test3 _).2]
    norm_num [coeff_X]
  · simp only [Fin.isValue, map_add, map_map_id, logCurve_test3 _ (constantCoeff_univCurve _),
      map_pow, constantCoeff_univCurve]
    norm_num

/-- In degree `t = t^{q⁰}` the product is `x₀ y₀` (`m_0 = 1`). -/
theorem coeff_one_curveMul (γ δ : PowerSeries (ℚ × ℚ)) :
    coeff 1 (testLaw.curveMul γ δ) = coeff 1 γ * coeff 1 δ := by
  rw [coeff_curveMul, Nat.log_one_right, if_pos (pow_zero (2 : ℕ)), twistedPow_zero,
    Units.val_one, one_mul]

/-- In degree `t⁴ = t^{q²}` the product is `π σ(π) x₂ y₂ = (6, 6) x₂ y₂`, not `π² x₂ y₂`. -/
theorem coeff_four_curveMul (γ δ : PowerSeries (ℚ × ℚ)) :
    coeff 4 (testLaw.curveMul γ δ) = (6, 6) * coeff 4 γ * coeff 4 δ := by
  rw [coeff_curveMul, log_two_four, if_pos (show (2 : ℕ) ^ 2 = 4 by norm_num),
    twistedPow_two_test]

/-- The `t²` coefficient of `e_π` is `π⁻¹`. -/
theorem coeff_two_curveOne : (2, 3) * coeff 2 (testLaw.curveOne (ℚ × ℚ)) = 1 := by
  rw [coeff_curveOne, log_two_two, if_pos (pow_one (2 : ℕ)),
    ← twistedPow_one_test, Units.mul_inv]

/-- The `t⁴` coefficient of `e_π` is `(π σ(π))⁻¹ = (6, 6)⁻¹`, not `π⁻²`. -/
theorem coeff_four_curveOne : (6, 6) * coeff 4 (testLaw.curveOne (ℚ × ℚ)) = 1 := by
  rw [coeff_curveOne, log_two_four, if_pos (show (2 : ℕ) ^ 2 = 4 by norm_num),
    ← twistedPow_two_test, Units.mul_inv]

/-- `{a}_F` multiplies the `t` coefficient by `a`. -/
theorem coeff_one_curveSMul (a : ℚ × ℚ) (γ : PowerSeries (ℚ × ℚ)) :
    coeff 1 (testLaw.curveSMul a γ) = a * coeff 1 γ := by
  rw [coeff_curveSMul]
  simp

/-- `{a}_F` multiplies the `t^q` coefficient by `σ(a)`, not by `a`. -/
theorem coeff_two_curveSMul (a : ℚ × ℚ) (γ : PowerSeries (ℚ × ℚ)) :
    coeff 2 (testLaw.curveSMul a γ) = (a.2, a.1) * coeff 2 γ := by
  simp [coeff_curveSMul, log_two_two]

/-- `π · coeff_{t^q}({a}_F e_π) = σ(a)`. -/
theorem coeff_two_curveAlgebraMap (a : ℚ × ℚ) :
    (2, 3) * coeff 2 (testLaw.curveAlgebraMap (ℚ × ℚ) a) = (a.2, a.1) := by
  rw [curveAlgebraMap, coeff_two_curveSMul, coeff_curveOne, log_two_two,
    if_pos (pow_one (2 : ℕ)), ← twistedPow_one_test, mul_left_comm, Units.mul_inv, mul_one]

/-- `π σ(π) · coeff_{t^{q²}}({a}_F e_π) = σ²(a) = a`. -/
theorem coeff_four_curveAlgebraMap (a : ℚ × ℚ) :
    (6, 6) * coeff 4 (testLaw.curveAlgebraMap (ℚ × ℚ) a) = a := by
  rw [curveAlgebraMap, coeff_curveSMul, coeff_curveOne, log_two_four,
    if_pos (show (2 : ℕ) ^ 2 = 4 by norm_num), if_pos (show (2 : ℕ) ^ 2 = 4 by norm_num),
    ← twistedPow_two_test, RingHom.coe_pow, testData_σ_iterate_two, mul_left_comm, Units.mul_inv,
    mul_one]

/-- `f(f^σ_q γ)` has `t` coefficient `π x₁`, `x₁` the `t^q` coefficient of `f(γ)`. -/
theorem coeff_one_frobenius (γ : PowerSeries (ℚ × ℚ)) :
    coeff 1 (testLaw.frobenius γ) = (2, 3) * coeff 2 γ := by
  rw [coeff_frobenius]
  simp

/-- `f(f^σ_q γ)` has `t^q` coefficient `σ(π) x₂ = (3, 2) x₂`, not `π x₂`. -/
theorem coeff_two_frobenius (γ : PowerSeries (ℚ × ℚ)) :
    coeff 2 (testLaw.frobenius γ) = (3, 2) * coeff 4 γ := by
  simp [coeff_frobenius, log_two_two]

/-- For `f(X) = X`: `w^q_{π,2}(Z) = π σ(π) Z_2 = (6, 6) Z_2`. -/
theorem wittPolynomial_two_test :
    testLaw.wittPolynomial 2 = MvPolynomial.C (6, 6) * MvPolynomial.X 2 := by
  simp [wittPolynomial, twistedPow_two_test, coeff_X]

end FormalGroup.TwistedLubinTate.Sanity

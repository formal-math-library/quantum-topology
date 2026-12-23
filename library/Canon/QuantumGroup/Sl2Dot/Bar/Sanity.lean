/-
Tests for the bar involution of the integral form of idempotented quantum `sl₂`.
-/
import Canon.QuantumGroup.Sl2Dot.Bar
import Canon.Lemmas.QuantumGroup.BarField

/-!
# Tests for the bar involution

* `barField` is the bar involution `QuantumGroup.ratFuncBar` of `ℚ(q)`: it sends `q` to `q⁻¹`
  and is an involution.
* `barExt` fixes `E`, `F` and the idempotents, exchanges `K` and `K⁻¹`, is semilinear along
  `barField` and is an involution; semilinearity alone does not determine it, since there is a
  second semilinear ring endomorphism, which exchanges `E` and `F` and also preserves the integral
  form.
* `bar` is the restriction of `barExt`; it is an involution and not the identity, it is antilinear
  for multiplication by powers of `q`, it sends `q^s E^(a) F^(b) 1_n` to `q^(-s) E^(a) F^(b) 1_n`
  and `q^s F^(b) E^(a) 1_n` to `q^(-s) F^(b) E^(a) 1_n`, and it is the only ring endomorphism of
  the integral form with these values on the generators `q^k E^(a) 1_n` and `q^k F^(a) 1_n`.
-/

namespace QuantumGroup.Sl2Dot

/-- `barField` is the bar involution of `ℚ(q)` used for quantum groups in general. -/
theorem barField_eq_ratFuncBar : barField = QuantumGroup.ratFuncBar :=
  rfl

/-- The bar involution of the scalars sends `q` to `q⁻¹`. -/
theorem barField_apply_q : barField q = q⁻¹ :=
  liftRingHom_eval₂_q_inv_q

/-- The bar involution of the scalars sends `q^k` to `q^(-k)`. -/
theorem barField_q_zpow (k : ℤ) : barField (q ^ k) = q ^ (-k) := by
  rw [map_zpow₀, barField_apply_q, inv_zpow, zpow_neg]

/-- The bar involution of the scalars is an involution. -/
theorem barField_barField (c : RatFunc ℚ) : barField (barField c) = c :=
  QuantumGroup.ratFuncBar_ratFuncBar c

/-- The bar involution of the scalars is not the identity: `q ≠ q⁻¹`. -/
theorem barField_ne_id : barField ≠ RingHom.id (RatFunc ℚ) := by
  intro h
  have h1 : barField q = q := by rw [h, RingHom.id_apply]
  rw [barField_apply_q] at h1
  have h2 : (q : RatFunc ℚ) * q = 1 := by
    nth_rewrite 1 [← h1]
    exact inv_mul_cancel₀ RatFunc.X_ne_zero
  have h3 : (RatFunc.X : RatFunc ℚ) * RatFunc.X = 1 := h2
  rw [← RatFunc.algebraMap_X, ← map_mul, ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))] at h3
  have h4 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h3)
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero Polynomial.X_ne_zero,
    Polynomial.natDegree_X, Polynomial.natDegree_one] at h4
  exact absurd h4 (by norm_num)

/-- The bar involution of `Uext` is semilinear along the bar involution of the scalars. -/
theorem barExt_apply_smul (c : RatFunc ℚ) (x : Uext) : barExt (c • x) = barField c • barExt x :=
  semilinearEnd_smul _ _ _ c x

/-- The bar involution fixes `E`. -/
theorem barExt_apply_E : barExt E = E :=
  semilinearEnd_E _ _ _

/-- The bar involution fixes `F`. -/
theorem barExt_apply_F : barExt F = F :=
  semilinearEnd_F _ _ _

/-- The bar involution sends `K` to `K⁻¹`. -/
theorem barExt_apply_K : barExt K = Kinv :=
  semilinearEnd_K _ _ _

/-- The bar involution sends `K⁻¹` to `K`. -/
theorem barExt_apply_Kinv : barExt Kinv = K :=
  semilinearEnd_Kinv _ _ _

/-- The bar involution fixes every idempotent `1_n`. -/
theorem barExt_apply_idem (n : ℤ) : barExt (idem n) = idem n :=
  semilinearEnd_idem _ _ _ n

/-- The bar involution fixes the divided powers of `E`. -/
theorem barExt_apply_divPow_E (a : ℕ) : barExt (dividedPowerB qUnit E a) = dividedPowerB qUnit E a := by
  rw [barExt, semilinearEnd_divPow _ _ _ barField_apply_q, semilinearEnd_E]
  rfl

/-- The bar involution fixes the divided powers of `F`. -/
theorem barExt_apply_divPow_F (a : ℕ) : barExt (dividedPowerB qUnit F a) = dividedPowerB qUnit F a := by
  rw [barExt, semilinearEnd_divPow _ _ _ barField_apply_q, semilinearEnd_F]
  rfl

/-- The element of `Uext` under `barUdot x` is the image under `barExt` of the element under
`x`. -/
theorem incl_barUdot_apply (x : Udot) : Udot.incl (barUdot x) = barExt (Udot.incl x) :=
  rfl

/-- The element of `U̇` under `bar x` is the image under `barUdot` of the element under `x`. -/
theorem bar_apply_coe (x : integralForm) : (bar x : Udot) = barUdot (x : Udot) :=
  rfl

/-- The bar involution of `U̇` is semilinear along the bar involution of the scalars. -/
theorem barUdot_apply_smul (c : RatFunc ℚ) (x : Udot) : barUdot (c • x) = barField c • barUdot x :=
  Subtype.ext ((congrArg barExt (map_smul Udot.incl c x)).trans (barExt_apply_smul c _))

/-- The bar involution is antilinear for powers of `q`: `ψ (q^k x) = q^(-k) ψ x`. -/
theorem bar_zpow_smul (k : ℤ) (x y : integralForm) (h : (y : Udot) = q ^ k • (x : Udot)) :
    (bar y : Udot) = q ^ (-k) • (bar x : Udot) := by
  rw [bar_apply_coe, bar_apply_coe, h, barUdot_apply_smul, barField_q_zpow]

/-- The formula for `ψ` on the spanning elements `q^s E^(a) F^(b) 1_n` of the integral form. -/
theorem bar_zpow_smul_divPow_E_mul_divPow_F (s : ℤ) (a b : ℕ) (n : ℤ) (x : integralForm)
    (h : Udot.incl (x : Udot) = q ^ s • (dividedPowerB qUnit E a * dividedPowerB qUnit F b * idem n)) :
    Udot.incl (bar x : Udot) = q ^ (-s) • (dividedPowerB qUnit E a * dividedPowerB qUnit F b * idem n) := by
  rw [bar_apply_coe, incl_barUdot_apply, h, barExt_apply_smul, barField_q_zpow, map_mul, map_mul,
    barExt_apply_divPow_E, barExt_apply_divPow_F, barExt_apply_idem]

/-- The formula for `ψ` on the spanning elements `q^s F^(b) E^(a) 1_n` of the integral form. -/
theorem bar_zpow_smul_divPow_F_mul_divPow_E (s : ℤ) (a b : ℕ) (n : ℤ) (x : integralForm)
    (h : Udot.incl (x : Udot) = q ^ s • (dividedPowerB qUnit F b * dividedPowerB qUnit E a * idem n)) :
    Udot.incl (bar x : Udot) = q ^ (-s) • (dividedPowerB qUnit F b * dividedPowerB qUnit E a * idem n) := by
  rw [bar_apply_coe, incl_barUdot_apply, h, barExt_apply_smul, barField_q_zpow, map_mul, map_mul,
    barExt_apply_divPow_E, barExt_apply_divPow_F, barExt_apply_idem]

/-- The bar involution of `Uext` is an involution. -/
theorem barExt_barExt (x : Uext) : barExt (barExt x) = x := by
  induction x using Uext.induction with
  | hc c =>
    rw [Algebra.algebraMap_eq_smul_one, barExt_apply_smul, barExt_apply_smul, map_one, map_one,
      barField_barField]
  | hE => rw [barExt_apply_E, barExt_apply_E]
  | hF => rw [barExt_apply_F, barExt_apply_F]
  | hK => rw [barExt_apply_K, barExt_apply_Kinv]
  | hKinv => rw [barExt_apply_Kinv, barExt_apply_K]
  | hidem n => rw [barExt_apply_idem, barExt_apply_idem]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hmul x y hx hy => rw [map_mul, map_mul, hx, hy]

/-- Semilinearity along `barField` does not determine the bar involution: a second ring
endomorphism of `Uext` is semilinear along `barField` and maps the integral form into itself; it
exchanges `E` and `F`, fixes `K` and sends `1_n` to `1_{-n}` (it is the bar involution composed
with the Cartan involution), and it differs from `barExt`. -/
theorem exists_semilinear_ne_barExt :
    ∃ f : Uext →+* Uext, (∀ (c : RatFunc ℚ) (x : Uext), f (c • x) = barField c • f x) ∧
      f E = F ∧ f F = E ∧ f K = K ∧ (∀ n : ℤ, f (idem n) = idem (-n)) ∧
      (∀ x ∈ integralForm, ∀ y : Udot, Udot.incl y = f (Udot.incl x) → y ∈ integralForm) ∧
      f ≠ barExt := by
  refine ⟨semilinearEnd barField (Sum.elim ![F, E, K, Kinv] fun n => idem (-n))
    (semilinearLift_rel barField _ barField_apply_q rels_inv_swap), semilinearEnd_smul _ _ _,
    semilinearEnd_E _ _ _, semilinearEnd_F _ _ _, semilinearEnd_K _ _ _,
    fun n => semilinearEnd_idem _ _ _ n,
    fun x hx => mem_integralForm_of_incl_eq_semilinearEnd_swap barField _ _ barField_apply_q rfl
      rfl (fun _ => ⟨_, rfl⟩) hx, fun h => ?_⟩
  have h1 := RingHom.congr_fun h (idem 1)
  rw [semilinearEnd_idem, barExt_apply_idem] at h1
  have h2 : idem (-1) = idem 1 := h1
  have h3 := rels.p_mul_p (-1) 1
  rw [h2, rels.p_mul_p, if_pos rfl, if_neg (by norm_num)] at h3
  exact idem_ne_zero 1 h3

/-- The bar involution `ψ` is an involution. -/
theorem bar_bar (x : integralForm) : bar (bar x) = x :=
  Subtype.ext (Udot.incl_injective (by
    rw [bar_apply_coe, incl_barUdot_apply, bar_apply_coe, incl_barUdot_apply, barExt_barExt]))

/-- The bar involution fixes the idempotents `1_n`. -/
theorem bar_of_one (n : ℤ) (x : integralForm) (h : (x : Udot) = Udot.of 1 n 1) : bar x = x := by
  apply Subtype.ext
  apply Udot.incl_injective
  rw [bar_apply_coe, incl_barUdot_apply, h, Udot.incl_of, one_mul, mul_one, barExt_apply_idem]

/-- The bar involution is not the identity: it sends `q 1_0` to `q⁻¹ 1_0`, which is a different
element. -/
theorem bar_ne_id : bar ≠ NonUnitalRingHom.id integralForm := by
  intro h
  have h0 : Udot.of 1 0 1 ∈ integralForm :=
    NonUnitalSubring.subset_closure ⟨0, 0, 0, Or.inl (by
      rw [Udot.incl_of, mul_one, divPow_zero, zpow_zero, one_smul])⟩
  have h1 : q • Udot.of 1 0 1 ∈ integralForm :=
    NonUnitalSubring.subset_closure ⟨1, 0, 0, Or.inl (by
      rw [map_smul, Udot.incl_of, mul_one, divPow_zero, zpow_one])⟩
  have h2 := bar_zpow_smul 1 ⟨_, h0⟩ ⟨_, h1⟩ (by rw [zpow_one])
  rw [h, NonUnitalRingHom.id_apply, NonUnitalRingHom.id_apply] at h2
  have h3 : (q : RatFunc ℚ) ≠ q ^ (-1 : ℤ) := by
    intro h4
    have h5 : (RatFunc.X : RatFunc ℚ) ^ (1 : ℤ) = RatFunc.X ^ (-1 : ℤ) := by
      rw [zpow_one]
      exact h4
    exact absurd (ratFuncX_zpow_injective ℚ h5) (by norm_num)
  have h6 : Udot.of 1 0 1 = 0 := eq_zero_of_smul_eq_smul h3 h2
  have h7 := congrArg Udot.incl h6
  rw [Udot.incl_of, one_mul, mul_one, map_zero] at h7
  exact idem_ne_zero 0 h7

/-- The bar involution is the only ring endomorphism of the integral form that sends
`q^k E^(a) 1_n` to `q^(-k) E^(a) 1_n` and `q^k F^(a) 1_n` to `q^(-k) F^(a) 1_n`. -/
theorem eq_bar_of_apply_zpow_smul (ψ : integralForm →ₙ+* integralForm)
    (hE : ∀ (k : ℤ) (a : ℕ) (n : ℤ) (x : integralForm),
      Udot.incl (x : Udot) = q ^ k • (dividedPowerB qUnit E a * idem n) →
        Udot.incl (ψ x : Udot) = q ^ (-k) • (dividedPowerB qUnit E a * idem n))
    (hF : ∀ (k : ℤ) (a : ℕ) (n : ℤ) (x : integralForm),
      Udot.incl (x : Udot) = q ^ k • (dividedPowerB qUnit F a * idem n) →
        Udot.incl (ψ x : Udot) = q ^ (-k) • (dividedPowerB qUnit F a * idem n)) :
    ψ = bar := by
  refine NonUnitalRingHom.ext fun x => ?_
  obtain ⟨y, hy⟩ := x
  refine NonUnitalSubring.closure_induction
    (p := fun y hy => ψ ⟨y, hy⟩ = bar ⟨y, hy⟩) ?_ ?_ ?_ ?_ ?_ hy
  · intro y hy
    have hy' := hy
    apply Subtype.ext
    apply Udot.incl_injective
    obtain ⟨k, a, n, h | h⟩ := hy'
    · refine (hE k a n ⟨y, NonUnitalSubring.subset_closure hy⟩ h).trans ?_
      symm
      change barExt (Udot.incl y) = _
      rw [h, barExt_apply_smul, barField_q_zpow, map_mul, barExt_apply_divPow_E,
        barExt_apply_idem]
    · refine (hF k a n ⟨y, NonUnitalSubring.subset_closure hy⟩ h).trans ?_
      symm
      change barExt (Udot.incl y) = _
      rw [h, barExt_apply_smul, barField_q_zpow, map_mul, barExt_apply_divPow_F,
        barExt_apply_idem]
  · exact (map_zero ψ).trans (map_zero bar).symm
  · intro x y hx hy h1 h2
    exact (map_add ψ ⟨x, hx⟩ ⟨y, hy⟩).trans ((congrArg₂ (· + ·) h1 h2).trans
      (map_add bar ⟨x, hx⟩ ⟨y, hy⟩).symm)
  · intro x hx h1
    exact (map_neg ψ ⟨x, hx⟩).trans ((congrArg (-·) h1).trans (map_neg bar ⟨x, hx⟩).symm)
  · intro x y hx hy h1 h2
    exact (map_mul ψ ⟨x, hx⟩ ⟨y, hy⟩).trans ((congrArg₂ (· * ·) h1 h2).trans
      (map_mul bar ⟨x, hx⟩ ⟨y, hy⟩).symm)

end QuantumGroup.Sl2Dot

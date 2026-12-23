/-
Tests for the Chevalley involution of the integral form of idempotented quantum `sl₂`.
-/
import Canon.QuantumGroup.Sl2Dot.Chevalley
import Canon.Lemmas.QuantumGroup.Sl2Dot.BarBasic

/-!
# Tests for the Chevalley involution

* `omegaExt` exchanges `E` and `F`, exchanges `K` and `K⁻¹`, sends `1_n` to `1_{-n}`, is linear
  over `ℚ(q)` and is an involution; it commutes with the bar involution.  Linearity and the
  values on `K`, `K⁻¹` and the idempotents do not determine it: the signed map `E ↦ -F`,
  `F ↦ -E` is a second such ring endomorphism, and it also preserves the integral form.
* `omega` is the restriction of `omegaExt`; on the piece `1_m U̇ 1_n` it is
  `1_m u 1_n ↦ 1_{-m} ω(u) 1_{-n}`; it sends `1_n` to `1_{-n}`, `E 1_n` to `F 1_{-n}` and
  `F 1_n` to `E 1_{-n}`, it is linear for multiplication by scalars, it sends
  `q^s 1_m E^(a) F^(b) 1_n` to `q^s 1_{-m} F^(a) E^(b) 1_{-n}` and `q^s 1_m F^(b) E^(a) 1_n` to
  `q^s 1_{-m} E^(b) F^(a) 1_{-n}`, it is an involution and not the identity, it commutes with the
  bar involution `ψ`, it maps the canonical basis to itself, and it is the only ring endomorphism
  of the integral form with these values on the generators `q^k E^(a) 1_n` and `q^k F^(a) 1_n`.
-/

namespace QuantumGroup.Sl2Dot

/-- The Chevalley involution of `Uext` is linear over `ℚ(q)`. -/
theorem omegaExt_apply_smul (c : RatFunc ℚ) (x : Uext) : omegaExt (c • x) = c • omegaExt x :=
  semilinearEnd_smul _ _ _ c x

/-- The Chevalley involution sends `E` to `F`. -/
theorem omegaExt_apply_E : omegaExt E = F :=
  semilinearEnd_E _ _ _

/-- The Chevalley involution sends `F` to `E`. -/
theorem omegaExt_apply_F : omegaExt F = E :=
  semilinearEnd_F _ _ _

/-- The Chevalley involution sends `K` to `K⁻¹`. -/
theorem omegaExt_apply_K : omegaExt K = Kinv :=
  semilinearEnd_K _ _ _

/-- The Chevalley involution sends `K⁻¹` to `K`. -/
theorem omegaExt_apply_Kinv : omegaExt Kinv = K :=
  semilinearEnd_Kinv _ _ _

/-- The Chevalley involution sends the idempotent `1_n` to `1_{-n}`. -/
theorem omegaExt_apply_idem (n : ℤ) : omegaExt (idem n) = idem (-n) :=
  semilinearEnd_idem _ _ _ n

/-- The Chevalley involution sends the divided power `E^(a)` to `F^(a)`. -/
theorem omegaExt_apply_divPow_E (a : ℕ) :
    omegaExt (dividedPowerB qUnit E a) = dividedPowerB qUnit F a := by
  rw [omegaExt, semilinearEnd_divPow_of_map_qFact _ _ _ rfl, semilinearEnd_E]
  rfl

/-- The Chevalley involution sends the divided power `F^(a)` to `E^(a)`. -/
theorem omegaExt_apply_divPow_F (a : ℕ) :
    omegaExt (dividedPowerB qUnit F a) = dividedPowerB qUnit E a := by
  rw [omegaExt, semilinearEnd_divPow_of_map_qFact _ _ _ rfl, semilinearEnd_F]
  rfl

/-- The Chevalley involution of `Uext` is an involution. -/
theorem omegaExt_omegaExt (x : Uext) : omegaExt (omegaExt x) = x := by
  induction x using Uext.induction with
  | hc c =>
    rw [Algebra.algebraMap_eq_smul_one, omegaExt_apply_smul, omegaExt_apply_smul, map_one,
      map_one]
  | hE => rw [omegaExt_apply_E, omegaExt_apply_F]
  | hF => rw [omegaExt_apply_F, omegaExt_apply_E]
  | hK => rw [omegaExt_apply_K, omegaExt_apply_Kinv]
  | hKinv => rw [omegaExt_apply_Kinv, omegaExt_apply_K]
  | hidem n => rw [omegaExt_apply_idem, omegaExt_apply_idem, neg_neg]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hmul x y hx hy => rw [map_mul, map_mul, hx, hy]

/-- The Chevalley involution of `Uext` commutes with the bar involution. -/
theorem omegaExt_barExt (x : Uext) : omegaExt (barExt x) = barExt (omegaExt x) := by
  have hK : barExt K = Kinv := semilinearEnd_K _ _ _
  have hKinv : barExt Kinv = K := semilinearEnd_Kinv _ _ _
  have hsmul : ∀ (c : RatFunc ℚ) (y : Uext), barExt (c • y) = barField c • barExt y :=
    semilinearEnd_smul _ _ _
  induction x using Uext.induction with
  | hc c =>
    rw [Algebra.algebraMap_eq_smul_one, hsmul, omegaExt_apply_smul, omegaExt_apply_smul, hsmul,
      map_one, map_one, map_one]
  | hE => rw [barExt_E, omegaExt_apply_E, barExt_F]
  | hF => rw [barExt_F, omegaExt_apply_F, barExt_E]
  | hK => rw [hK, omegaExt_apply_Kinv, omegaExt_apply_K, hKinv]
  | hKinv => rw [hKinv, omegaExt_apply_K, omegaExt_apply_Kinv, hK]
  | hidem n => rw [barExt_idem, omegaExt_apply_idem, barExt_idem]
  | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | hmul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]

/-- The generator `F` of `Uext` is not zero. -/
theorem F_ne_zero : F ≠ 0 := by
  intro h
  have h1 := linearIndependent_pbw.ne_zero ((1, 0, 0) : ℕ × ℕ × ℤ)
  rw [pow_one, pow_zero, mul_one, h, zero_mul] at h1
  exact h1 rfl

/-- Linearity and the values on `K`, `K⁻¹` and the idempotents do not determine the Chevalley
involution: a second ring endomorphism of `Uext` is linear over `ℚ(q)`, has the same values on
`K`, `K⁻¹` and the `1_n`, and maps the integral form into itself; it sends `E` to `-F` and `F`
to `-E` (the signed normalisation of the involution), and it differs from `omegaExt`. -/
theorem exists_linear_ne_omegaExt :
    ∃ f : Uext →+* Uext, (∀ (c : RatFunc ℚ) (x : Uext), f (c • x) = c • f x) ∧
      f E = -F ∧ f F = -E ∧ f K = Kinv ∧ f Kinv = K ∧ (∀ n : ℤ, f (idem n) = idem (-n)) ∧
      (∀ x ∈ integralForm, ∀ y : Udot, Udot.incl y = f (Udot.incl x) → y ∈ integralForm) ∧
      f ≠ omegaExt := by
  refine ⟨semilinearEnd (RingHom.id (RatFunc ℚ)) (Sum.elim ![-F, -E, Kinv, K] fun n => idem (-n))
    (semilinearLift_rel (RingHom.id (RatFunc ℚ)) _ rfl rels_neg_swap), semilinearEnd_smul _ _ _,
    semilinearEnd_E _ _ _, semilinearEnd_F _ _ _, semilinearEnd_K _ _ _,
    semilinearEnd_Kinv _ _ _, fun n => semilinearEnd_idem _ _ _ n,
    fun x hx => mem_integralForm_of_incl_eq_semilinearEnd_neg_swap (RingHom.id _) _ _ rfl rfl rfl
      (fun _ => ⟨_, rfl⟩) hx, fun h => ?_⟩
  have h1 := RingHom.congr_fun h E
  rw [semilinearEnd_E, omegaExt_apply_E] at h1
  have h2 : -F = F := h1
  have h3 : (2 : RatFunc ℚ) • F = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h2]
    exact neg_add_cancel F
  exact F_ne_zero ((smul_eq_zero.mp h3).resolve_left two_ne_zero)

/-- The element of `Uext` under `omegaUdot x` is the image under `omegaExt` of the element under
`x`. -/
theorem incl_omegaUdot_apply (x : Udot) : Udot.incl (omegaUdot x) = omegaExt (Udot.incl x) :=
  rfl

/-- The element of `U̇` under `omega x` is the image under `omegaUdot` of the element under
`x`. -/
theorem omega_apply_coe (x : integralForm) : (omega x : Udot) = omegaUdot (x : Udot) :=
  rfl

/-- On the piece `1_m U̇ 1_n` the Chevalley involution of `U̇` is the map induced by the
Chevalley involution of `U_q(sl₂)`: it sends `1_m u 1_n` to `1_{-m} ω(u) 1_{-n}`. -/
theorem incl_omegaUdot_idem_mul_mul_idem (m n : ℤ) (u : Uext) (x : Udot)
    (h : Udot.incl x = idem m * u * idem n) :
    Udot.incl (omegaUdot x) = idem (-m) * omegaExt u * idem (-n) := by
  rw [incl_omegaUdot_apply, h, map_mul, map_mul, omegaExt_apply_idem, omegaExt_apply_idem]

/-- On the elements `1_m u 1_n` of the integral form, `ω` is the map induced by the Chevalley
involution of `U_q(sl₂)`: it sends `1_m u 1_n` to `1_{-m} ω(u) 1_{-n}`. -/
theorem omega_idem_mul_mul_idem (m n : ℤ) (u : Uext) (x : integralForm)
    (h : Udot.incl (x : Udot) = idem m * u * idem n) :
    Udot.incl (omega x : Udot) = idem (-m) * omegaExt u * idem (-n) := by
  rw [omega_apply_coe, incl_omegaUdot_idem_mul_mul_idem m n u _ h]

/-- The Chevalley involution of `U̇` is linear over `ℚ(q)`. -/
theorem omegaUdot_apply_smul (c : RatFunc ℚ) (x : Udot) : omegaUdot (c • x) = c • omegaUdot x :=
  Subtype.ext ((congrArg omegaExt (map_smul Udot.incl c x)).trans (omegaExt_apply_smul c _))

/-- The Chevalley involution `ω` is linear: `ω (c x) = c ω x` for every scalar `c` of `ℚ(q)`
that keeps `x` in the integral form, in particular for the powers of `q`. -/
theorem omega_smul (c : RatFunc ℚ) (x y : integralForm) (h : (y : Udot) = c • (x : Udot)) :
    (omega y : Udot) = c • (omega x : Udot) := by
  rw [omega_apply_coe, omega_apply_coe, h, omegaUdot_apply_smul]

/-- The Chevalley involution sends the idempotent `1_n` to `1_{-n}`. -/
theorem omega_of_one (n : ℤ) (x : integralForm) (h : (x : Udot) = Udot.of 1 n 1) :
    (omega x : Udot) = Udot.of 1 (-n) 1 := by
  apply Udot.incl_injective
  rw [omega_apply_coe, incl_omegaUdot_apply, h, Udot.incl_of, Udot.incl_of, one_mul, mul_one,
    one_mul, mul_one, omegaExt_apply_idem]

/-- The Chevalley involution sends `E 1_n` to `F 1_{-n}`. -/
theorem omega_E_mul_idem (n : ℤ) (x : integralForm) (h : Udot.incl (x : Udot) = E * idem n) :
    Udot.incl (omega x : Udot) = F * idem (-n) := by
  rw [omega_apply_coe, incl_omegaUdot_apply, h, map_mul, omegaExt_apply_E, omegaExt_apply_idem]

/-- The Chevalley involution sends `F 1_n` to `E 1_{-n}`. -/
theorem omega_F_mul_idem (n : ℤ) (x : integralForm) (h : Udot.incl (x : Udot) = F * idem n) :
    Udot.incl (omega x : Udot) = E * idem (-n) := by
  rw [omega_apply_coe, incl_omegaUdot_apply, h, map_mul, omegaExt_apply_F, omegaExt_apply_idem]

/-- The formula for `ω` on the spanning elements `q^s 1_m E^(a) F^(b) 1_n` of the integral
form. -/
theorem omega_zpow_smul_idem_mul_divPow_E_mul_divPow_F (s m : ℤ) (a b : ℕ) (n : ℤ)
    (x : integralForm)
    (h : Udot.incl (x : Udot) =
      q ^ s • (idem m * dividedPowerB qUnit E a * dividedPowerB qUnit F b * idem n)) :
    Udot.incl (omega x : Udot) =
      q ^ s • (idem (-m) * dividedPowerB qUnit F a * dividedPowerB qUnit E b * idem (-n)) := by
  rw [omega_apply_coe, incl_omegaUdot_apply, h, omegaExt_apply_smul, map_mul, map_mul, map_mul,
    omegaExt_apply_divPow_E, omegaExt_apply_divPow_F, omegaExt_apply_idem, omegaExt_apply_idem]

/-- The formula for `ω` on the spanning elements `q^s 1_m F^(b) E^(a) 1_n` of the integral
form. -/
theorem omega_zpow_smul_idem_mul_divPow_F_mul_divPow_E (s m : ℤ) (a b : ℕ) (n : ℤ)
    (x : integralForm)
    (h : Udot.incl (x : Udot) =
      q ^ s • (idem m * dividedPowerB qUnit F b * dividedPowerB qUnit E a * idem n)) :
    Udot.incl (omega x : Udot) =
      q ^ s • (idem (-m) * dividedPowerB qUnit E b * dividedPowerB qUnit F a * idem (-n)) := by
  rw [omega_apply_coe, incl_omegaUdot_apply, h, omegaExt_apply_smul, map_mul, map_mul, map_mul,
    omegaExt_apply_divPow_E, omegaExt_apply_divPow_F, omegaExt_apply_idem, omegaExt_apply_idem]

/-- The Chevalley involution sends `E^(a) F^(b) 1_n` to `F^(a) E^(b) 1_{-n}`. -/
theorem omega_divEF (a b : ℕ) (n : ℤ) : omega (divEF a b n) = divFE b a (-n) := by
  apply Subtype.ext
  apply Udot.incl_injective
  change omegaExt (dividedPowerB qUnit E a * dividedPowerB qUnit F b * idem n) =
    dividedPowerB qUnit F a * dividedPowerB qUnit E b * idem (-n)
  rw [map_mul, map_mul, omegaExt_apply_divPow_E, omegaExt_apply_divPow_F, omegaExt_apply_idem]

/-- The Chevalley involution sends `F^(b) E^(a) 1_n` to `E^(b) F^(a) 1_{-n}`. -/
theorem omega_divFE (a b : ℕ) (n : ℤ) : omega (divFE a b n) = divEF b a (-n) := by
  apply Subtype.ext
  apply Udot.incl_injective
  change omegaExt (dividedPowerB qUnit F b * dividedPowerB qUnit E a * idem n) =
    dividedPowerB qUnit E b * dividedPowerB qUnit F a * idem (-n)
  rw [map_mul, map_mul, omegaExt_apply_divPow_E, omegaExt_apply_divPow_F, omegaExt_apply_idem]

/-- The Chevalley involution `ω` is an involution. -/
theorem omega_omega (x : integralForm) : omega (omega x) = x :=
  Subtype.ext (Udot.incl_injective (by
    rw [omega_apply_coe, incl_omegaUdot_apply, omega_apply_coe, incl_omegaUdot_apply,
      omegaExt_omegaExt]))

/-- The Chevalley involution commutes with the bar involution `ψ`. -/
theorem omega_bar (x : integralForm) : omega (bar x) = bar (omega x) :=
  Subtype.ext (Udot.incl_injective (by
    rw [omega_apply_coe, incl_omegaUdot_apply, incl_bar, incl_bar, omega_apply_coe,
      incl_omegaUdot_apply, omegaExt_barExt]))

/-- The Chevalley involution is not the identity: it sends `1_1` to `1_{-1}`, which is a
different element. -/
theorem omega_ne_id : omega ≠ NonUnitalRingHom.id integralForm := by
  intro h
  have h0 : Udot.of 1 1 1 ∈ integralForm :=
    NonUnitalSubring.subset_closure ⟨0, 0, 1, Or.inl (by
      rw [Udot.incl_of, mul_one, divPow_zero, zpow_zero, one_smul])⟩
  have h1 := omega_of_one 1 ⟨_, h0⟩ rfl
  rw [h, NonUnitalRingHom.id_apply] at h1
  have h2 := congrArg Udot.incl h1
  rw [Udot.incl_of, Udot.incl_of, one_mul, mul_one, one_mul, mul_one] at h2
  have h3 := rels.p_mul_p (-1) 1
  rw [← h2, rels.p_mul_p, if_pos rfl, if_neg (by norm_num)] at h3
  exact idem_ne_zero 1 h3

/-- The Chevalley involution maps Lusztig's canonical basis to itself. -/
theorem omega_mem_canonicalBasis {x : integralForm} (hx : x ∈ canonicalBasis) :
    omega x ∈ canonicalBasis := by
  rcases hx with ⟨a, b, n, hn, h⟩ | ⟨a, b, n, hn, h⟩
  · refine Or.inr ⟨b, a, -n, by omega, ?_⟩
    rw [omega_apply_coe, incl_omegaUdot_apply, h, map_mul, map_mul, omegaExt_apply_divPow_E,
      omegaExt_apply_divPow_F, omegaExt_apply_idem]
  · refine Or.inl ⟨b, a, -n, by omega, ?_⟩
    rw [omega_apply_coe, incl_omegaUdot_apply, h, map_mul, map_mul, omegaExt_apply_divPow_E,
      omegaExt_apply_divPow_F, omegaExt_apply_idem]

/-- The Chevalley involution is the only ring endomorphism of the integral form that sends
`q^k E^(a) 1_n` to `q^k F^(a) 1_{-n}` and `q^k F^(a) 1_n` to `q^k E^(a) 1_{-n}`. -/
theorem eq_omega_of_apply_zpow_smul (φ : integralForm →ₙ+* integralForm)
    (hE : ∀ (k : ℤ) (a : ℕ) (n : ℤ) (x : integralForm),
      Udot.incl (x : Udot) = q ^ k • (dividedPowerB qUnit E a * idem n) →
        Udot.incl (φ x : Udot) = q ^ k • (dividedPowerB qUnit F a * idem (-n)))
    (hF : ∀ (k : ℤ) (a : ℕ) (n : ℤ) (x : integralForm),
      Udot.incl (x : Udot) = q ^ k • (dividedPowerB qUnit F a * idem n) →
        Udot.incl (φ x : Udot) = q ^ k • (dividedPowerB qUnit E a * idem (-n))) :
    φ = omega := by
  refine NonUnitalRingHom.ext fun x => ?_
  obtain ⟨y, hy⟩ := x
  refine NonUnitalSubring.closure_induction
    (p := fun y hy => φ ⟨y, hy⟩ = omega ⟨y, hy⟩) ?_ ?_ ?_ ?_ ?_ hy
  · intro y hy
    have hy' := hy
    apply Subtype.ext
    apply Udot.incl_injective
    obtain ⟨k, a, n, h | h⟩ := hy'
    · refine (hE k a n ⟨y, NonUnitalSubring.subset_closure hy⟩ h).trans ?_
      symm
      change omegaExt (Udot.incl y) = _
      rw [h, omegaExt_apply_smul, map_mul, omegaExt_apply_divPow_E, omegaExt_apply_idem]
    · refine (hF k a n ⟨y, NonUnitalSubring.subset_closure hy⟩ h).trans ?_
      symm
      change omegaExt (Udot.incl y) = _
      rw [h, omegaExt_apply_smul, map_mul, omegaExt_apply_divPow_F, omegaExt_apply_idem]
  · exact (map_zero φ).trans (map_zero omega).symm
  · intro x y hx hy h1 h2
    exact (map_add φ ⟨x, hx⟩ ⟨y, hy⟩).trans ((congrArg₂ (· + ·) h1 h2).trans
      (map_add omega ⟨x, hx⟩ ⟨y, hy⟩).symm)
  · intro x hx h1
    exact (map_neg φ ⟨x, hx⟩).trans ((congrArg (-·) h1).trans (map_neg omega ⟨x, hx⟩).symm)
  · intro x y hx hy h1 h2
    exact (map_mul φ ⟨x, hx⟩ ⟨y, hy⟩).trans ((congrArg₂ (· * ·) h1 h2).trans
      (map_mul omega ⟨x, hx⟩ ⟨y, hy⟩).symm)

end QuantumGroup.Sl2Dot

import Canon.RingTheory.WittVector.Big.Lambda

noncomputable section

open PowerSeries TensorProduct

namespace PowerSeries

/-- `evalSymmAtRoots f p` is `q` evaluated at `e_i = (-1)^i a_i` whenever `q(e_1, …) = p`.
Catalogue: ht-def-universal-polynomials-p-i-x-y-q-n-i-x-from-symmetric-functio. -/
theorem evalSymmAtRoots_eq {R : Type*} [CommRing R] (f : R⟦X⟧) {N : ℕ}
    {p : MvPolynomial (Fin N) R} (q : MvPolynomial (Fin N) R)
    (h : MvPolynomial.aeval (fun i : Fin N ↦ MvPolynomial.esymm (Fin N) R (i + 1)) q = p) :
    evalSymmAtRoots f p =
      MvPolynomial.aeval (fun i : Fin N ↦ (-1) ^ (i.val + 1) * coeff (i.val + 1) f) q := by
  subst h
  unfold evalSymmAtRoots
  rw [← MvPolynomial.esymmAlgHom_apply]
  congr 1
  exact Function.leftInverse_invFun
    (f := fun q : MvPolynomial (Fin N) R ↦
      ((MvPolynomial.esymmAlgHom (Fin N) R N q : _) : MvPolynomial (Fin N) R))
    (fun a b h ↦ MvPolynomial.esymmAlgHom_fin_injective R le_rfl (Subtype.ext (by exact h))) q

/-- The coefficient of `t` in `(1 - a t)(1 - b t)` is `-(a + b)`.
Catalogue: ht-def-universal-polynomials-p-i-x-y-q-n-i-x-from-symmetric-functio. -/
theorem coeff_one_mul_one_sub {S : Type*} [CommRing S] (a b : S) :
    coeff 1 ((1 - C a * X) * (1 - C b * X) : S⟦X⟧) = -(a + b) := by
  have : ((1 - C a * X) * (1 - C b * X) : S⟦X⟧) = 1 - C (a + b) * X ^ 1 + C (a * b) * X ^ 2 := by
    simp only [map_add, map_mul]; ring
  rw [this, map_add, map_sub, coeff_one, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  simp

/-- `P_1(X; Y) = -X_1 Y_1`: the coefficient of `t` in `∏ (1 - ξ_i η_j t)` is `-e_1(ξ) e_1(η)`.
Catalogue: ht-def-universal-polynomials-p-i-x-y-q-n-i-x-from-symmetric-functio. -/
theorem lambdaMulPoly_one :
    lambdaMulPoly 1 = -(MvPolynomial.X (0, 1) * MvPolynomial.X (1, 1)) := by
  have h1 : Nat.toPNat' 1 = 1 := rfl
  rw [lambdaMulPoly, evalSymmAtRoots_eq _
    (MvPolynomial.C (MvPolynomial.X (1, 1)) * MvPolynomial.X 0 :
      MvPolynomial (Fin 1) (MvPolynomial (Fin 2 × ℕ+) ℤ))]
  · simp [h1]
    ring
  · simp [MvPolynomial.esymm_one, coeff_rescale, h1]
    ring

/-- `P_0 = 1`: the constant coefficient of `∏ (1 - ξ_i η_j t)` (the degenerate case).
Catalogue: ht-def-universal-polynomials-p-i-x-y-q-n-i-x-from-symmetric-functio. -/
theorem lambdaMulPoly_zero : lambdaMulPoly 0 = 1 := by
  rw [lambdaMulPoly,
    evalSymmAtRoots_eq _ (1 : MvPolynomial (Fin 0) (MvPolynomial (Fin 2 × ℕ+) ℤ))]
  · simp
  · simp

/-- `P_2(X; Y) = Y_2 (X_1^2 - 2 X_2) + Y_1^2 X_2`: with two roots `ξ_a`, the coefficient of `t^2`
in `g(ξ_1 t) g(ξ_2 t)` is `Y_2 (ξ_1^2 + ξ_2^2) + Y_1^2 ξ_1 ξ_2 = Y_2 (e_1^2 - 2 e_2) + Y_1^2 e_2`.
Catalogue: ht-def-universal-polynomials-p-i-x-y-q-n-i-x-from-symmetric-functio. -/
theorem lambdaMulPoly_two :
    lambdaMulPoly 2 = MvPolynomial.X (1, 2) *
        (MvPolynomial.X (0, 1) ^ 2 - 2 * MvPolynomial.X (0, 2)) +
      MvPolynomial.X (1, 1) ^ 2 * MvPolynomial.X (0, 2) := by
  have h1 : Nat.toPNat' 1 = 1 := rfl
  have h2 : Nat.toPNat' 2 = 2 := rfl
  have e1 : MvPolynomial.esymm (Fin 2) (MvPolynomial (Fin 2 × ℕ+) ℤ) 1 =
      MvPolynomial.X 0 + MvPolynomial.X 1 := by
    rw [MvPolynomial.esymm_one, Fin.sum_univ_two]
  have e2 : MvPolynomial.esymm (Fin 2) (MvPolynomial (Fin 2 × ℕ+) ℤ) 2 =
      MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [MvPolynomial.esymm, show Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) =
      {Finset.univ} by decide, Finset.sum_singleton, Fin.prod_univ_two]
  rw [lambdaMulPoly, evalSymmAtRoots_eq _
    (MvPolynomial.C (MvPolynomial.X (1, 2)) *
        (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 - MvPolynomial.X 1) +
      MvPolynomial.C (MvPolynomial.X (1, 1) ^ 2) * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) (MvPolynomial (Fin 2 × ℕ+) ℤ))]
  · simp [h1, h2]
    ring
  · rw [Fin.prod_univ_two, coeff_mul,
      show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [coeff_rescale, e1, e2, h1, h2]
    ring

/-- `Q_{n,i}` restated with the number `N = n i` of formal roots as a variable.
Catalogue: ht-def-universal-polynomials-p-i-x-y-q-n-i-x-from-symmetric-functio. -/
theorem lambdaFrobeniusPoly_eq (n : ℕ+) (i N : ℕ) (hN : (n : ℕ) * i = N) :
    lambdaFrobeniusPoly n i = evalSymmAtRoots
      (mk fun j ↦ if j = 0 then 1 else (MvPolynomial.X j.toPNat' : MvPolynomial ℕ+ ℤ))
      (coeff i (∏ a : Fin N,
        (1 - C (MvPolynomial.X a ^ (n : ℕ) : MvPolynomial (Fin N) (MvPolynomial ℕ+ ℤ)) * X))) := by
  subst hN
  rfl

/-- `Q_{1,1}(X) = X_1`: the coefficient of `t` in `∏ (1 - ξ_i t)` is `X_1` itself.
Catalogue: ht-def-universal-polynomials-p-i-x-y-q-n-i-x-from-symmetric-functio. -/
theorem lambdaFrobeniusPoly_one_one : lambdaFrobeniusPoly 1 1 = MvPolynomial.X 1 := by
  have h1 : Nat.toPNat' 1 = 1 := rfl
  rw [lambdaFrobeniusPoly_eq 1 1 1 rfl,
    evalSymmAtRoots_eq _ (-MvPolynomial.X 0 : MvPolynomial (Fin 1) (MvPolynomial ℕ+ ℤ))]
  · simp [h1]
  · simp [MvPolynomial.esymm_one, coeff_one]

/-- `Q_{2,1}(X) = 2 X_2 - X_1^2`: the coefficient of `t` in `∏ (1 - ξ_i^2 t)` is minus the second
power sum `-(ξ_1^2 + ξ_2^2) = 2 e_2 - e_1^2`.
Catalogue: ht-def-universal-polynomials-p-i-x-y-q-n-i-x-from-symmetric-functio. -/
theorem lambdaFrobeniusPoly_two_one :
    lambdaFrobeniusPoly 2 1 = 2 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 := by
  have h1 : Nat.toPNat' 1 = 1 := rfl
  have h2 : Nat.toPNat' 2 = 2 := rfl
  have e1 : MvPolynomial.esymm (Fin 2) (MvPolynomial ℕ+ ℤ) 1 =
      MvPolynomial.X 0 + MvPolynomial.X 1 := by
    rw [MvPolynomial.esymm_one, Fin.sum_univ_two]
  have e2 : MvPolynomial.esymm (Fin 2) (MvPolynomial ℕ+ ℤ) 2 =
      MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [MvPolynomial.esymm, show Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) =
      {Finset.univ} by decide, Finset.sum_singleton, Fin.prod_univ_two]
  rw [lambdaFrobeniusPoly_eq 2 1 2 rfl, evalSymmAtRoots_eq _
    (MvPolynomial.X 1 + MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 :
      MvPolynomial (Fin 2) (MvPolynomial ℕ+ ℤ))]
  · simp [h1, h2]
    ring
  · rw [Fin.prod_univ_two, coeff_one_mul_one_sub]
    simp [e1, e2]
    ring

variable {A : Type*} [CommRing A]

/-- The `t`-coefficient of `f ∗ g` is `-a_1 b_1` (one formal root).
Catalogue: ht-def-group-of-principal-units-power-series. -/
theorem coeff_one_lambdaMul (f g : Lambda A) :
    coeff 1 ((lambdaMul f g : A⟦X⟧ˣ) : A⟦X⟧) =
      -(coeff 1 ((f : A⟦X⟧ˣ) : A⟦X⟧) * coeff 1 ((g : A⟦X⟧ˣ) : A⟦X⟧)) := by
  rw [lambdaMul, coeff_lambdaMk, if_neg one_ne_zero, evalSymmAtRoots_eq _
    (MvPolynomial.C (coeff 1 ((g : A⟦X⟧ˣ) : A⟦X⟧)) * MvPolynomial.X 0 : MvPolynomial (Fin 1) A)]
  · simp
    ring
  · simp [MvPolynomial.esymm_one, coeff_rescale]
    ring

/-- `(1 - a t) ∗ (1 - b t)` has `t`-coefficient `-ab` (it is `1 - ab t`), not `-(a + b)`.
Catalogue: ht-def-group-of-principal-units-power-series. -/
theorem coeff_one_lambdaLinear_mul (a b : A) :
    coeff 1 (((lambdaLinear A a * lambdaLinear A b : Lambda A) : A⟦X⟧ˣ) : A⟦X⟧) = -(a * b) := by
  rw [show lambdaLinear A a * lambdaLinear A b = lambdaMul _ _ from rfl, coeff_one_lambdaMul]
  simp [lambdaLinear]

/-- `1 - t` is a unit for `∗` at the first coefficient: `1 ∗ f` and `f` share their
`t`-coefficient.
Catalogue: ht-def-group-of-principal-units-power-series. -/
theorem coeff_one_one_mul (f : Lambda A) :
    coeff 1 ((((1 : Lambda A) * f : Lambda A) : A⟦X⟧ˣ) : A⟦X⟧) =
      coeff 1 ((f : A⟦X⟧ˣ) : A⟦X⟧) := by
  rw [show (1 : Lambda A) * f = lambdaMul _ _ from rfl, coeff_one_lambdaMul]
  simp [show (1 : Lambda A) = lambdaLinear A 1 from rfl, lambdaLinear]

/-- The ghost maps of `1 - a t`: `s_n(1 - a t) = a^n`.
Catalogue: ht-def-group-of-principal-units-power-series. -/
theorem lambdaGhost_lambdaLinear (n : ℕ+) (a : A) :
    lambdaGhost n (lambdaLinear A a) = a ^ (n : ℕ) := by
  have hval : ((lambdaLinear A a : A⟦X⟧ˣ) : A⟦X⟧) = 1 - C a * X := by
    ext m
    rcases m with _ | _ | m <;> simp [lambdaLinear, coeff_one]
  have hinv : (((lambdaLinear A a : A⟦X⟧ˣ)⁻¹ : A⟦X⟧ˣ) : A⟦X⟧) = mk fun m ↦ a ^ m := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hval]
    ext m
    rcases m with _ | m
    · simp
    · rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_mk,
        coeff_one]
      simp [pow_succ]
      ring
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero n.ne_zero
  have hs : -(X * d⁄dX A (1 - C a * X)) * (mk fun m ↦ a ^ m) = X * (C a * mk fun m ↦ a ^ m) := by
    simp only [map_sub, Derivation.leibniz, derivative_C, derivative_X, smul_eq_mul,
      Derivation.map_one_eq_zero]
    ring
  rw [lambdaGhost, hval, hinv, hs, hk, coeff_succ_X_mul, coeff_C_mul, coeff_mk, pow_succ']

/-- The ghost maps vanish on the zero `1` of `Λ(A)`.
Catalogue: ht-def-group-of-principal-units-power-series. -/
theorem lambdaGhost_zero (n : ℕ+) : lambdaGhost n (0 : Lambda A) = 0 := by
  show coeff n (-(X * d⁄dX A ((1 : A⟦X⟧ˣ) : A⟦X⟧)) * ((1⁻¹ : A⟦X⟧ˣ) : A⟦X⟧)) = 0
  simp

/-- `f'_1` fixes the `t`-coefficient: `Q_{1,1}(a) = a_1`.
Catalogue: ht-def-frobenius-operator-on-witt-vectors-lambda-rings. -/
theorem coeff_one_lambdaFrobenius_one (f : Lambda A) :
    coeff 1 ((lambdaFrobenius 1 f : A⟦X⟧ˣ) : A⟦X⟧) = coeff 1 ((f : A⟦X⟧ˣ) : A⟦X⟧) := by
  rw [lambdaFrobenius, coeff_lambdaMk, if_neg one_ne_zero, lambdaFrobeniusPoly_one_one]
  simp

/-- `f'_2(1 + a_1 t + a_2 t^2 + ⋯)` has `t`-coefficient `2 a_2 - a_1^2`
(so `f'_2(1 - a t) = 1 - a^2 t + ⋯`),
unlike the Verschiebung `f(t) ↦ f(t^2)`.
Catalogue: ht-def-frobenius-operator-on-witt-vectors-lambda-rings. -/
theorem coeff_one_lambdaFrobenius_two (f : Lambda A) :
    coeff 1 ((lambdaFrobenius 2 f : A⟦X⟧ˣ) : A⟦X⟧) =
      2 * coeff 2 ((f : A⟦X⟧ˣ) : A⟦X⟧) - coeff 1 ((f : A⟦X⟧ˣ) : A⟦X⟧) ^ 2 := by
  rw [lambdaFrobenius, coeff_lambdaMk, if_neg one_ne_zero, lambdaFrobeniusPoly_two_one]
  simp

end PowerSeries

namespace BigWittVector

variable {A : Type*} [CommRing A]

/-- `E_A(0) = 1`, the zero of `Λ(A)`.
Catalogue: ht-con-the-exponential-map-e-a-w-a-lambda-a. -/
theorem exponential_zero :
    ((exponential (0 : BigWittVector A) : A⟦X⟧ˣ) : A⟦X⟧) = 1 := by
  have h0 (i : ℕ+) : (0 : BigWittVector A).coeff i = 0 := rfl
  ext n
  rcases n with _ | n <;> simp [exponential, h0, coeff_one]

/-- `E_A` of the vector with `a_k = 1` and all other `a_i = 0` is `1 - t^k` (for `k = 1`: the unit
`(1, 0, 0, …)` of `W(A)` goes to the unit `1 - t` of `Λ(A)`).
Catalogue: ht-con-the-exponential-map-e-a-w-a-lambda-a. -/
theorem exponential_single (k : ℕ+) :
    ((exponential (⟨fun i ↦ if i = k then 1 else 0⟩ : BigWittVector A) : A⟦X⟧ˣ) : A⟦X⟧) =
      1 - X ^ (k : ℕ) := by
  have hfac (i : ℕ) : (1 - C (if i.succPNat = k then (1 : A) else 0) * X ^ (i + 1) : A⟦X⟧) =
      if i = (k : ℕ) - 1 then 1 - X ^ (k : ℕ) else 1 := by
    by_cases h : i = (k : ℕ) - 1
    · subst h
      have hi : ((k : ℕ) - 1).succPNat = k := PNat.eq (by simp [Nat.sub_add_cancel k.pos])
      simp [hi, Nat.sub_add_cancel k.pos]
    · have hi : i.succPNat ≠ k := fun e ↦ h (by rw [← e]; simp)
      simp [h, hi]
  ext n
  simp only [exponential, coeff_lambdaMk, hfac, Finset.prod_ite_eq', Finset.mem_range]
  have := k.pos
  split_ifs <;> simp_all [coeff_X_pow, coeff_one]
  omega

namespace CoordRing

/-- `Δ(c_1) = c_1 ⊗ 1 + 1 ⊗ c_1`, so `c_1` is primitive.
Catalogue: ht-def-group-of-principal-units-power-series. -/
theorem coproduct_c_one : coproduct (c 1) = c 1 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] c 1 := by
  have h1 : c 1 = MvPolynomial.X 1 := rfl
  rw [h1, coproduct, MvPolynomial.aeval_X,
    show Finset.antidiagonal ((1 : ℕ+) : ℕ) = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide), show c 0 = 1 from rfl, h1, add_comm]

/-- `Δ(c_2) = c_2 ⊗ 1 + c_1 ⊗ c_1 + 1 ⊗ c_2`: `c_2` is not primitive.
Catalogue: ht-def-group-of-principal-units-power-series. -/
theorem coproduct_c_two :
    coproduct (c 2) = c 2 ⊗ₜ[ℤ] 1 + c 1 ⊗ₜ[ℤ] c 1 + 1 ⊗ₜ[ℤ] c 2 := by
  have h2 : c 2 = MvPolynomial.X 2 := rfl
  rw [h2, coproduct, MvPolynomial.aeval_X,
    show Finset.antidiagonal ((2 : ℕ+) : ℕ) = {(0, 2), (1, 1), (2, 0)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show c 0 = 1 from rfl, h2]
  abel

/-- The counit classifies the zero `1 ∈ Λ(ℤ)`.
Catalogue: ht-def-group-of-principal-units-power-series. -/
theorem toLambda_augmentation :
    ((toLambda (augmentation : CoordRing →+* ℤ) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1 := by
  ext n
  rcases n with _ | n <;> simp [toLambda, c, augmentation, coeff_one]

/-- The ring map `c_m ↦ m` classifies `1 + t + 2 t^2 + 3 t^3 + ⋯`: `c_n` is the coefficient
of `t^n`.
Catalogue: ht-def-group-of-principal-units-power-series. -/
theorem coeff_toLambda_aeval (n : ℕ+) :
    PowerSeries.coeff n ((toLambda (R := ℤ) ((MvPolynomial.aeval fun m : ℕ+ ↦ ((m : ℕ) : ℤ) :
      CoordRing →ₐ[ℤ] ℤ) : CoordRing →+* ℤ) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = n := by
  simp [toLambda, c, PNat.coe_toPNat']

end CoordRing

end BigWittVector


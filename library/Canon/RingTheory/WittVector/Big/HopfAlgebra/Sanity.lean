import Canon.RingTheory.WittVector.Big.HopfAlgebra
import Canon.RingTheory.WittVector.Big.Lambda.Sanity

noncomputable section

open PowerSeries TensorProduct BigWittVector.CoordRing
open BigWittVector (CoordRing exponentialInvCoeff exponentialInv exponential homothety)

namespace WittHopfSanity

variable {A : Type*} [CommRing A]

/-- An element of `Λ(A)` has constant coefficient `1`. -/
theorem coeff_zero_lambda (f : Lambda A) : coeff 0 ((f : A⟦X⟧ˣ) : A⟦X⟧) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  exact (Additive.toMul f).2

/-- The recursion of `E_A⁻¹` with the product over `range n`. -/
theorem exponentialInvCoeff_eq (f : Lambda A) (n : ℕ) :
    exponentialInvCoeff f n = coeff n (∏ i ∈ Finset.range n,
      (1 - C (exponentialInvCoeff f i) * X ^ i)) - coeff n ((f : A⟦X⟧ˣ) : A⟦X⟧) := by
  rw [exponentialInvCoeff,
    Fin.prod_univ_eq_prod_range (fun i ↦ 1 - C (exponentialInvCoeff f i) * X ^ i) n]

/-- The auxiliary coordinate `a_0` of `E_A⁻¹ f` is `0`. -/
theorem exponentialInvCoeff_zero (f : Lambda A) : exponentialInvCoeff f 0 = 0 := by
  rw [exponentialInvCoeff_eq, Finset.prod_range_zero, coeff_zero_lambda, coeff_one, if_pos rfl,
    sub_self]

/-- `a_1 = -f_1`. -/
theorem exponentialInvCoeff_one (f : Lambda A) :
    exponentialInvCoeff f 1 = -coeff 1 ((f : A⟦X⟧ˣ) : A⟦X⟧) := by
  rw [exponentialInvCoeff_eq, Finset.prod_range_one, exponentialInvCoeff_zero]
  simp

/-- `a_2 = -f_2`. -/
theorem exponentialInvCoeff_two (f : Lambda A) :
    exponentialInvCoeff f 2 = -coeff 2 ((f : A⟦X⟧ˣ) : A⟦X⟧) := by
  rw [exponentialInvCoeff_eq, Finset.prod_range_succ, Finset.prod_range_one,
    exponentialInvCoeff_zero, exponentialInvCoeff_one]
  simp

/-- `a_3 = f_1 f_2 - f_3`. -/
theorem exponentialInvCoeff_three (f : Lambda A) :
    exponentialInvCoeff f 3 = coeff 1 ((f : A⟦X⟧ˣ) : A⟦X⟧) * coeff 2 ((f : A⟦X⟧ˣ) : A⟦X⟧) -
      coeff 3 ((f : A⟦X⟧ˣ) : A⟦X⟧) := by
  rw [exponentialInvCoeff_eq, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one, exponentialInvCoeff_zero, exponentialInvCoeff_one,
    exponentialInvCoeff_two]
  generalize coeff 1 ((f : A⟦X⟧ˣ) : A⟦X⟧) = x
  generalize coeff 2 ((f : A⟦X⟧ˣ) : A⟦X⟧) = y
  rw [show ((1 - C 0 * X ^ 0) * (1 - C (-x) * X ^ 1) * (1 - C (-y) * X ^ 2) : A⟦X⟧) =
      1 + C x * X ^ 1 + C y * X ^ 2 + C (x * y) * X ^ 3 by
    simp only [map_neg, map_zero, map_mul]; ring]
  simp only [map_add, coeff_one, coeff_C_mul_X_pow]
  simp

/-- The coefficients of the tautological series `1 + c_1 t + c_2 t^2 + ⋯`. -/
theorem coeff_toLambda_id (n : ℕ) (hn : n ≠ 0) :
    coeff n ((toLambda (RingHom.id CoordRing) : CoordRing⟦X⟧ˣ) : CoordRing⟦X⟧) = c n := by
  simp [toLambda, hn]

/-- The first Witt component is `a_1 = -c_1` (`1 + c_1 t + ⋯ = (1 - a_1 t) ⋯`).
Catalogue: ht-def-witt-component. -/
theorem wittComponent_one : wittComponent 1 = -c 1 := by
  show exponentialInvCoeff _ 1 = _
  rw [exponentialInvCoeff, Fin.prod_univ_one]
  simp [coeff_toLambda_id]

/-- The second Witt component is `a_2 = -c_2`.
Catalogue: ht-def-witt-component. -/
theorem wittComponent_two : wittComponent 2 = -c 2 := by
  show exponentialInvCoeff _ 2 = _
  rw [exponentialInvCoeff_two, coeff_toLambda_id 2 two_ne_zero]

/-- The third Witt component is `a_3 = c_1 c_2 - c_3`, not `-c_3`.
Catalogue: ht-def-witt-component. -/
theorem wittComponent_three : wittComponent 3 = c 1 * c 2 - c 3 := by
  show exponentialInvCoeff _ 3 = _
  rw [exponentialInvCoeff_three, coeff_toLambda_id 1 one_ne_zero,
    coeff_toLambda_id 2 two_ne_zero, coeff_toLambda_id 3 three_ne_zero]

/-- The universal factorisation: `E_A (E_A⁻¹ f) = f` coefficientwise, i.e.
`f(t) = ∏_{n ≥ 1} (1 - a_n t^n)` for the coordinates `a_n` of `E_A⁻¹ f`.
Catalogue: ht-def-witt-component. -/
theorem coeff_exponential_exponentialInv (f : Lambda A) (n : ℕ) :
    coeff n ((exponential (exponentialInv f) : A⟦X⟧ˣ) : A⟦X⟧) = coeff n ((f : A⟦X⟧ˣ) : A⟦X⟧) := by
  rcases n with _ | n
  · rw [coeff_zero_lambda, coeff_zero_lambda]
  have hQ (k : ℕ) : constantCoeff
      (∏ i ∈ Finset.range k, (1 - C (exponentialInvCoeff f i) * X ^ i) : A⟦X⟧) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rcases i with _ | i
    · simp [exponentialInvCoeff_zero]
    · simp
  have hshift : (∏ i ∈ Finset.range (n + 1),
      (1 - C ((exponentialInv f).coeff i.succPNat) * X ^ (i + 1)) : A⟦X⟧) =
      (∏ i ∈ Finset.range (n + 1), (1 - C (exponentialInvCoeff f i) * X ^ i)) *
        (1 - C (exponentialInvCoeff f (n + 1)) * X ^ (n + 1)) := by
    rw [← Finset.prod_range_succ (fun i ↦ 1 - C (exponentialInvCoeff f i) * X ^ i) (n + 1),
      Finset.prod_range_succ' (fun i ↦ 1 - C (exponentialInvCoeff f i) * X ^ i) (n + 1),
      exponentialInvCoeff_zero, map_zero, zero_mul, sub_zero, mul_one]
    rfl
  rw [exponential, coeff_lambdaMk, if_neg (Nat.add_one_ne_zero n), hshift, mul_sub, mul_one,
    map_sub, mul_left_comm, coeff_C_mul, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, hQ, mul_one, exponentialInvCoeff_eq f (n + 1),
    sub_sub_cancel]

/-- The inverse of the tautological series has constant coefficient `1`. -/
theorem inv_toLambda_coeff_zero :
    coeff 0 ((((toLambda (RingHom.id CoordRing) : CoordRing⟦X⟧ˣ)⁻¹ : CoordRing⟦X⟧ˣ) :
      CoordRing⟦X⟧)) = 1 := by
  have h := congrArg constantCoeff (toLambda (RingHom.id CoordRing) : CoordRing⟦X⟧ˣ).mul_inv
  rw [map_mul, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_zero_lambda, one_mul] at h
  rwa [coeff_zero_eq_constantCoeff_apply]

/-- The inverse of the tautological series is `1 - c_1 t + ⋯`. -/
theorem inv_toLambda_coeff_one :
    coeff 1 ((((toLambda (RingHom.id CoordRing) : CoordRing⟦X⟧ˣ)⁻¹ : CoordRing⟦X⟧ˣ) :
      CoordRing⟦X⟧)) = -c 1 := by
  have h := congrArg (coeff 1) (toLambda (RingHom.id CoordRing) : CoordRing⟦X⟧ˣ).mul_inv
  rw [coeff_mul, coeff_one, if_neg one_ne_zero, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h
  dsimp only at h
  rw [coeff_zero_lambda, inv_toLambda_coeff_zero, coeff_toLambda_id 1 one_ne_zero, one_mul,
    mul_one] at h
  linear_combination h

/-- The first ghost component is `w_1 = c_1` (Hopkins–Lurie's sign `t f'/f`, not `-t f'/f`).
Catalogue: ht-def-ghost-components-ghost-map. -/
theorem ghostComponent_one : ghostComponent 1 = c 1 := by
  rw [ghostComponent, lambdaGhost, PNat.one_coe, neg_mul, map_neg, neg_neg, mul_assoc,
    coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, map_mul,
    ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_derivative,
    inv_toLambda_coeff_zero]
  simp [coeff_toLambda_id]

/-- The second ghost component is `w_2 = 2 c_2 - c_1^2` (the power sum `-p_2` in the roots).
Catalogue: ht-def-ghost-components-ghost-map. -/
theorem ghostComponent_two : ghostComponent 2 = 2 * c 2 - c 1 ^ 2 := by
  rw [ghostComponent, lambdaGhost, PNat.val_ofNat, neg_mul, map_neg, neg_neg, mul_assoc,
    coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  dsimp only
  rw [coeff_derivative, coeff_derivative, inv_toLambda_coeff_zero, inv_toLambda_coeff_one]
  simp [coeff_toLambda_id]
  ring

/-- In degree 2, `w_2` is primitive, `Δ(w_2) = w_2 ⊗ 1 + 1 ⊗ w_2`.
Catalogue: ht-def-ghost-components-ghost-map. -/
theorem coproduct_ghostComponent_two :
    coproduct (ghostComponent 2) =
      ghostComponent 2 ⊗ₜ[ℤ] (1 : CoordRing) + (1 : CoordRing) ⊗ₜ[ℤ] ghostComponent 2 := by
  have hc0 : c 0 = 1 := by simp [c]
  have hΔ (k : ℕ) (hk : 0 < k) :
      coproduct (c k) = ∑ p ∈ Finset.antidiagonal k, c p.1 ⊗ₜ[ℤ] c p.2 := by
    simp only [coproduct, c, hk.ne', ↓reduceIte, MvPolynomial.aeval_X, Nat.toPNat'_coe, hk]
  have h1 : coproduct (c 1) = c 1 ⊗ₜ[ℤ] (1 : CoordRing) + (1 : CoordRing) ⊗ₜ[ℤ] c 1 := by
    rw [hΔ 1 one_pos]
    simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, zero_add, hc0]
    abel
  have h2 : coproduct (c 2) = c 2 ⊗ₜ[ℤ] (1 : CoordRing) + c 1 ⊗ₜ[ℤ] c 1 +
      (1 : CoordRing) ⊗ₜ[ℤ] c 2 := by
    rw [hΔ 2 two_pos]
    simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, zero_add, hc0]
    abel
  have eL (x : CoordRing) :
      x ⊗ₜ[ℤ] (1 : CoordRing) = Algebra.TensorProduct.includeLeft (S := ℤ) x := rfl
  have eR (x : CoordRing) :
      (1 : CoordRing) ⊗ₜ[ℤ] x = Algebra.TensorProduct.includeRight (R := ℤ) (A := CoordRing) x :=
    rfl
  have e11 : c 1 ⊗ₜ[ℤ] c 1 = (c 1 ⊗ₜ[ℤ] (1 : CoordRing)) * ((1 : CoordRing) ⊗ₜ[ℤ] c 1) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [ghostComponent_two, map_sub, map_mul, map_pow, map_ofNat, h1, h2, e11]
  simp only [eL, eR, map_sub, map_mul, map_pow, map_ofNat]
  ring

/-- Degenerate case: for `S = ∅`, `Wt_∅ = ℤ` (the bottom subalgebra).
Catalogue: ht-def-truncated-witt-vectors-2. -/
theorem truncated_empty : truncated ∅ = ⊥ := by
  rw [truncated, Set.image_empty, Algebra.adjoin_empty]

/-- `c_2 ∈ Wt_{1,2}`, since `c_2 = -a_2`.
Catalogue: ht-def-truncated-witt-vectors-2. -/
theorem c_two_mem_truncated : c 2 ∈ truncated ({1, 2} : Set ℕ+) := by
  have h : wittComponent 2 ∈ Algebra.adjoin ℤ (wittComponent '' ({1, 2} : Set ℕ+)) :=
    Algebra.subset_adjoin ⟨2, by simp, rfl⟩
  have h' := neg_mem h
  rwa [wittComponent_two, neg_neg] at h'

/-- Non-instance: `Wt_{1,3} = ℤ[a_1, a_3]` is generated by Witt components, not coordinates:
`c_3 ∉ Wt_{1,3}` (two points of `Λ(ℤ)` agree on `a_1`, `a_3` but not on `c_3`).
Catalogue: ht-def-truncated-witt-vectors-2. -/
theorem c_three_not_mem_truncated : c 3 ∉ truncated ({1, 3} : Set ℕ+) := by
  intro h
  have hc (k : ℕ) (hk : 0 < k) (χ : ℕ+ → ℤ) : MvPolynomial.eval χ (c k) = χ k.toPNat' := by
    simp [c, hk.ne']
  have h1 : Nat.toPNat' 1 = 1 := rfl
  have h2 : Nat.toPNat' 2 ≠ 1 := by decide
  have h3 : Nat.toPNat' 3 ≠ 1 := by decide
  have hle : truncated ({1, 3} : Set ℕ+) ≤ AlgHom.equalizer
      (MvPolynomial.aeval fun n : ℕ+ ↦ if (n : ℕ) = 1 then (1 : ℤ) else 0)
      (MvPolynomial.aeval fun _ : ℕ+ ↦ (1 : ℤ)) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨n, hn, rfl⟩
    rw [SetLike.mem_coe, AlgHom.mem_equalizer]
    rcases hn with rfl | rfl
    · rw [wittComponent_one]
      simp [hc, h1]
    · rw [wittComponent_three]
      simp [hc, h1, h2, h3]
  have hne := (AlgHom.mem_equalizer _ _ (c 3)).1 (hle h)
  simp [hc, h3] at hne

/-- `c_1 ∈ Wt_{p^∞}` for every `p` (`a_1 = -c_1` with `1 = p^0`).
Catalogue: ht-def-p-typical-witt-vectors. -/
theorem c_one_mem_pTypical (p : ℕ) : c 1 ∈ pTypical p := by
  have h : wittComponent 1 ∈
      Algebra.adjoin ℤ (wittComponent '' {n : ℕ+ | ∃ k, (n : ℕ) = p ^ k}) :=
    Algebra.subset_adjoin ⟨1, ⟨0, by simp⟩, rfl⟩
  have h' := neg_mem h
  rwa [wittComponent_one, neg_neg] at h'

/-- `c_2 ∈ Wt_{2^∞}` (`a_2 = -c_2` with `2 = 2^1`).
Catalogue: ht-def-p-typical-witt-vectors. -/
theorem c_two_mem_pTypical_two : c 2 ∈ pTypical 2 := by
  have h : wittComponent 2 ∈
      Algebra.adjoin ℤ (wittComponent '' {n : ℕ+ | ∃ k, (n : ℕ) = 2 ^ k}) :=
    Algebra.subset_adjoin ⟨2, ⟨1, by simp⟩, rfl⟩
  have h' := neg_mem h
  rwa [wittComponent_two, neg_neg] at h'

/-- Hopkins–Lurie's `V_n(w_m) = n w_{m/n}` in its first instance: `V_2(w_2) = 2 w_1`.
Catalogue: ht-def-verschiebung-operator. -/
theorem verschiebung_ghostComponent_two :
    verschiebung 2 (ghostComponent 2) = 2 * ghostComponent 1 := by
  have hv1 : verschiebung 2 (c 1) = 0 := by
    simp [verschiebung, c, Nat.toPNat'_coe]
  have hv2 : verschiebung 2 (c 2) = c 1 := by
    simp [verschiebung, c, Nat.toPNat'_coe]
  rw [ghostComponent_two, ghostComponent_one, map_sub, map_mul, map_pow, map_ofNat, hv1, hv2]
  ring

/-- Agreement of the two sources: on points `φ : Wt_Big → R`, Hopkins–Lurie's `V_n` induces
Hazewinkel's `v'_n : f(t) ↦ f(t^n)` on `Λ(R)`.
Catalogue: ht-def-verschiebung-operator. -/
theorem coeff_toLambda_comp_verschiebung {R : Type*} [CommRing R] (φ : CoordRing →+* R)
    (n : ℕ+) (m : ℕ) :
    coeff m ((toLambda (φ.comp (verschiebung n : CoordRing →+* CoordRing)) : R⟦X⟧ˣ) : R⟦X⟧) =
      coeff m ((lambdaVerschiebung n (toLambda φ) : R⟦X⟧ˣ) : R⟦X⟧) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [toLambda, lambdaVerschiebung]
  simp only [toLambda, lambdaVerschiebung, coeff_lambdaMk, hm.ne', ↓reduceIte,
    RingHom.comp_apply, RingHom.coe_coe]
  rw [show c m = MvPolynomial.X m.toPNat' by simp [c, hm.ne'], verschiebung,
    MvPolynomial.aeval_X, Nat.toPNat'_coe, if_pos hm]
  by_cases h : (n : ℕ) ∣ m
  · have h' : m / n ≠ 0 := by
      obtain ⟨k, hk⟩ := h
      rw [hk, Nat.mul_div_cancel_left k n.pos]
      rintro rfl
      rw [mul_zero] at hk
      omega
    simp [h, h']
  · simp [h]

/-- `[t^1] E_A(a) = -a_1`. -/
theorem coeff_exponential_one (a : BigWittVector A) :
    coeff 1 ((exponential a : A⟦X⟧ˣ) : A⟦X⟧) = -a.coeff 1 := by
  rw [exponential, coeff_lambdaMk, if_neg one_ne_zero, Finset.prod_range_one]
  change coeff 1 (1 - C (a.coeff 1) * X ^ (0 + 1)) = _
  simp

/-- `[t^2] E_A(a) = -a_2`. -/
theorem coeff_exponential_two (a : BigWittVector A) :
    coeff 2 ((exponential a : A⟦X⟧ˣ) : A⟦X⟧) = -a.coeff 2 := by
  rw [exponential, coeff_lambdaMk, if_neg two_ne_zero, Finset.prod_range_succ,
    Finset.prod_range_one]
  change coeff 2 ((1 - C (a.coeff 1) * X ^ (0 + 1)) * (1 - C (a.coeff 2) * X ^ (1 + 1))) = _
  rw [show ((1 - C (a.coeff 1) * X ^ (0 + 1)) * (1 - C (a.coeff 2) * X ^ (1 + 1)) : A⟦X⟧) =
      1 - C (a.coeff 1) * X ^ 1 - C (a.coeff 2) * X ^ 2 + C (a.coeff 1 * a.coeff 2) * X ^ 3 by
    rw [map_mul]; ring]
  simp only [map_add, map_sub, coeff_one, coeff_C_mul_X_pow]
  simp

/-- Hazewinkel's `V_2` on `W(A)` shifts coordinates: `(V_2 a)_1 = 0` and `(V_2 a)_2 = a_1`.
Catalogue: ht-def-verschiebung-operator. -/
theorem verschiebung_two_coeff (a : BigWittVector A) :
    (BigWittVector.verschiebung 2 a).coeff 1 = 0 ∧
      (BigWittVector.verschiebung 2 a).coeff 2 = a.coeff 1 := by
  refine ⟨?_, ?_⟩
  · show exponentialInvCoeff _ 1 = 0
    rw [exponentialInvCoeff_one, lambdaVerschiebung, coeff_lambdaMk]
    simp
  · show exponentialInvCoeff _ 2 = _
    rw [exponentialInvCoeff_two, lambdaVerschiebung, coeff_lambdaMk]
    simp [coeff_exponential_one]

/-- Hazewinkel's Frobenius `f_2` on `W(A)`: `(f_2 a)_1 = a_1^2 + 2 a_2`, the ghost component
`w_2(a)` (`w_1(f_n a) = w_n(a)`), not `a_2` or `a_1^2`.
Catalogue: ht-def-verschiebung-operator. -/
theorem frobenius_two_coeff_one (a : BigWittVector A) :
    (BigWittVector.frobenius 2 a).coeff 1 = a.coeff 1 ^ 2 + 2 * a.coeff 2 := by
  show exponentialInvCoeff _ 1 = _
  rw [exponentialInvCoeff_one, coeff_one_lambdaFrobenius_two, coeff_exponential_one,
    coeff_exponential_two]
  ring

/-- Hazewinkel's Frobenius `f_1` fixes the first coordinate: `(f_1 a)_1 = a_1`.
Catalogue: ht-def-verschiebung-operator. -/
theorem frobenius_one_coeff_one (a : BigWittVector A) :
    (BigWittVector.frobenius 1 a).coeff 1 = a.coeff 1 := by
  show exponentialInvCoeff _ 1 = _
  rw [exponentialInvCoeff_one, coeff_one_lambdaFrobenius_one, coeff_exponential_one, neg_neg]

/-- Hazewinkel's homothety on `W(A)` scales `a_m` by `r^m`: `((r) a)_2 = r^2 a_2`.
Catalogue: ht-def-verschiebung-operator. -/
theorem homothety_coeff_two (r : A) (a : BigWittVector A) :
    (homothety r a).coeff 2 = r ^ 2 * a.coeff 2 := by
  show exponentialInvCoeff _ 2 = _
  rw [exponentialInvCoeff_two, lambdaHomothety, coeff_lambdaMk, if_neg two_ne_zero, coeff_rescale,
    coeff_exponential_two]
  ring

end WittHopfSanity

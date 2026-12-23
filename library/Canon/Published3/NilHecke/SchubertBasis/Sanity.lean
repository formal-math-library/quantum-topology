/-
Tests of the Schubert polynomials and of the nilHecke algebra as matrices.
-/
import Canon.Published3.NilHecke.SchubertBasis
import Canon.Lemmas.NilHecke.OperatorDegree
import Canon.Lemmas.NilHecke.PDerivation
import Canon.Lemmas.NilHecke.Staircase

/-!
# Schubert polynomials and the nilHecke algebra as matrices, tested

The Schubert polynomials are determined by the one of the longest permutation and by their divided
differences.  They are homogeneous of degree the number of inversions; those of three letters are
computed.  The matrix of an element of the nilHecke algebra is that of its action on polynomials,
and every matrix over the symmetric polynomials comes from exactly one element.
-/

noncomputable section

open Equiv MvPolynomial

namespace Published3.SchubertBasisSanity

variable (R : Type*) [CommRing R] [IsDomain R] (n : ℕ)

/-- Exchanging the values of `w` at two neighbouring places lowers the length by one exactly when
they stand in decreasing order. -/
theorem coxeterLength_mul_swap (w : Perm (Fin (n + 1))) (j : Fin n) :
    Perm.coxeterLength n (w * (Perm.coxeterGen n j)⁻¹) +
      Perm.coxeterLength n (Perm.coxeterGen n j) = Perm.coxeterLength n w ↔
        w j.succ < w j.castSucc := by
  rw [Schubert.coxeterLength_coxeterGen, ← Schubert.coxeterLength_inv, mul_inv_rev, inv_inv,
    ← Schubert.coxeterLength_inv n w, Schubert.hLenInv n, Schubert.hLenInv n]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hc
    have hlt : (w⁻¹)⁻¹ j.castSucc < (w⁻¹)⁻¹ j.succ := by
      rw [inv_inv]
      exact lt_of_le_of_ne (not_lt.mp hc) (w.injective.ne (Fin.castSucc_lt_succ (i := j)).ne)
    have := Schubert.inversionCount_coxeterGen_mul_of_lt n j w⁻¹ hlt
    omega
  · exact Schubert.inversionCount_coxeterGen_mul_of_gt n j w⁻¹ (by rwa [inv_inv])

variable {n} in
/-- The Schubert polynomials are those of the library. -/
theorem schubertPolynomial_eq (w : Perm (Fin (n + 1))) :
    schubertPolynomial R w = MvPolynomial.schubertPolynomial R w :=
  congrFun (staircase_eq R n) w

/-- The Schubert polynomial of the longest permutation is the monomial `x₀ⁿ x₁ⁿ⁻¹ ⋯ x_{n-1}`. -/
theorem schubertPolynomial_revPerm : schubertPolynomial R (Fin.revPerm : Perm (Fin (n + 1))) =
    ∏ k : Fin (n + 1), X k ^ (n - (k : ℕ)) := by
  rw [schubertPolynomial_eq, Schubert.schubertPolynomial_eq_stair, (Schubert.hLongest n).1,
    inv_mul_cancel, Schubert.divDiffOfPerm_one, Module.End.one_apply, Schubert.stair]

/-- The divided difference of `𝔖_w` at `xⱼ` and `xⱼ₊₁` is `𝔖_{w sⱼ}` if `w (j + 1) < w j`, and it
vanishes otherwise. -/
theorem sub_rename_schubertPolynomial (w : Perm (Fin (n + 1))) (j : Fin n) :
    schubertPolynomial R w - rename (swap j.castSucc j.succ) (schubertPolynomial R w) =
      if w j.succ < w j.castSucc then
        (X j.castSucc - X j.succ) * schubertPolynomial R (w * swap j.castSucc j.succ) else 0 := by
  have h := (Schubert.leaves R n).trans (Perm.coxeterGen n j) w
  rw [Schubert.divDiffOfPerm_coxeterGen, if_congr (coxeterLength_mul_swap n w j) rfl rfl] at h
  rw [schubertPolynomial_eq, schubertPolynomial_eq, ← mul_divDiff_eq_sub_rename, h, mul_ite,
    mul_zero, Perm.coxeterGen, swap_inv]

/-- The Schubert polynomial of the identity is `1`. -/
theorem schubertPolynomial_one : schubertPolynomial R (1 : Perm (Fin (n + 1))) = 1 := by
  rw [schubertPolynomial_eq, Schubert.schubertPolynomial_eq_stair, inv_one, one_mul]
  exact (Schubert.leaves R n).top

variable {n} in
/-- The Schubert polynomials are the only polynomials with the value `x^δ` at the longest
permutation and with the divided differences `∂ⱼ 𝔖_w = 𝔖_{w sⱼ}` for `w (j + 1) < w j`. -/
theorem eq_schubertPolynomial (S : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) R)
    (h₀ : S Fin.revPerm = ∏ k : Fin (n + 1), X k ^ (n - (k : ℕ)))
    (h : ∀ (w : Perm (Fin (n + 1))) (j : Fin n), w j.succ < w j.castSucc →
      (X j.castSucc - X j.succ) * S (w * swap j.castSucc j.succ) =
        S w - rename (swap j.castSucc j.succ) (S w)) (w : Perm (Fin (n + 1))) :
    S w = schubertPolynomial R w := by
  induction hm : Perm.coxeterLength n (Perm.longestElement n) - Perm.coxeterLength n w
    using Nat.strong_induction_on generalizing w with
  | _ m ih =>
    subst hm
    rcases eq_or_ne w Fin.revPerm with rfl | hw
    · rw [h₀, schubertPolynomial_revPerm]
    obtain ⟨j, hj⟩ := Schubert.exists_descent n (w⁻¹ * Fin.revPerm) fun hc =>
      hw (inv_mul_eq_one.mp hc)
    rw [mul_inv_rev, inv_inv, Schubert.revPerm_inv, Perm.mul_apply, Perm.mul_apply,
      Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev] at hj
    set v := w * swap j.castSucc j.succ with hv
    have hvj : v j.succ < v j.castSucc := by
      rw [hv, Perm.mul_apply, Perm.mul_apply, swap_apply_left, swap_apply_right]
      exact hj
    have hvw : v * swap j.castSucc j.succ = w := by rw [hv, mul_swap_mul_self]
    have hlen := (coxeterLength_mul_swap n v j).mpr hvj
    rw [Perm.coxeterGen, swap_inv, hvw, ← Perm.coxeterGen,
      Schubert.coxeterLength_coxeterGen] at hlen
    have hle := Schubert.coxeterLength_le_longestElement n v
    have h1 := h v j hvj
    have h2 := sub_rename_schubertPolynomial R n v j
    rw [if_pos hvj] at h2
    rw [ih _ (by omega) v rfl, h2, hvw] at h1
    exact mul_left_cancel₀
      (sub_ne_zero.mpr ((X_injective (R := R)).ne (Fin.castSucc_lt_succ (i := j)).ne)) h1

variable {n} in
/-- The Schubert polynomial of `w` is homogeneous, and its degree is the number of inversions of
`w`. -/
theorem isHomogeneous_schubertPolynomial (w : Perm (Fin (n + 1))) :
    (schubertPolynomial R w).IsHomogeneous
      (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2 ∧ w p.2 < w p.1).card := by
  have key (v : Perm (Fin (n + 1))) : IsWeightedHomogeneous (fun _ : Fin (n + 1) => (1 : ℤ))
      (schubertPolynomial R v) ((∑ k : Fin (n + 1), ((n - (k : ℕ) : ℕ) : ℤ)) -
        Perm.coxeterLength n (v⁻¹ * Perm.longestElement n)) := by
    have h := divDiffOfPerm_isWeightedHomogeneous (R := R) 1 (v⁻¹ * Perm.longestElement n)
      (P := ∏ k : Fin (n + 1), X k ^ (n - (k : ℕ)))
      (e := ∑ k : Fin (n + 1), ((n - (k : ℕ) : ℕ) : ℤ))
      (IsWeightedHomogeneous.prod _ _ _ fun k _ => by
        simpa using (isWeightedHomogeneous_X R (fun _ : Fin (n + 1) => (1 : ℤ)) k).pow (n - k))
    rw [mul_one] at h
    rw [schubertPolynomial_eq]
    exact h
  have h1 : (∑ k : Fin (n + 1), ((n - (k : ℕ) : ℕ) : ℤ)) -
      Perm.coxeterLength n (1⁻¹ * Perm.longestElement n) = 0 :=
    ((key 1).inj_right (by rw [schubertPolynomial_one]; exact one_ne_zero)
      (by rw [schubertPolynomial_one]; exact isWeightedHomogeneous_one R _))
  have hlen := (Schubert.hLongest n).2 w
  have hw := key w
  rw [inv_one, one_mul] at h1
  have hdeg : (∑ k : Fin (n + 1), ((n - (k : ℕ) : ℕ) : ℤ)) -
      Perm.coxeterLength n (w⁻¹ * Perm.longestElement n) = Schubert.inversionCount n w := by
    rw [← Schubert.hLenInv n]
    omega
  rw [hdeg] at hw
  intro m hm
  have h := hw hm
  rw [Finsupp.weight_apply, Finsupp.sum] at h ⊢
  simp only [Pi.one_apply, smul_eq_mul, mul_one, nsmul_eq_mul] at h ⊢
  exact_mod_cast h

/-- The Schubert polynomials of the permutations of three letters. -/
theorem schubertPolynomial_three :
    schubertPolynomial R (finRotate 3) = X 0 * X 1 ∧
      schubertPolynomial R (finRotate 3)⁻¹ = X 0 ^ 2 ∧
      schubertPolynomial R (swap 0 1 : Perm (Fin 3)) = X 0 ∧
      schubertPolynomial R (swap 1 2 : Perm (Fin 3)) = X 0 + X 1 := by
  have h01 := sub_ne_zero.mpr ((X_injective (R := R)).ne (show (0 : Fin 3) ≠ 1 by decide))
  have h12 := sub_ne_zero.mpr ((X_injective (R := R)).ne (show (1 : Fin 3) ≠ 2 by decide))
  have h0 : schubertPolynomial R (Fin.revPerm : Perm (Fin 3)) = X 0 ^ 2 * X 1 := by
    rw [schubertPolynomial_revPerm, Fin.prod_univ_three]
    simp
  have step (w : Perm (Fin 3)) (j : Fin 2) (h : w j.succ < w j.castSucc) :=
    (if_pos h).symm.trans (sub_rename_schubertPolynomial R 2 w j).symm
  have ha : schubertPolynomial R (finRotate 3) = X 0 * X 1 := by
    have h := step Fin.revPerm 0 (by decide)
    rw [show Fin.revPerm * swap (Fin.castSucc (0 : Fin 2)) (Fin.succ 0) = finRotate 3 by decide,
      h0] at h
    refine mul_left_cancel₀ h01 (h.trans ?_)
    simp
    ring
  have hb : schubertPolynomial R (finRotate 3)⁻¹ = X 0 ^ 2 := by
    have h := step Fin.revPerm 1 (by decide)
    rw [show Fin.revPerm * swap (Fin.castSucc (1 : Fin 2)) (Fin.succ 1) = (finRotate 3)⁻¹ by decide,
      h0] at h
    refine mul_left_cancel₀ h12 (h.trans ?_)
    simp [swap_apply_of_ne_of_ne]
    ring
  refine ⟨ha, hb, ?_, ?_⟩
  · have h := step (finRotate 3) 1 (by decide)
    rw [show finRotate 3 * swap (Fin.castSucc (1 : Fin 2)) (Fin.succ 1) = swap 0 1 by decide,
      ha] at h
    refine mul_left_cancel₀ h12 (h.trans ?_)
    simp [swap_apply_of_ne_of_ne]
    ring
  · have h := step (finRotate 3)⁻¹ 0 (by decide)
    rw [show (finRotate 3)⁻¹ * swap (Fin.castSucc (0 : Fin 2)) (Fin.succ 0) = swap 1 2 by decide,
      hb] at h
    refine mul_left_cancel₀ h01 (h.trans ?_)
    simp
    ring

variable {n} in
/-- The exponent of `xₖ` in a Schubert polynomial is at most `n - k`. -/
theorem degreeOf_schubertPolynomial_le (w : Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    degreeOf k (schubertPolynomial R w) ≤ n - k := by
  rw [schubertPolynomial_eq]
  exact (mem_restrictSupport_staircase_iff n).mp (schubertPolynomial_mem_staircase n w) k

variable {n} in
/-- The vectors of the basis are the Schubert polynomials. -/
theorem schubertBasis_apply (w : Perm (Fin (n + 1))) :
    schubertBasis R n w = schubertPolynomial R w :=
  Module.Basis.mk_apply _ _ w

variable {n}

/-- The matrix of an element of the nilHecke algebra is that of its action on polynomials. -/
theorem toLin_nilHeckeMatrix (a : NilHeckeAlgebra R n) (P : MvPolynomial (Fin (n + 1)) R) :
    Matrix.toLin (schubertBasis R n) (schubertBasis R n) (nilHeckeMatrix R n a) P =
      NilHeckeAlgebra.polynomialRep R n a P :=
  LinearMap.congr_fun (Matrix.toLin_toMatrix _ _ (nilHeckeSymmetricAction R n a)) P

/-- The column of `w` in the matrix of `a` holds the coefficients of `a 𝔖_w` in the Schubert
basis. -/
theorem sum_nilHeckeMatrix_mul (a : NilHeckeAlgebra R n) (w : Perm (Fin (n + 1))) :
    ∑ v, (nilHeckeMatrix R n a v w : MvPolynomial (Fin (n + 1)) R) * schubertPolynomial R v =
      NilHeckeAlgebra.polynomialRep R n a (schubertPolynomial R w) := by
  rw [← toLin_nilHeckeMatrix, ← schubertBasis_apply, Matrix.toLin_self]
  exact Finset.sum_congr rfl fun v _ => by
    rw [schubertBasis_apply, Subalgebra.smul_def, smul_eq_mul]

/-- The nilHecke algebra is isomorphic to the algebra of all matrices of size `(n + 1)!` over the
symmetric polynomials. -/
theorem nilHeckeMatrix_bijective : Function.Bijective (nilHeckeMatrix R n) := by
  refine ⟨fun a b h => NilHeckeAlgebra.polynomialRep_injective R n (LinearMap.ext fun P => ?_),
    fun M => ?_⟩
  · rw [← toLin_nilHeckeMatrix, h, toLin_nilHeckeMatrix]
  · let Φ := Matrix.toLin (schubertBasis R n) (schubertBasis R n) M
    have h : Φ.restrictScalars R ∈ (NilHeckeAlgebra.polynomialRep R n).range := by
      rw [range_polynomialRep, mem_adjoin_operators_iff]
      exact fun s hs P => Φ.map_smul ⟨s, hs⟩ P
    obtain ⟨a, ha⟩ := h
    refine ⟨a, (Matrix.toLin (schubertBasis R n) (schubertBasis R n)).injective
      (LinearMap.ext fun P => (toLin_nilHeckeMatrix R a P).trans ?_)⟩
    exact LinearMap.congr_fun ha P

/-- The matrix of `∂ⱼ` has the entry `1` in the column of each `w` with `w (j + 1) < w j`, in the
row of `w sⱼ`, and no other entries. -/
theorem nilHeckeMatrix_u (j : Fin n) (v w : Perm (Fin (n + 1))) :
    nilHeckeMatrix R n (NilHeckeAlgebra.u R j) v w =
      if w j.succ < w j.castSucc ∧ v = w * swap j.castSucc j.succ then 1 else 0 := by
  have h : Matrix.toLin (schubertBasis R n) (schubertBasis R n)
      (nilHeckeMatrix R n (NilHeckeAlgebra.u R j)) (schubertBasis R n w) =
        if w j.succ < w j.castSucc then schubertBasis R n (w * swap j.castSucc j.succ) else 0 := by
    rw [toLin_nilHeckeMatrix, NilHeckeAlgebra.polynomialRep_u_eq_divDiff, schubertBasis_apply,
      schubertBasis_apply]
    refine mul_left_cancel₀
      (sub_ne_zero.mpr ((X_injective (R := R)).ne (Fin.castSucc_lt_succ (i := j)).ne)) ?_
    rw [mul_divDiff_eq_sub_rename, sub_rename_schubertPolynomial, mul_ite, mul_zero]
  have e := LinearMap.toMatrix_apply (schubertBasis R n) (schubertBasis R n) (Matrix.toLin
    (schubertBasis R n) (schubertBasis R n) (nilHeckeMatrix R n (NilHeckeAlgebra.u R j))) v w
  rw [LinearMap.toMatrix_toLin, h] at e
  rw [e, ite_and]
  split_ifs with h1 h2
  · rw [Module.Basis.repr_self, h2, Finsupp.single_eq_same]
  · rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne h2]
  · rw [map_zero, Finsupp.zero_apply]

/-- For two variables, where the basis is `𝔖_1 = 1` and `𝔖_s = x₀`, the matrix of `x₀` has the
columns `(0, 1)` and `(-x₀ x₁, x₀ + x₁)`. -/
theorem nilHeckeMatrix_x_two (v w : Perm (Fin 2)) :
    (nilHeckeMatrix R 1 (NilHeckeAlgebra.x R 0) v w : MvPolynomial (Fin 2) R) =
      if w = 1 then if v = 1 then 0 else 1 else if v = 1 then -(X 0 * X 1) else X 0 + X 1 := by
  have hperm : ∀ e : Perm (Fin 2), e = 1 ∨ e = swap 0 1 := by decide
  have hs : schubertPolynomial R (swap 0 1 : Perm (Fin 2)) = X 0 := by
    rw [show (swap 0 1 : Perm (Fin 2)) = Fin.revPerm by decide, schubertPolynomial_revPerm]
    simp
  let c₁ : symmetricSubalgebra (Fin 2) R := ⟨-(X 0 * X 1), fun e => by
    rcases hperm e with rfl | rfl <;> simp [mul_comm]⟩
  let c₂ : symmetricSubalgebra (Fin 2) R := ⟨X 0 + X 1, fun e => by
    rcases hperm e with rfl | rfl <;> simp [add_comm]⟩
  have e := LinearMap.toMatrix_apply (schubertBasis R 1) (schubertBasis R 1) (Matrix.toLin
    (schubertBasis R 1) (schubertBasis R 1) (nilHeckeMatrix R 1 (NilHeckeAlgebra.x R 0))) v w
  rw [LinearMap.toMatrix_toLin, toLin_nilHeckeMatrix, NilHeckeAlgebra.polynomialRep_x_apply] at e
  rcases hperm w with rfl | rfl
  · have h : X 0 * schubertBasis R 1 1 = schubertBasis R 1 (swap 0 1) := by
      rw [schubertBasis_apply, schubertBasis_apply, schubertPolynomial_one, hs, mul_one]
    rw [h, Module.Basis.repr_self] at e
    rcases hperm v with rfl | rfl <;> simp [e]
  · have h : X 0 * schubertBasis R 1 (swap 0 1) =
        c₁ • schubertBasis R 1 1 + c₂ • schubertBasis R 1 (swap 0 1) := by
      rw [schubertBasis_apply, schubertBasis_apply, schubertPolynomial_one, hs, Subalgebra.smul_def,
        Subalgebra.smul_def, smul_eq_mul, smul_eq_mul]
      ring
    rw [h, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self] at e
    rcases hperm v with rfl | rfl <;> simp [e, c₁, c₂]

end Published3.SchubertBasisSanity

end

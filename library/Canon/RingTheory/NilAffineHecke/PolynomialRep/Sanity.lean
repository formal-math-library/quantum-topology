/-
Tests for the polynomial representation of the nil affine Hecke algebra.
-/
import Canon.RingTheory.NilAffineHecke.PolynomialRep
import Canon.Lemmas.NilAffineHecke.Faithful
import Canon.RingTheory.NilHecke.PolynomialRepresentation

/-!
# Tests for `NilAffineHeckeRing.polynomialRep`

* The generators act as the source says: `X_i` multiplies by the variable `X_i`
  (`polynomialRep_X_apply`), every polynomial acts by multiplication
  (`polynomialRep_ofPoly_apply`), and the operator `∂_j` of `T_j` satisfies
  `(X_{j+1} - X_j) ∂_j P = P - s_j P` (`sub_mul_polynomialRep_T_apply`), which determines it
  (`polynomialRep_T_apply_eq_of_sub_mul_eq`).
* Values: `∂_j X_{j+1} = 1`, `∂_j X_j = -1`, `∂_j X_k = 0` for the other variables, `∂_j c = 0`
  for an integer `c`; in two variables `∂₀ (X₁²) = X₀ + X₁` and `∂₀ (X₀ X₁) = 0`; in three
  variables `∂₀ ∂₁ ∂₀ (X₁ X₂²) = 1`; the element `(X_j - X_{j+1}) T_j + 1` acts as the exchange
  `s_j` of the variables.
* The operators obey the twisted Leibniz rule, kill exactly the polynomials fixed by `s_j`, and
  satisfy the nil Hecke relations.
* The algebra: its defining relations; the rule `T_j P - s_j(P) T_j = P T_j - T_j s_j(P) =
  ∂_j(P)`; the generators `X_i` are pairwise distinct, no `T_j` is zero, the algebra is not
  commutative and has no homomorphism to a non-zero commutative ring.
* Structure, as in the source: the polynomial ring embeds (`ofPoly_injective_test`); the
  elements `T_w` do not depend on the reduced word and multiply by `T_j T_w = T_{s_j w}` or `0`;
  every element is `∑_w P_w T_w` for exactly one family of polynomials (`basis_test`), so
  multiplication is a bijection from the tensor product of the polynomial ring and the nil
  Hecke algebra; the representation is faithful (`faithful_test`); it is the module induced from
  the module on which every `T_j` is zero (`induced_test`, `polynomialRep_ofPoly_apply_one`).
* The algebra and its representation agree with the nilHecke ring `NilHeckeRing n` and
  `NilHeckeRing.polynomialRep n` through `X_i ↦ χ_i`, `T_j ↦ -u_j` (`exists_algEquiv_nilHeckeRing`).
-/

namespace NilAffineHeckeRing.PolynomialRepSanity

open MvPolynomial Garside.Perm

variable {n : ℕ}

/-! ### The action of the generators -/

/-- The generator `X_i` acts on a polynomial as multiplication by the variable `X_i`. -/
theorem polynomialRep_X_apply (i : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) ℤ) :
    polynomialRep n (X i) f = MvPolynomial.X i * f := by
  rw [polynomialRep_X, LinearMap.mulLeft_apply]

/-- The generator `X_i` sends the polynomial `1` to the variable `X_i`. -/
theorem polynomialRep_X_one :
    ∀ (n : ℕ) (i : Fin (n + 1)), polynomialRep n (X i) 1 = MvPolynomial.X i := fun n i => by
  rw [polynomialRep_X_apply, mul_one]

/-- A polynomial, as an element of the nil affine Hecke algebra, acts by multiplication. -/
theorem polynomialRep_ofPoly_apply (p f : MvPolynomial (Fin (n + 1)) ℤ) :
    polynomialRep n (ofPoly p) f = p * f := by
  rw [polynomialRep_ofPoly, LinearMap.mulLeft_apply]

/-- The operator `∂_j` by which `T_j` acts satisfies `(X_{j+1} - X_j) ∂_j P = P - s_j P`, where
`s_j P` is `P` with the variables `X_j` and `X_{j+1}` exchanged. -/
theorem sub_mul_polynomialRep_T_apply (j : Fin n) (f : MvPolynomial (Fin (n + 1)) ℤ) :
    (MvPolynomial.X j.succ - MvPolynomial.X j.castSucc) * polynomialRep n (T j) f =
      f - rename (Equiv.swap j.castSucc j.succ) f := by
  rw [polynomialRep_T, Equiv.swap_comm]
  exact Soergel.demazure_spec _ _ f

/-- The quotient `(P - s_j P) / (X_{j+1} - X_j)` is unique: a polynomial `g` with
`(X_{j+1} - X_j) g = P - s_j P` is the value of `T_j` at `P`. -/
theorem polynomialRep_T_apply_eq_of_sub_mul_eq (j : Fin n) {f g : MvPolynomial (Fin (n + 1)) ℤ}
    (h : (MvPolynomial.X j.succ - MvPolynomial.X j.castSucc) * g =
      f - rename (Equiv.swap j.castSucc j.succ) f) :
    polynomialRep n (T j) f = g := by
  rw [polynomialRep_T]
  exact Soergel.demazure_eq_of_mul_eq Fin.castSucc_lt_succ.ne' (by rw [Equiv.swap_comm]; exact h)

/-! ### Values -/

/-- `∂_j X_{j+1} = 1`. -/
theorem polynomialRep_T_X_succ :
    ∀ (n : ℕ) (j : Fin n), polynomialRep n (T j) (MvPolynomial.X j.succ) = 1 := fun n j =>
  polynomialRep_T_apply_eq_of_sub_mul_eq j (by simp)

/-- `∂_j X_j = -1`. -/
theorem polynomialRep_T_X_castSucc :
    ∀ (n : ℕ) (j : Fin n), polynomialRep n (T j) (MvPolynomial.X j.castSucc) = -1 := fun n j =>
  polynomialRep_T_apply_eq_of_sub_mul_eq j (by simp)

/-- `∂_j X_k = 0` for `k` other than `j` and `j + 1`. -/
theorem polynomialRep_T_X_of_ne (j : Fin n) {k : Fin (n + 1)} (h₁ : k ≠ j.castSucc)
    (h₂ : k ≠ j.succ) : polynomialRep n (T j) (MvPolynomial.X k) = 0 :=
  polynomialRep_T_apply_eq_of_sub_mul_eq j (by simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂])

/-- `∂_j c = 0` for an integer `c`. -/
theorem polynomialRep_T_C (j : Fin n) (c : ℤ) : polynomialRep n (T j) (C c) = 0 :=
  polynomialRep_T_apply_eq_of_sub_mul_eq j (by simp)

/-- In two variables, `∂₀ (X₁²) = X₀ + X₁`. -/
theorem polynomialRep_T_X_one_sq :
    polynomialRep 1 (T 0) (MvPolynomial.X 1 ^ 2) = MvPolynomial.X 0 + MvPolynomial.X 1 :=
  polynomialRep_T_apply_eq_of_sub_mul_eq 0 (by
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, map_pow, rename_X, Equiv.swap_apply_right]
    ring)

/-- In two variables, `∂₀ (X₀ X₁) = 0`: the operator kills symmetric polynomials. -/
theorem polynomialRep_T_X_zero_mul_X_one :
    polynomialRep 1 (T 0) (MvPolynomial.X 0 * MvPolynomial.X 1) = 0 :=
  polynomialRep_T_apply_eq_of_sub_mul_eq 0 (by
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, map_mul, rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    ring)

/-- In three variables, `∂₀ ∂₁ ∂₀ (X₁ X₂²) = 1`: the operator of the longest permutation sends
the staircase monomial to `1`. -/
theorem polynomialRep_T_T_T_staircase :
    polynomialRep 2 (T 0 * T 1 * T 0) (MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2) = 1 := by
  have h0 : polynomialRep 2 (T 0) (MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2) =
      MvPolynomial.X 2 ^ 2 :=
    polynomialRep_T_apply_eq_of_sub_mul_eq 0 (by
      have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, map_mul, map_pow, rename_X,
        Equiv.swap_apply_right, h2]
      ring)
  have h1 : polynomialRep 2 (T 1) (MvPolynomial.X 2 ^ 2) =
      MvPolynomial.X 1 + MvPolynomial.X 2 :=
    polynomialRep_T_apply_eq_of_sub_mul_eq 1 (by
      have hs : (1 : Fin 2).succ = 2 := rfl
      have hc : (1 : Fin 2).castSucc = 1 := rfl
      simp only [hs, hc, map_pow, rename_X, Equiv.swap_apply_right]
      ring)
  have h2 : polynomialRep 2 (T 0) (MvPolynomial.X 1 + MvPolynomial.X 2) = 1 :=
    polynomialRep_T_apply_eq_of_sub_mul_eq 0 (by
      have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, map_add, rename_X,
        Equiv.swap_apply_right, h2]
      ring)
  rw [map_mul (polynomialRep 2), map_mul (polynomialRep 2), Module.End.mul_apply,
    Module.End.mul_apply, h0, h1, h2]

/-- The element `(X_j - X_{j+1}) T_j + 1` acts as the exchange `s_j` of the variables `X_j` and
`X_{j+1}`: the symmetric group sits inside the image of the nil affine Hecke algebra. -/
theorem polynomialRep_sub_mul_T_add_one_apply (j : Fin n) (f : MvPolynomial (Fin (n + 1)) ℤ) :
    polynomialRep n ((X j.castSucc - X j.succ) * T j + 1) f =
      rename (Equiv.swap j.castSucc j.succ) f := by
  have h := sub_mul_polynomialRep_T_apply j f
  simp only [map_add, map_mul, map_sub, map_one, polynomialRep_X, LinearMap.add_apply,
    Module.End.mul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply, Module.End.one_apply]
  linear_combination -h

/-! ### The divided difference operators -/

/-- The twisted Leibniz rule `∂_j (P Q) = ∂_j P · Q + s_j P · ∂_j Q`. -/
theorem polynomialRep_T_mul_apply (j : Fin n) (f g : MvPolynomial (Fin (n + 1)) ℤ) :
    polynomialRep n (T j) (f * g) = polynomialRep n (T j) f * g +
      rename (Equiv.swap j.castSucc j.succ) f * polynomialRep n (T j) g := by
  rw [polynomialRep_T, Equiv.swap_comm]
  exact Soergel.demazure_mul Fin.castSucc_lt_succ.ne' f g

/-- The operator `∂_j` kills exactly the polynomials fixed by the exchange of `X_j` and
`X_{j+1}`. -/
theorem polynomialRep_T_apply_eq_zero_iff (j : Fin n) (f : MvPolynomial (Fin (n + 1)) ℤ) :
    polynomialRep n (T j) f = 0 ↔ rename (Equiv.swap j.castSucc j.succ) f = f := by
  have h := sub_mul_polynomialRep_T_apply j f
  constructor
  · intro h0
    rw [h0, mul_zero] at h
    exact (sub_eq_zero.1 h.symm).symm
  · intro hf
    exact polynomialRep_T_apply_eq_of_sub_mul_eq j (by rw [hf]; ring)

/-- The values of `∂_j` are fixed by the exchange of `X_j` and `X_{j+1}`. -/
theorem rename_swap_polynomialRep_T_apply (j : Fin n) (f : MvPolynomial (Fin (n + 1)) ℤ) :
    rename (Equiv.swap j.castSucc j.succ) (polynomialRep n (T j) f) = polynomialRep n (T j) f := by
  rw [polynomialRep_T, Equiv.swap_comm]
  exact Soergel.rename_swap_demazure Fin.castSucc_lt_succ.ne' f

/-- `∂_j ∂_j = 0`. -/
theorem polynomialRep_T_T_apply (j : Fin n) (f : MvPolynomial (Fin (n + 1)) ℤ) :
    polynomialRep n (T j) (polynomialRep n (T j) f) = 0 :=
  (polynomialRep_T_apply_eq_zero_iff j _).2 (rename_swap_polynomialRep_T_apply j f)

/-! ### The nil affine Hecke algebra -/

/-- The generators `X_i` commute. -/
theorem X_comm_test (i k : Fin (n + 1)) : (X i * X k : NilAffineHeckeRing n) = X k * X i :=
  X_mul_X i k

/-- `T_j² = 0`. -/
theorem T_sq_test : ∀ (n : ℕ) (j : Fin n), (T j * T j : NilAffineHeckeRing n) = 0 :=
  fun _ j => T_mul_T j

/-- `T_j T_k = T_k T_j` when the indices differ by more than `1`. -/
theorem T_comm_test (j k : Fin n) (h : 1 < |((j : ℕ) : ℤ) - ((k : ℕ) : ℤ)|) :
    (T j * T k : NilAffineHeckeRing n) = T k * T j := by
  rcases lt_or_ge (j : ℕ) (k : ℕ) with hlt | hge
  · exact T_mul_T_of_lt j k (by rw [abs_sub_comm, abs_of_pos (by omega)] at h; omega)
  · exact (T_mul_T_of_lt k j (by rw [abs_of_nonneg (by omega)] at h; omega)).symm

/-- `T_j T_{j+1} T_j = T_{j+1} T_j T_{j+1}`. -/
theorem T_braid_test (j k : Fin n) (h : (k : ℕ) = j + 1) :
    (T j * T k * T j : NilAffineHeckeRing n) = T k * T j * T k :=
  T_braid j k h

/-- `T_j X_k = X_k T_j` when `k - j` is neither `0` nor `1`. -/
theorem T_X_comm_test (j : Fin n) (k : Fin (n + 1)) (h₁ : (k : ℕ) ≠ j) (h₂ : (k : ℕ) ≠ j + 1) :
    (T j * X k : NilAffineHeckeRing n) = X k * T j :=
  T_mul_X_of_ne j k (fun h => h₁ (by rw [h, Fin.val_castSucc]))
    (fun h => h₂ (by rw [h, Fin.val_succ]))

/-- `T_j X_{j+1} - X_j T_j = 1`. -/
theorem T_X_succ_test :
    ∀ (n : ℕ) (j : Fin n), (T j * X j.succ - X j.castSucc * T j : NilAffineHeckeRing n) = 1 :=
  fun _ j => T_mul_X_succ_sub j

/-- `T_j X_j - X_{j+1} T_j = -1`. -/
theorem T_X_castSucc_test :
    ∀ (n : ℕ) (j : Fin n), (T j * X j.castSucc - X j.succ * T j : NilAffineHeckeRing n) = -1 :=
  fun _ j => T_mul_X_castSucc_sub j

/-- The rule of the source for a polynomial `P`: `T_j P - s_j(P) T_j = ∂_j(P)` and
`P T_j - T_j s_j(P) = ∂_j(P)`, where `∂_j(P)` is the value of `T_j` at `P` in the polynomial
representation. -/
theorem T_mul_ofPoly_test (j : Fin n) (p : MvPolynomial (Fin (n + 1)) ℤ) :
    (T j * ofPoly p - ofPoly (rename (Equiv.swap j.castSucc j.succ) p) * T j :
        NilAffineHeckeRing n) = ofPoly (polynomialRep n (T j) p) ∧
      (ofPoly p * T j - T j * ofPoly (rename (Equiv.swap j.castSucc j.succ) p) :
        NilAffineHeckeRing n) = ofPoly (polynomialRep n (T j) p) := by
  have h1 := T_mul_ofPoly j p
  have h2 := T_mul_ofPoly j (rename (Equiv.swap j.castSucc j.succ) p)
  have h3 : demazure j (rename (Equiv.swap j.castSucc j.succ) p) = -demazure j p := by
    have := sub_mul_polynomialRep_T_apply j p
    rw [polynomialRep_T] at this
    refine Soergel.demazure_eq_of_mul_eq Fin.castSucc_lt_succ.ne' ?_
    rw [Equiv.swap_comm j.succ, Soergel.rename_swap_rename_swap]
    linear_combination -this
  rw [Equiv.swap_comm j.succ] at h1 h2
  rw [Soergel.rename_swap_rename_swap, h3, map_neg] at h2
  rw [polynomialRep_T]
  exact ⟨by rw [h1]; abel, by rw [h2]; abel⟩

/-- The generators `X_i` are pairwise distinct. -/
theorem X_injective_test : Function.Injective (X : Fin (n + 1) → NilAffineHeckeRing n) :=
  fun i k h => by
    have h' := congrArg (fun a => polynomialRep n a 1) h
    simp only [polynomialRep_X_one] at h'
    exact MvPolynomial.X_injective h'

/-- No generator `T_j` is zero. -/
theorem T_ne_zero (j : Fin n) : (T j : NilAffineHeckeRing n) ≠ 0 := fun h => by
  have h' := congrArg (fun a => polynomialRep n a (MvPolynomial.X j.succ)) h
  simp only [polynomialRep_T_X_succ, map_zero, LinearMap.zero_apply] at h'
  exact one_ne_zero h'

/-- The nil affine Hecke algebra is not commutative: `T_j X_{j+1} ≠ X_{j+1} T_j`. -/
theorem T_mul_X_succ_ne (j : Fin n) : (T j * X j.succ : NilAffineHeckeRing n) ≠ X j.succ * T j :=
  fun h => by
    have h' := congrArg (fun a => polynomialRep n a 1) h
    have hl : polynomialRep n (T j * X j.succ) 1 = 1 := by
      rw [map_mul (polynomialRep n), Module.End.mul_apply, polynomialRep_X_one,
        polynomialRep_T_X_succ]
    have hr : polynomialRep n (X j.succ * T j) 1 = 0 := by
      have h1 : polynomialRep n (T j) 1 = 0 := by simpa using polynomialRep_T_C j 1
      rw [map_mul (polynomialRep n), Module.End.mul_apply, h1, map_zero]
    exact one_ne_zero (hl.symm.trans (h'.trans hr))

/-- Something that is not a module over the nil affine Hecke algebra: there is no ring
homomorphism from `⁰H₂` to a non-zero commutative ring, because `T₀ (X₁ - X₀) = 1` would make the
nilpotent `T₀` invertible. -/
theorem isEmpty_ringHom_commRing (R : Type) [CommRing R] [Nontrivial R] :
    IsEmpty (NilAffineHeckeRing 1 →+* R) := by
  refine ⟨fun φ => ?_⟩
  have h1 := congrArg φ (T_X_succ_test 1 0)
  have h2 := congrArg φ (T_sq_test 1 0)
  simp only [map_sub, map_mul, map_one, map_zero] at h1 h2
  have h3 : (1 : R) = 0 := by
    calc (1 : R) = (φ (T 0) * φ (X (0 : Fin 1).succ) -
          φ (X (0 : Fin 1).castSucc) * φ (T 0)) ^ 2 := by rw [h1, one_pow]
      _ = φ (T 0) * φ (T 0) * (φ (X (0 : Fin 1).succ) - φ (X (0 : Fin 1).castSucc)) ^ 2 := by
        ring
      _ = 0 := by rw [h2, zero_mul]
  exact one_ne_zero h3

/-! ### Structure of the algebra and of the representation -/

/-- The polynomial ring is a subring of the nil affine Hecke algebra. -/
theorem ofPoly_injective_test : Function.Injective (ofPoly : _ → NilAffineHeckeRing n) :=
  ofPoly_injective

/-- The product of the `T_j` along a reduced word depends only on its permutation: the element
`T_w` is well defined. -/
theorem wordElement_eq_of_isReduced {u v : List (Fin n)} (hu : Garside.Perm.IsReduced u)
    (hv : Garside.Perm.IsReduced v) (h : wordPerm u = wordPerm v) :
    wordElement u = wordElement v := by
  rw [wordElement_eq_permElement hu, wordElement_eq_permElement hv, h]

/-- `T_j T_w = T_{s_j w}` when `s_j w` is longer than `w`, and `T_j T_w = 0` when it is
shorter. -/
theorem T_mul_permElement_test (j : Fin n) (w : Equiv.Perm (Fin (n + 1))) :
    (invCount (adjSwap j * w) = invCount w + 1 →
      T j * permElement w = permElement (adjSwap j * w)) ∧
    (invCount (adjSwap j * w) + 1 = invCount w → T j * permElement w = 0) := by
  rcases lt_trichotomy (w⁻¹ j.castSucc) (w⁻¹ j.succ) with h | h | h
  · have h1 := invCount_adjSwap_mul_of_lt h
    exact ⟨fun _ => T_mul_permElement_of_lt h, fun h2 => by omega⟩
  · simp [Fin.ext_iff] at h
  · have h1 := invCount_adjSwap_mul_of_gt h
    exact ⟨fun h2 => by omega, fun _ => T_mul_permElement_of_gt h⟩

/-- The element `T_w` of a simple transposition is the generator `T_j`. -/
theorem permElement_adjSwap (j : Fin n) : permElement (adjSwap j) = T j := by
  have h : Garside.Perm.IsReduced [j] := by
    have h1 := invCount_adjSwap_mul_of_lt (v := 1) (i := j)
      (by simp)
    rw [Garside.Perm.IsReduced, wordPerm_cons, wordPerm_nil, h1, invCount_one, List.length_cons,
      List.length_nil]
  have h2 := wordElement_eq_permElement h
  rw [wordPerm_cons, wordPerm_nil, mul_one, wordElement_cons, wordElement_nil, mul_one] at h2
  exact h2.symm

/-- **Basis theorem**: every element of the nil affine Hecke algebra is `∑_w P_w T_w` for exactly
one family of polynomials `P_w` indexed by the permutations `w`; that is, multiplication is a
bijection from the tensor product of the polynomial ring with the nil Hecke algebra, which is
free on the `T_w`. -/
theorem basis_test : ∀ h : NilAffineHeckeRing n,
    ∃! b : Equiv.Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) ℤ,
      ∑ w, ofPoly (b w) * permElement w = h := fun h =>
  bijective_polyPermSum.existsUnique h

/-- The elements `T_w` are linearly independent over the integers. -/
theorem permElement_linearIndependent :
    LinearIndependent ℤ (permElement : Equiv.Perm (Fin (n + 1)) → NilAffineHeckeRing n) := by
  refine Fintype.linearIndependent_iff.2 fun c hc w => ?_
  have h1 : polyPermSum (fun w => C (c w)) = (0 : NilAffineHeckeRing n) := by
    rw [polyPermSum_apply, ← hc]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, eq_intCast, zsmul_eq_mul]
  have h2 := bijective_polyPermSum.1 (h1.trans (map_zero _).symm)
  exact C_injective (Fin (n + 1)) ℤ (by simpa using congrFun h2 w)

/-- The polynomial representation is **faithful**. -/
theorem faithful_test : Function.Injective (polynomialRep n) :=
  polynomialRep_injective

/-- Every polynomial is the value at `1` of an element of the algebra, the polynomial itself. -/
theorem polynomialRep_ofPoly_apply_one (p : MvPolynomial (Fin (n + 1)) ℤ) :
    polynomialRep n (ofPoly p) 1 = p := by
  rw [polynomialRep_ofPoly_apply, mul_one]

/-- The polynomial representation is induced from the module of the nil Hecke algebra on which
every `T_j` is zero: the map `a ↦ a · 1` onto the polynomial ring has kernel the left ideal
generated by the `T_j`. -/
theorem induced_test (h : NilAffineHeckeRing n) :
    polynomialRep n h 1 = 0 ↔ h ∈ Ideal.span (Set.range (T : Fin n → NilAffineHeckeRing n)) :=
  polynomialRep_apply_one_eq_zero_iff h

/-- In rank one the algebra is the polynomial ring in one variable, with no `T_j`. -/
theorem polynomialRep_zero_bijective_ofPoly :
    Function.Bijective (ofPoly : MvPolynomial (Fin 1) ℤ → NilAffineHeckeRing 0) := by
  refine ⟨ofPoly_injective, fun h => ?_⟩
  obtain ⟨b, rfl⟩ := exists_eq_polyPermSum h
  have hsub : Subsingleton (Equiv.Perm (Fin (0 + 1))) :=
    (inferInstance : Subsingleton (Equiv.Perm (Fin 1)))
  refine ⟨b 1, ?_⟩
  rw [polyPermSum_apply, Fintype.sum_eq_single 1 fun w hw => absurd (Subsingleton.elim w 1) hw,
    permElement_one, mul_one]

/-! ### Agreement with the nilHecke ring -/

/-- The nil affine Hecke algebra and its polynomial representation agree with the nilHecke ring
`NilHeckeRing n` and `NilHeckeRing.polynomialRep n`, whose generators `u_j` act by the divided
differences with the opposite sign: there is an isomorphism of rings which sends `X_i` to `χ_i`
and `T_j` to `-u_j` and intertwines the two representations. -/
theorem exists_algEquiv_nilHeckeRing (n : ℕ) :
    ∃ e : NilAffineHeckeRing n ≃ₐ[ℤ] NilHeckeRing n,
      (∀ i : Fin (n + 1), e (X i) = NilHeckeRing.χ i) ∧
        (∀ j : Fin n, e (T j) = -NilHeckeRing.u j) ∧
          ∀ a : NilAffineHeckeRing n, NilHeckeRing.polynomialRep n (e a) = polynomialRep n a := by
  have rχχ : ∀ i k : Fin (n + 1),
      (NilHeckeRing.χ i * NilHeckeRing.χ k : NilHeckeRing n) =
        NilHeckeRing.χ k * NilHeckeRing.χ i := fun i k => by
    rw [NilHeckeRing.χ, NilHeckeRing.χ, ← map_mul, ← map_mul]
    exact RingQuot.mkAlgHom_rel ℤ (Or.inl ⟨i, k, rfl, rfl⟩)
  have ruu : ∀ j : Fin n, (NilHeckeRing.u j * NilHeckeRing.u j : NilHeckeRing n) = 0 :=
    fun j => by
      rw [NilHeckeRing.u, ← map_mul, ← map_zero (RingQuot.mkAlgHom ℤ (NilHeckeRing.Rel n))]
      exact RingQuot.mkAlgHom_rel ℤ (Or.inr (Or.inl ⟨j, rfl, rfl⟩))
  have rbraid : ∀ j k : Fin n, (k : ℕ) = j + 1 →
      (NilHeckeRing.u j * NilHeckeRing.u k * NilHeckeRing.u j : NilHeckeRing n) =
        NilHeckeRing.u k * NilHeckeRing.u j * NilHeckeRing.u k := fun j k h => by
    rw [NilHeckeRing.u, NilHeckeRing.u, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    exact RingQuot.mkAlgHom_rel ℤ (Or.inr (Or.inr (Or.inl ⟨j, k, h, rfl, rfl⟩)))
  have rcomm : ∀ j k : Fin n, (j : ℕ) + 1 < k →
      (NilHeckeRing.u j * NilHeckeRing.u k : NilHeckeRing n) =
        NilHeckeRing.u k * NilHeckeRing.u j := fun j k h => by
    rw [NilHeckeRing.u, NilHeckeRing.u, ← map_mul, ← map_mul]
    exact RingQuot.mkAlgHom_rel ℤ (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, k, h, rfl, rfl⟩))))
  have ruχ : ∀ (j : Fin n) (k : Fin (n + 1)), k ≠ j.castSucc → k ≠ j.succ →
      (NilHeckeRing.u j * NilHeckeRing.χ k : NilHeckeRing n) =
        NilHeckeRing.χ k * NilHeckeRing.u j := fun j k h₁ h₂ => by
    rw [NilHeckeRing.u, NilHeckeRing.χ, ← map_mul, ← map_mul]
    exact RingQuot.mkAlgHom_rel ℤ
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, k, h₁, h₂, rfl, rfl⟩)))))
  have ruχc : ∀ j : Fin n, (NilHeckeRing.u j * NilHeckeRing.χ j.castSucc : NilHeckeRing n) =
      1 + NilHeckeRing.χ j.succ * NilHeckeRing.u j := fun j => by
    rw [NilHeckeRing.u, NilHeckeRing.χ, NilHeckeRing.χ, ← map_mul, ← map_mul,
      ← map_one (RingQuot.mkAlgHom ℤ (NilHeckeRing.Rel n)), ← map_add]
    exact RingQuot.mkAlgHom_rel ℤ
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, rfl⟩))))))
  have rχu : ∀ j : Fin n, (NilHeckeRing.χ j.castSucc * NilHeckeRing.u j : NilHeckeRing n) =
      1 + NilHeckeRing.u j * NilHeckeRing.χ j.succ := fun j => by
    rw [NilHeckeRing.u, NilHeckeRing.χ, NilHeckeRing.χ, ← map_mul, ← map_mul,
      ← map_one (RingQuot.mkAlgHom ℤ (NilHeckeRing.Rel n)), ← map_add]
    exact RingQuot.mkAlgHom_rel ℤ
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl, rfl⟩))))))
  have hnn : ∀ a b : NilHeckeRing n, -a * -b = a * b := fun a b => neg_mul_neg a b
  have hnm : ∀ a b : NilHeckeRing n, -a * b = -(a * b) := fun a b => neg_mul a b
  have hmn : ∀ a b : NilHeckeRing n, a * -b = -(a * b) := fun a b => mul_neg a b
  have hnn' : ∀ a b : NilAffineHeckeRing n, -a * -b = a * b := fun a b => neg_mul_neg a b
  have hnm' : ∀ a b : NilAffineHeckeRing n, -a * b = -(a * b) := fun a b => neg_mul a b
  have hmn' : ∀ a b : NilAffineHeckeRing n, a * -b = -(a * b) := fun a b => mul_neg a b
  let v : Fin (n + 1) ⊕ Fin n → NilHeckeRing n :=
    Sum.elim NilHeckeRing.χ fun j => -NilHeckeRing.u j
  let v' : Fin (n + 1) ⊕ Fin n → NilAffineHeckeRing n := Sum.elim X fun j => -T j
  have h₁ : ∀ ⦃x y : FreeAlgebra ℤ (Fin (n + 1) ⊕ Fin n)⦄, Rel n x y →
      FreeAlgebra.lift ℤ v x = FreeAlgebra.lift ℤ v y := by
    rintro _ _ (⟨i, k, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, k, h, rfl, rfl⟩ | ⟨j, k, h, rfl, rfl⟩ |
      ⟨j, k, h, h', rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩)
    · simp only [symX, map_mul, FreeAlgebra.lift_ι_apply, v, Sum.elim_inl]
      exact rχχ i k
    · simp only [symT, map_mul, map_zero, FreeAlgebra.lift_ι_apply, v, Sum.elim_inr]
      rw [hnn]
      exact ruu j
    · simp only [symT, map_mul, FreeAlgebra.lift_ι_apply, v, Sum.elim_inr]
      rw [hnn, hnn]
      exact rcomm j k h
    · simp only [symT, map_mul, FreeAlgebra.lift_ι_apply, v, Sum.elim_inr]
      rw [hnn, hnn, hmn, hmn, rbraid j k h]
    · simp only [symT, symX, map_mul, FreeAlgebra.lift_ι_apply, v, Sum.elim_inr, Sum.elim_inl]
      rw [hnm, hmn, ruχ j k h h']
    · simp only [symT, symX, map_mul, map_sub, map_one, FreeAlgebra.lift_ι_apply, v,
        Sum.elim_inr, Sum.elim_inl]
      rw [hnm, hmn, rχu j]
      abel
    · simp only [symT, symX, map_mul, map_sub, map_neg, map_one, FreeAlgebra.lift_ι_apply, v,
        Sum.elim_inr, Sum.elim_inl]
      rw [hnm, hmn, ruχc j]
      abel
  have h₂ : ∀ ⦃x y : FreeAlgebra ℤ (Fin (n + 1) ⊕ Fin n)⦄, NilHeckeRing.Rel n x y →
      FreeAlgebra.lift ℤ v' x = FreeAlgebra.lift ℤ v' y := by
    rintro _ _ (⟨i, k, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, k, h, rfl, rfl⟩ | ⟨j, k, h, rfl, rfl⟩ |
      ⟨j, k, h, h', rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩)
    · simp only [NilHeckeRing.symχ, map_mul, FreeAlgebra.lift_ι_apply, v', Sum.elim_inl]
      exact X_mul_X i k
    · simp only [NilHeckeRing.symU, map_mul, map_zero, FreeAlgebra.lift_ι_apply, v',
        Sum.elim_inr]
      rw [hnn']
      exact T_mul_T j
    · simp only [NilHeckeRing.symU, map_mul, FreeAlgebra.lift_ι_apply, v', Sum.elim_inr]
      rw [hnn', hnn', hmn', hmn', T_braid j k h]
    · simp only [NilHeckeRing.symU, map_mul, FreeAlgebra.lift_ι_apply, v', Sum.elim_inr]
      rw [hnn', hnn']
      exact T_mul_T_of_lt j k h
    · simp only [NilHeckeRing.symU, NilHeckeRing.symχ, map_mul, FreeAlgebra.lift_ι_apply, v',
        Sum.elim_inr, Sum.elim_inl]
      rw [hnm', hmn', T_mul_X_of_ne j k h h']
    · simp only [NilHeckeRing.symU, NilHeckeRing.symχ, map_mul, map_add, map_one,
        FreeAlgebra.lift_ι_apply, v', Sum.elim_inr, Sum.elim_inl]
      have h3 := T_mul_X_castSucc_sub j
      rw [sub_eq_iff_eq_add] at h3
      rw [hnm', hmn', h3]
      abel
    · simp only [NilHeckeRing.symU, NilHeckeRing.symχ, map_mul, map_add, map_one,
        FreeAlgebra.lift_ι_apply, v', Sum.elim_inr, Sum.elim_inl]
      have h3 := T_mul_X_succ_sub j
      rw [sub_eq_iff_eq_add] at h3
      rw [hnm', hmn', h3]
      abel
  let f : NilAffineHeckeRing n →ₐ[ℤ] NilHeckeRing n :=
    RingQuot.liftAlgHom ℤ ⟨FreeAlgebra.lift ℤ v, h₁⟩
  let g : NilHeckeRing n →ₐ[ℤ] NilAffineHeckeRing n :=
    RingQuot.liftAlgHom ℤ ⟨FreeAlgebra.lift ℤ v', h₂⟩
  have hfX : ∀ i, f (X i) = NilHeckeRing.χ i := fun i => by
    simp only [f, X, RingQuot.liftAlgHom_mkAlgHom_apply, symX, FreeAlgebra.lift_ι_apply, v,
      Sum.elim_inl]
  have hfT : ∀ j, f (T j) = -NilHeckeRing.u j := fun j => by
    simp only [f, T, RingQuot.liftAlgHom_mkAlgHom_apply, symT, FreeAlgebra.lift_ι_apply, v,
      Sum.elim_inr]
  have hgχ : ∀ i, g (NilHeckeRing.χ i) = X i := fun i => by
    simp only [g, NilHeckeRing.χ, RingQuot.liftAlgHom_mkAlgHom_apply, NilHeckeRing.symχ,
      FreeAlgebra.lift_ι_apply, v', Sum.elim_inl]
  have hgu : ∀ j, g (NilHeckeRing.u j) = -T j := fun j => by
    simp only [g, NilHeckeRing.u, RingQuot.liftAlgHom_mkAlgHom_apply, NilHeckeRing.symU,
      FreeAlgebra.lift_ι_apply, v', Sum.elim_inr]
  have hfg : f.comp g = AlgHom.id ℤ _ := by
    refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun s => ?_))
    rcases s with i | j
    · change f (g (NilHeckeRing.χ i)) = NilHeckeRing.χ i
      rw [hgχ, hfX]
    · change f (g (NilHeckeRing.u j)) = NilHeckeRing.u j
      rw [hgu, map_neg, hfT, neg_neg]
  have hgf : g.comp f = AlgHom.id ℤ _ := by
    refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun s => ?_))
    rcases s with i | j
    · change g (f (X i)) = X i
      rw [hfX, hgχ]
    · change g (f (T j)) = T j
      rw [hfT, map_neg, hgu, neg_neg]
  have hrep : (NilHeckeRing.polynomialRep n).comp f = polynomialRep n := by
    refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun s => ?_))
    rcases s with i | j
    · change NilHeckeRing.polynomialRep n (f (X i)) = polynomialRep n (X i)
      rw [hfX, NilHeckeRing.polynomialRep_χ, polynomialRep_X]
    · change NilHeckeRing.polynomialRep n (f (T j)) = polynomialRep n (T j)
      rw [hfT, map_neg, NilHeckeRing.polynomialRep_u, polynomialRep_T]
      refine LinearMap.ext fun p => ?_
      rw [LinearMap.neg_apply, NilHeckeRing.dividedDifference, demazure]
      refine (Soergel.demazure_eq_of_mul_eq Fin.castSucc_lt_succ.ne' ?_).symm
      have h4 := Soergel.demazure_spec j.castSucc j.succ p
      rw [Equiv.swap_comm j.succ]
      linear_combination h4
  exact ⟨AlgEquiv.ofAlgHom f g hfg hgf, hfX, hfT, fun a => AlgHom.congr_fun hrep a⟩

end NilAffineHeckeRing.PolynomialRepSanity

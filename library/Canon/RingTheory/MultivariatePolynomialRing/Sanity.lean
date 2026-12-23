/-
Tests for the multivariate polynomial ring defined by recursion.
-/
import Canon.RingTheory.MultivariatePolynomialRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-!
# Tests for `multivariatePolynomialRing`

* The recursion: no indeterminate gives `R`, one gives `R[X]`, two give `R[X][Y]`.
* The coefficient map `C` and the indeterminates `X`, the last of which is the indeterminate of
  the last polynomial ring formed, and the isomorphism with Mathlib's `MvPolynomial (Fin n) R`
  that sends coefficients to coefficients and the `i`-th indeterminate to the `i`-th variable.
* Unique representation: every polynomial is a sum of monomials `X_1 ^ e_1 ⋯ X_n ^ e_n` with
  coefficients in `R`, for exactly one finitely supported family of coefficients.
* Properties: over an integral domain the ring is an integral domain; with at least one
  indeterminate it is not a field.
* Values: `𝔽₂[X_1, …, X_n]` has `2 ^ n` ring homomorphisms to `𝔽₂`; `𝔽₂[X_1]` is infinite.
-/

namespace MultivariatePolynomialRingSanity

universe u

variable (R : Type u) [CommRing R]

/-! ### The recursion -/

/-- With no indeterminate the ring is `R`. -/
theorem multivariatePolynomialRing_zero : multivariatePolynomialRing R 0 = CommRingCat.of R :=
  rfl

/-- The recursion: `R[X_1, …, X_{n + 1}]` is the polynomial ring over `R[X_1, …, X_n]`. -/
theorem multivariatePolynomialRing_succ (n : ℕ) :
    multivariatePolynomialRing R (n + 1) =
      CommRingCat.of (Polynomial (multivariatePolynomialRing R n)) :=
  rfl

/-- With one indeterminate the ring is the polynomial ring `R[X]`. -/
theorem multivariatePolynomialRing_one :
    multivariatePolynomialRing R 1 = CommRingCat.of (Polynomial R) :=
  rfl

/-- With two indeterminates the ring is `R[X][Y]`. -/
theorem multivariatePolynomialRing_two :
    multivariatePolynomialRing R 2 = CommRingCat.of (Polynomial (Polynomial R)) :=
  rfl

/-! ### Coefficients, indeterminates and Mathlib's multivariate polynomials -/

/-- The coefficient map `R → R[X_1, …, X_n]`. -/
noncomputable def C : (n : ℕ) → R →+* multivariatePolynomialRing R n
  | 0 => RingHom.id R
  | n + 1 => (Polynomial.C : multivariatePolynomialRing R n →+*
      Polynomial (multivariatePolynomialRing R n)).comp (C n)

/-- The indeterminates `X_1, …, X_n` of `R[X_1, …, X_n]`, numbered from `0` to `n - 1`: the last
one is the indeterminate of the last polynomial ring formed. -/
noncomputable def X : (n : ℕ) → Fin n → multivariatePolynomialRing R n
  | 0 => Fin.elim0
  | n + 1 => Fin.lastCases (Polynomial.X : Polynomial (multivariatePolynomialRing R n))
      fun i => (Polynomial.C (X n i) : Polynomial (multivariatePolynomialRing R n))

/-- A coefficient of `R[X_1, …, X_{n + 1}]` is a constant polynomial over `R[X_1, …, X_n]`. -/
theorem C_succ (n : ℕ) (r : R) :
    C R (n + 1) r = (Polynomial.C (C R n r) : Polynomial (multivariatePolynomialRing R n)) :=
  rfl

/-- The last indeterminate is the indeterminate of the polynomial ring over
`R[X_1, …, X_n]`. -/
theorem X_last (n : ℕ) :
    X R (n + 1) (Fin.last n) =
      (Polynomial.X : Polynomial (multivariatePolynomialRing R n)) := by
  change Fin.lastCases (motive := fun _ => Polynomial (multivariatePolynomialRing R n))
    Polynomial.X (fun i => Polynomial.C (X R n i)) (Fin.last n) = _
  rw [Fin.lastCases_last]

/-- The earlier indeterminates are constant polynomials over `R[X_1, …, X_n]`. -/
theorem X_castSucc (n : ℕ) (i : Fin n) :
    X R (n + 1) i.castSucc =
      (Polynomial.C (X R n i) : Polynomial (multivariatePolynomialRing R n)) := by
  change Fin.lastCases (motive := fun _ => Polynomial (multivariatePolynomialRing R n))
    Polynomial.X (fun i => Polynomial.C (X R n i)) i.castSucc = _
  rw [Fin.lastCases_castSucc]

/-- The isomorphism of `R[X_1, …, X_n]` with Mathlib's ring of polynomials in the variables
indexed by `Fin n`. -/
noncomputable def equivMvPolynomial :
    (n : ℕ) → multivariatePolynomialRing R n ≃+* MvPolynomial (Fin n) R
  | 0 => (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm
  | n + 1 => (Polynomial.mapEquiv (equivMvPolynomial n)).trans
      ((MvPolynomial.optionEquivLeft R (Fin n)).symm.toRingEquiv.trans
        (MvPolynomial.renameEquiv R finSuccEquivLast.symm).toRingEquiv)

/-- The isomorphism with `MvPolynomial (Fin n) R` sends coefficients to coefficients. -/
theorem equivMvPolynomial_C (n : ℕ) (r : R) :
    equivMvPolynomial R n (C R n r) = MvPolynomial.C r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (MvPolynomial.renameEquiv R finSuccEquivLast.symm)
      ((MvPolynomial.optionEquivLeft R (Fin n)).symm
        (Polynomial.map (equivMvPolynomial R n : _ →+* _) (Polynomial.C (C R n r)))) = _
    rw [Polynomial.map_C, RingEquiv.coe_toRingHom, ih]
    have h : (MvPolynomial.optionEquivLeft R (Fin n)).symm
        (Polynomial.C (MvPolynomial.C r)) = MvPolynomial.C r := by
      rw [AlgEquiv.symm_apply_eq, MvPolynomial.optionEquivLeft_C]
    rw [h]
    simp

/-- The isomorphism with `MvPolynomial (Fin n) R` sends the `i`-th indeterminate to the `i`-th
variable. -/
theorem equivMvPolynomial_X (n : ℕ) (i : Fin n) :
    equivMvPolynomial R n (X R n i) = MvPolynomial.X i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.lastCases with
    | last =>
      change (MvPolynomial.renameEquiv R finSuccEquivLast.symm)
        ((MvPolynomial.optionEquivLeft R (Fin n)).symm
          (Polynomial.map (equivMvPolynomial R n : _ →+* _)
            (Fin.lastCases (motive := fun _ => Polynomial (multivariatePolynomialRing R n))
              Polynomial.X (fun i => Polynomial.C (X R n i)) (Fin.last n)))) = _
      rw [Fin.lastCases_last, Polynomial.map_X]
      have h : (MvPolynomial.optionEquivLeft R (Fin n)).symm Polynomial.X =
          MvPolynomial.X none := by
        rw [AlgEquiv.symm_apply_eq, MvPolynomial.optionEquivLeft_X_none]
      rw [h]
      simp
    | cast i =>
      change (MvPolynomial.renameEquiv R finSuccEquivLast.symm)
        ((MvPolynomial.optionEquivLeft R (Fin n)).symm
          (Polynomial.map (equivMvPolynomial R n : _ →+* _)
            (Fin.lastCases (motive := fun _ => Polynomial (multivariatePolynomialRing R n))
              Polynomial.X (fun i => Polynomial.C (X R n i)) i.castSucc))) = _
      rw [Fin.lastCases_castSucc, Polynomial.map_C, RingEquiv.coe_toRingHom, ih]
      have h : (MvPolynomial.optionEquivLeft R (Fin n)).symm
          (Polynomial.C (MvPolynomial.X i)) = MvPolynomial.X (some i) := by
        rw [AlgEquiv.symm_apply_eq, MvPolynomial.optionEquivLeft_X_some]
      rw [h]
      simp

/-! ### Unique representation -/

/-- The isomorphism with `MvPolynomial (Fin n) R` sends a sum of monomials with coefficients in
`R` to the polynomial with these coefficients. -/
theorem equivMvPolynomial_sum (n : ℕ) (a : (Fin n →₀ ℕ) →₀ R) :
    equivMvPolynomial R n (a.sum fun e r => C R n r * ∏ i, X R n i ^ e i) =
      (MvPolynomial.basisMonomials (Fin n) R).repr.symm a := by
  rw [map_finsuppSum, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun e _ => ?_
  rw [map_mul, map_prod, equivMvPolynomial_C, MvPolynomial.coe_basisMonomials,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ fun i => pow_zero _]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, equivMvPolynomial_X]

/-- **Unique representation.** Every polynomial in `R[X_1, …, X_n]` is a sum of monomials
`X_1 ^ e_1 ⋯ X_n ^ e_n` with coefficients in `R`, for exactly one finitely supported family of
coefficients. -/
theorem existsUnique_eq_sum_monomials (n : ℕ) (g : multivariatePolynomialRing R n) :
    ∃! a : (Fin n →₀ ℕ) →₀ R, g = a.sum fun e r => C R n r * ∏ i, X R n i ^ e i := by
  refine ⟨(MvPolynomial.basisMonomials (Fin n) R).repr (equivMvPolynomial R n g), ?_, ?_⟩
  · apply (equivMvPolynomial R n).injective
    rw [equivMvPolynomial_sum, LinearEquiv.symm_apply_apply]
  · intro a ha
    rw [ha, equivMvPolynomial_sum, LinearEquiv.apply_symm_apply]

/-! ### Properties and values -/

/-- If `R` is an integral domain, so is `R[X_1, …, X_n]`. -/
theorem isDomain [IsDomain R] (n : ℕ) : IsDomain (multivariatePolynomialRing R n) := by
  induction n with
  | zero => exact ‹IsDomain R›
  | succ n ih =>
    change IsDomain (Polynomial (multivariatePolynomialRing R n))
    infer_instance

/-- With at least one indeterminate the ring is not a field. -/
theorem not_isField_succ (n : ℕ) : ¬ IsField (multivariatePolynomialRing R (n + 1)) :=
  Polynomial.not_isField (multivariatePolynomialRing R n)

/-- Ring homomorphisms out of a polynomial ring: a homomorphism of the coefficients and a value
for the indeterminate. -/
noncomputable def polynomialRingHomEquiv (A S : Type*) [CommRing A] [CommRing S] :
    (Polynomial A →+* S) ≃ (A →+* S) × S where
  toFun φ := (φ.comp Polynomial.C, φ Polynomial.X)
  invFun p := Polynomial.eval₂RingHom p.1 p.2
  left_inv φ := Polynomial.ringHom_ext (fun a => by simp) (by simp)
  right_inv p := by
    refine Prod.ext (RingHom.ext fun a => ?_) ?_
    · simp
    · simp

/-- **Points over the field with two elements.** The ring `𝔽₂[X_1, …, X_n]` has `2 ^ n` ring
homomorphisms to `𝔽₂`, one for each point of affine `n`-space over `𝔽₂`. -/
theorem card_ringHom_zmod_two (n : ℕ) :
    Nat.card (multivariatePolynomialRing (ZMod 2) n →+* ZMod 2) = 2 ^ n := by
  induction n with
  | zero =>
    change Nat.card (ZMod 2 →+* ZMod 2) = 2 ^ 0
    rw [pow_zero]
    exact Nat.card_of_subsingleton (RingHom.id (ZMod 2))
  | succ n ih =>
    change Nat.card (Polynomial (multivariatePolynomialRing (ZMod 2) n) →+* ZMod 2) = 2 ^ (n + 1)
    rw [Nat.card_congr (polynomialRingHomEquiv _ _), Nat.card_prod, ih, Nat.card_zmod, pow_succ]

/-- One indeterminate over the field with two elements: the ring is infinite, so it is not the
ring of coefficients. -/
theorem infinite_zmod_two_one : Infinite (multivariatePolynomialRing (ZMod 2) 1) := by
  change Infinite (Polynomial (ZMod 2))
  infer_instance

end MultivariatePolynomialRingSanity

import Canon.Published3.CompactGroup.BinaryForms
import Canon.Lemmas.WittenVolume.SU2Irreps

/-!
# Tests of the action of matrices on binary forms

The columns of the matrix are the images of the monomials, with the values for diagonal matrices
and in the degrees `0`, `1` and `2`. The representations of `SU(2)` are irreducible, and every
continuous irreducible representation is equivalent to exactly one of them.
-/

namespace Published3.BinaryFormsSanity

open Matrix MvPolynomial

/-! ### The matrix of a substitution -/

section Substitution

variable {R : Type*} [CommRing R]

/-- The value of a monomial of degree `n` at `(x, y)`. -/
theorem eval_monomial_formExponent (n : ℕ) (i : Fin (n + 1)) (c x y : R) :
    eval ![x, y] (monomial (FockGoncharov.formExponent i) c) = c * (x ^ (n - i) * y ^ (i : ℕ)) := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two]
  simp [FockGoncharov.formExponent]

/-- The value of the image of a form at `(x, y)`. -/
theorem eval_linearSubst (g : Matrix (Fin 2) (Fin 2) R) (p : MvPolynomial (Fin 2) R) (x y : R) :
    eval ![x, y] (FockGoncharov.linearSubst g p) =
      eval ![g 0 0 * x + g 1 0 * y, g 0 1 * x + g 1 1 * y] p := by
  rw [FockGoncharov.linearSubst, ← coe_aeval_eq_eval, RingHom.coe_coe, ← AlgHom.comp_apply,
    ← coe_aeval_eq_eval, RingHom.coe_coe]
  refine congrArg (fun f : MvPolynomial (Fin 2) R →ₐ[R] R => f p) (algHom_ext fun j => ?_)
  fin_cases j <;> simp [Fin.sum_univ_two]

/-- The column `j` holds the coefficients of the image of the monomial `X₀ ^ (n - j) * X₁ ^ j`,
which is a product of powers of the two linear forms. -/
theorem sum_binaryFormMatrix_mul (n : ℕ) (g : Matrix (Fin 2) (Fin 2) R) (j : Fin (n + 1))
    (x y : R) :
    ∑ i, binaryFormMatrix n g i j * (x ^ (n - i) * y ^ (i : ℕ)) =
      (g 0 0 * x + g 1 0 * y) ^ (n - j) * (g 0 1 * x + g 1 1 * y) ^ (j : ℕ) := by
  have h := congrArg (eval ![x, y]) (FockGoncharov.eq_sum_formExponent n.succ_pos
    (FockGoncharov.isHomogeneous_linearSubst g (isHomogeneous_monomial (1 : R)
      (FockGoncharov.degree_formExponent j))))
  rw [map_sum, eval_linearSubst, eval_monomial_formExponent, one_mul] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ => (eval_monomial_formExponent n i _ x y).symm

/-- On invertible matrices the action is the principal homomorphism. -/
theorem coe_principalHom (n : ℕ) (g : GL (Fin 2) R) :
    (FockGoncharov.principalHom (n + 1) g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
      binaryFormMatrix n g := rfl

/-- In degree `0` every matrix acts trivially. -/
theorem binaryFormMatrix_zero (g : Matrix (Fin 2) (Fin 2) R) : binaryFormMatrix 0 g = 1 := by
  ext i j
  have h := sum_binaryFormMatrix_mul 0 g 0 1 1
  fin_cases i
  fin_cases j
  simpa using h

/-- In degree `1` a matrix acts as itself. -/
theorem binaryFormMatrix_one (g : Matrix (Fin 2) (Fin 2) R) : binaryFormMatrix 1 g = g := by
  ext i j
  have h0 := sum_binaryFormMatrix_mul 1 g j 1 0
  have h1 := sum_binaryFormMatrix_mul 1 g j 0 1
  fin_cases j <;> fin_cases i <;> simp_all [Fin.sum_univ_two]

/-- The matrix in degree `2`. -/
theorem binaryFormMatrix_two (a b c d : R) :
    binaryFormMatrix 2 !![a, b; c, d] =
      !![a ^ 2, a * b, b ^ 2; 2 * a * c, a * d + b * c, 2 * b * d; c ^ 2, c * d, d ^ 2] := by
  ext i j
  have h0 := sum_binaryFormMatrix_mul 2 !![a, b; c, d] j 1 0
  have h1 := sum_binaryFormMatrix_mul 2 !![a, b; c, d] j 0 1
  have h2 := sum_binaryFormMatrix_mul 2 !![a, b; c, d] j 1 1
  fin_cases j <;> simp [Fin.sum_univ_three] at h0 h1 h2 <;> fin_cases i <;> simp [h0, h1] <;>
    linear_combination h2 - h0 - h1

/-- A diagonal matrix multiplies the monomials by scalars. -/
theorem binaryFormMatrix_diagonal (n : ℕ) (a b : R) :
    binaryFormMatrix n (diagonal ![a, b]) =
      diagonal fun i : Fin (n + 1) => a ^ (n - i) * b ^ (i : ℕ) := by
  ext i j
  have h : FockGoncharov.linearSubst (diagonal ![a, b])
      (monomial (FockGoncharov.formExponent j) (1 : R)) =
        monomial (FockGoncharov.formExponent j) (a ^ (n - j) * b ^ (j : ℕ)) := by
    rw [monomial_eq, monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two]
    simp [FockGoncharov.linearSubst, FockGoncharov.formExponent, Fin.sum_univ_two, mul_pow]
    ring
  change coeff (FockGoncharov.formExponent i) (FockGoncharov.linearSubst _ (monomial _ 1)) = _
  rw [h, coeff_monomial, diagonal_apply]
  simp only [FockGoncharov.formExponent_injective.eq_iff, eq_comm (a := j)]
  split_ifs with hij
  · rw [hij]
  · rfl

end Substitution

/-! ### The representations of `SU(2)` -/

/-- `V_0` is the trivial representation. -/
theorem binaryFormRep_zero (u : specialUnitaryGroup (Fin 2) ℂ) : binaryFormRep 0 u = 1 :=
  binaryFormMatrix_zero u.1

/-- `V_1` is the standard representation on `ℂ²`. -/
theorem binaryFormRep_one (u : specialUnitaryGroup (Fin 2) ℂ) : binaryFormRep 1 u = u.1 :=
  binaryFormMatrix_one u.1

/-- The element `-1` of `SU(2)` acts by `(-1) ^ n`. So `V_n` is a representation of the quotient
`SO(3)` exactly for the even `n`. -/
theorem binaryFormRep_neg_one (n : ℕ) (u : specialUnitaryGroup (Fin 2) ℂ) (hu : u.1 = -1) :
    binaryFormRep n u = (-1) ^ n := by
  have h : u.1 = diagonal ![-1, -1] := by
    rw [hu]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  change binaryFormMatrix n u.1 = _
  rw [h, binaryFormMatrix_diagonal]
  have h1 : (fun i : Fin (n + 1) => (-1 : ℂ) ^ (n - i) * (-1) ^ (i : ℕ)) = fun _ => (-1) ^ n :=
    funext fun i => by rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.2)]
  rw [h1]
  rcases n.even_or_odd with h2 | h2
  · rw [h2.neg_one_pow, h2.neg_one_pow, diagonal_one]
  · rw [h2.neg_one_pow, h2.neg_one_pow, ← diagonal_neg, diagonal_one]

/-- The same matrix in the reversed basis, by the coefficients of polynomials in one variable. -/
theorem binaryFormMatrix_rev (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (binaryFormMatrix n g).submatrix Fin.revPerm Fin.revPerm = WittenVolume.formMatrix n g := by
  ext k j
  have h : ∑ i : Fin (n + 1),
      Polynomial.C (binaryFormMatrix n g i.rev j.rev) * Polynomial.X ^ (i : ℕ) =
        WittenVolume.formPoly n g j := by
    refine Polynomial.funext fun x => ?_
    have h1 := sum_binaryFormMatrix_mul n g j.rev x 1
    rw [← Equiv.sum_comp Fin.revPerm] at h1
    simp only [Fin.revPerm_apply, Fin.val_rev, one_pow, mul_one] at h1
    have h2 (i : Fin (n + 1)) : n - (n + 1 - (i + 1)) = i := by omega
    simp only [h2] at h1
    have h3 : n + 1 - (j + 1 : ℕ) = n - j := by omega
    simp only [WittenVolume.formPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add]
    rw [h1, h3]
  change _ = (WittenVolume.formPoly n g j).coeff k
  rw [← h, Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_X_pow, Fin.val_inj]

/-- The representation in the reversed basis. -/
theorem binaryFormRep_rev (n : ℕ) (u : specialUnitaryGroup (Fin 2) ℂ) :
    (binaryFormRep n u).submatrix Fin.revPerm Fin.revPerm = WittenVolume.binaryForms n u :=
  binaryFormMatrix_rev n u.1

/-- Reversing the basis is an equivalence of representations. -/
theorem areEquivalent_binaryFormRep (n : ℕ) :
    WittenVolume.AreEquivalent (binaryFormRep n) (WittenVolume.binaryForms n) := by
  have hv (v : Fin (n + 1) → ℂ) :
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).submatrix id Fin.revPerm *ᵥ v = v ∘ Fin.rev := by
    rw [submatrix_mulVec_equiv, one_mulVec]
    rfl
  refine ⟨(1 : Matrix _ _ ℂ).submatrix id Fin.revPerm, fun u => ?_, fun v w h => ?_, fun v => ?_⟩
  · rw [← binaryFormRep_rev]
    ext i j
    simp only [Matrix.mul_apply]
    rw [← Equiv.sum_comp Fin.revPerm fun k => submatrix 1 id Fin.revPerm i k * _]
    simp [Matrix.one_apply]
  · rw [hv, hv] at h
    exact Fin.rev_surjective.injective_comp_right h
  · exact ⟨v ∘ Fin.rev, by rw [hv, Function.comp_assoc, Fin.rev_involutive.comp_self]; rfl⟩

/-- `V_n` is continuous. -/
theorem continuous_binaryFormRep (n : ℕ) : Continuous (binaryFormRep n) := by
  have h : ⇑(binaryFormRep n) = fun u =>
      (WittenVolume.binaryForms n u).submatrix Fin.revPerm Fin.revPerm := by
    funext u
    rw [← binaryFormRep_rev]
    ext i j
    simp
  rw [h]
  exact (WittenVolume.continuous_binaryForms n).matrix_submatrix _ _

/-- `V_n` is irreducible: no subspace but `0` and the whole space is invariant. -/
theorem eq_bot_or_eq_top (n : ℕ) (W : Submodule ℂ (Fin (n + 1) → ℂ))
    (hW : ∀ u, ∀ v ∈ W, binaryFormRep n u *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let e : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ Fin.revPerm
  have he (v : Fin (n + 1) → ℂ) : e v = v ∘ Fin.revPerm := rfl
  have h := (WittenVolume.matrixIrrep_binaryForms n).irreducible (W.comap e.toLinearMap)
    fun u v hv => by
      have h1 := hW u _ hv
      rw [Submodule.mem_comap, LinearEquiv.coe_coe, he, ← binaryFormRep_rev, submatrix_mulVec_equiv]
      convert h1 using 1
      ext i
      simp [he]
  refine h.imp (fun h => ?_) fun h => ?_
  · rw [Submodule.comap_equiv_eq_map_symm, Submodule.map_eq_bot_iff] at h
    simpa using h
  · rw [Submodule.comap_equiv_eq_map_symm] at h
    simpa using h

open MeasureTheory in
/-- Every continuous irreducible representation of `SU(2)` on `ℂ ^ k` is equivalent to exactly one
of the `V_n`. -/
theorem existsUnique_areEquivalent {k : ℕ}
    (σ : specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin k) (Fin k) ℂ) (h0 : 0 < k) (hσ : Continuous σ)
    (hW : ∀ W : Submodule ℂ (Fin k → ℂ), (∀ u, ∀ v ∈ W, σ u *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃! n, ∃ M : Matrix (Fin (n + 1)) (Fin k) ℂ,
      (∀ u, binaryFormRep n u * M = M * σ u) ∧ Function.Bijective M.mulVec := by
  have := SU2Rep.compactSpace_su2
  have : IsTopologicalGroup (specialUnitaryGroup (Fin 2) ℂ) :=
    { continuous_inv := SU2Rep.continuous_inv_su2 }
  let _ : MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ) := borel _
  have : BorelSpace (specialUnitaryGroup (Fin 2) ℂ) := ⟨rfl⟩
  have : IsProbabilityMeasure (Measure.haarMeasure (G := specialUnitaryGroup (Fin 2) ℂ) ⊤) :=
    ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ :
      TopologicalSpace.PositiveCompacts (specialUnitaryGroup (Fin 2) ℂ)))⟩
  obtain ⟨n, hn⟩ := (WittenVolume.isIrrepSystem_binaryForms
    (Measure.haarMeasure ⊤)).exists_areEquivalent k σ ⟨h0, hσ, hW⟩
  refine ⟨n, (areEquivalent_binaryFormRep n).trans hn, fun m hm => ?_⟩
  have h1 := WittenVolume.AreEquivalent.degree_eq hm
  have h2 := hn.degree_eq
  omega

end Published3.BinaryFormsSanity

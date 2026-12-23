/-
Tests for the ring of symmetric functions.
-/
import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.Fundamental
import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.Values
import Canon.Lemmas.SymmetricFunction.SchurBasis
import Canon.SymmetricFunction.Ring
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.FiniteType

/-!
# Tests for the ring of symmetric functions

* the values in `N` variables of the symmetric functions are the symmetric polynomials, and in
  degrees up to `N` each is the value of exactly one function;
* the compatible families of symmetric polynomials of bounded degree are the families of values,
  while the products `∏ (1 + x_i)` are not one;
* the functions are the polynomials, without relations, in the complete functions, and the Schur
  functions, in `N` variables the quotients of alternants, form a basis;
* the complete functions, the elementary functions and the power sums have their values.
-/

noncomputable section

open MvPolynomial FurtherTheory.SymmetricLimit

namespace SymmetricFunctionRing.Sanity

variable {R : Type*} [CommRing R]

/-- **The limit.** The families of values of symmetric functions are the compatible families of
symmetric polynomials whose degrees are bounded. -/
theorem exists_proj_eq_iff (g : ∀ N : ℕ, MvPolynomial (Fin N) R) :
    (∃ f : SymmetricFunctionRing R, ∀ N, proj N f = g N) ↔
      (∀ N, (g N).IsSymmetric) ∧
        (∀ N, killCompl (Fin.castSucc_injective N) (g (N + 1)) = g N) ∧
          ∃ d, ∀ N, (g N).totalDegree ≤ d := by
  constructor
  · rintro ⟨f, hf⟩
    simp only [← hf]
    exact ⟨fun N => isSymmetric_proj N f, fun N => killCompl_proj N f, exists_totalDegree_proj_le f⟩
  · rintro ⟨hs, hc, d, hd⟩
    exact exists_proj_eq hs hc hd

/-- A symmetric function is determined by its values. -/
theorem eq_of_proj_eq (f g : SymmetricFunctionRing R) (h : ∀ N, proj N f = proj N g) : f = g :=
  ext_proj h

/-- The values in `N` variables are the symmetric polynomials. -/
theorem range_proj (N : ℕ) :
    (proj N : SymmetricFunctionRing R →ₐ[R] MvPolynomial (Fin N) R).range =
      symmetricSubalgebra (Fin N) R := by
  refine le_antisymm (by rintro _ ⟨f, rfl⟩; exact isSymmetric_proj N f) fun p hp => ?_
  obtain ⟨q, hq⟩ := esymmAlgHom_surjective (σ := Fin N) (R := R) (Fintype.card_fin N).le ⟨p, hp⟩
  exact ⟨_, (proj_ofComplete_exchange_rename N q).trans (congrArg Subtype.val hq)⟩

/-- **Stability.** In degrees up to `N` every symmetric polynomial in `N` variables is the value of
exactly one symmetric function of this degree. -/
theorem existsUnique_proj_eq {N k : ℕ} (hk : k ≤ N) {p : MvPolynomial (Fin N) R}
    (hp : p.IsSymmetric) (hd : p.IsHomogeneous k) :
    ∃! f : SymmetricFunctionRing R, (∀ M, (proj M f).IsHomogeneous k) ∧ proj N f = p := by
  obtain ⟨f, rfl⟩ : p ∈ (proj N : SymmetricFunctionRing R →ₐ[R] _).range := by rwa [range_proj]
  refine ⟨⟨_, mem_of_mem_degreePart (homogeneousComponent_mem_degreePart
    (fun M => isSymmetric_proj M f) (fun M => killCompl_proj M f) k)⟩,
    ⟨fun M => homogeneousComponent_isHomogeneous k _, homogeneousComponent_eq_self hd⟩,
    fun g hg => sub_eq_zero.1 (eq_zero_of_proj_eq_zero (d := N) (fun M => ?_) ?_)⟩
  · rw [map_sub]
    exact ((hg.1 M).sub (homogeneousComponent_isHomogeneous k _)).totalDegree_le.trans hk
  · rw [map_sub, hg.2]
    exact sub_eq_zero.2 (homogeneousComponent_eq_self hd).symm

/-- The products `∏ (1 + x_i)` are compatible and symmetric, but are no symmetric function. -/
theorem not_exists_proj_eq_prod :
    ¬ ∃ f : SymmetricFunctionRing ℤ, ∀ N, proj N f = ∏ i : Fin N, (1 + X i) := by
  rintro ⟨f, hf⟩
  obtain ⟨d, hd⟩ := exists_totalDegree_proj_le f
  have h := aeval_natDegree_le _ (hd (d + 1)) (fun _ => (Polynomial.X : Polynomial ℤ)) (n := 1)
    fun _ => Polynomial.natDegree_X_le
  rw [hf, map_prod] at h
  simp only [map_add, map_one, aeval_X, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [add_comm, ← Polynomial.C_1, Polynomial.natDegree_pow_X_add_C] at h
  omega

/-- The first of two variables is the value of no symmetric function. -/
theorem not_exists_proj_eq_X : ¬ ∃ f : SymmetricFunctionRing ℤ, proj 2 f = X 0 := by
  rintro ⟨f, hf⟩
  have h := isSymmetric_proj 2 f (Equiv.swap 0 1)
  rw [hf, rename_X, Equiv.swap_apply_left] at h
  exact absurd (X_injective h) (by decide)

/-- **The fundamental theorem.** The symmetric functions are the polynomials, without relations, in
the complete functions. -/
theorem ofComplete_bijective : Function.Bijective (ofComplete R) :=
  bijective_ofComplete R

/-- The complete function `h_(m+1)` is the sum of all monomials of degree `m + 1`. -/
theorem coeff_proj_ofComplete_X (N m : ℕ) (a : Fin N →₀ ℕ) :
    coeff a (proj N (ofComplete R (X m))) = if a.degree = m + 1 then 1 else 0 := by
  rw [proj_ofComplete_X, completeHom_X, coeff_hsymm]

/-- **A Schur function in at least as many variables as its diagram has rows is the quotient of two
alternants.** -/
theorem proj_ofComplete_schur_mul_alternant (N : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ N) :
    proj N (ofComplete R (SymmetricFunction.schur R μ)) *
        Matrix.det (Matrix.of fun i j : Fin N =>
          (X j : MvPolynomial (Fin N) R) ^ (N - 1 - (i : ℕ))) =
      Matrix.det (Matrix.of fun i j : Fin N =>
        (X j : MvPolynomial (Fin N) R) ^ (μ.rowLen i + (N - 1 - (i : ℕ)))) :=
  proj_ofComplete_schur_mul N μ hμ

/-- The Schur functions of a row and of a column are the complete and the elementary functions. -/
theorem proj_ofComplete_schur_row_and_column (N : ℕ) (μ : YoungDiagram) :
    (μ.colLen 0 = 1 → proj N (ofComplete R (SymmetricFunction.schur R μ)) =
      hsymm (Fin N) R (μ.rowLen 0)) ∧
    (μ.rowLen 0 = 1 → proj N (ofComplete R (SymmetricFunction.schur R μ)) =
      esymm (Fin N) R (μ.colLen 0)) := by
  refine ⟨fun h => ?_, proj_ofComplete_schur_column N μ⟩
  obtain ⟨n, hn⟩ : ∃ n, μ.rowLen 0 = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    have := YoungDiagram.mem_iff_lt_colLen.2 (show 0 < μ.colLen 0 by omega)
    exact absurd (YoungDiagram.mem_iff_lt_rowLen.1 this) (by omega)
  rw [proj_ofComplete_schur_row N μ h hn, hn]

/-- The value of the power sum `p_(k+1)`. -/
theorem proj_ofComplete_powerSum_succ (N k : ℕ) :
    proj N (ofComplete R (SymmetricFunction.powerSum R (k + 1))) = ∑ i : Fin N, X i ^ (k + 1) :=
  proj_ofComplete_powerSum N k

/-- The Schur functions of all diagrams form a basis. -/
theorem exists_basis_schur :
    ∃ b : Module.Basis YoungDiagram R (SymmetricFunctionRing R),
      ∀ μ, b μ = ofComplete R (SymmetricFunction.schur R μ) :=
  ⟨(SymmetricFunction.schurBasis R).map
    (AlgEquiv.ofBijective _ (bijective_ofComplete R)).toLinearEquiv, fun μ => by simp⟩

end SymmetricFunctionRing.Sanity

end

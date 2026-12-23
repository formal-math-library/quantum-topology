import Canon.Lemmas.Links2.AlgebraicConcordance.HermitianLine
import Canon.Published2.AlgebraicConcordance.HermitianLine
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Tests for rank one hermitian forms

* The Seifert forms of the trefoil and of the figure eight knot are forms of `x² + 3` and `x² - 5`.
* The Seifert form is admissible; multiplication by `x` takes its skew part to its symmetric part,
  and multiplication by `(x - 1) / (x + 1)` is an isometry.
* The signatures of the two knots, and a form with signatures of both signs.
-/

namespace Published2.AlgebraicConcordance.HermitianLineSanity

open Polynomial Module Matrix

noncomputable section

theorem irreducible_sub_C {d : ℚ} (hd : ¬IsSquare d) : Irreducible (X ^ 2 - C d : ℚ[X]) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => hd ⟨b, by rw [← hb, pow_two]⟩

/-- The form of the polynomial `x² - d` with the rational coefficient `c`. -/
def quadratic {d : ℚ} (hd : ¬IsSquare d) {c : ℚ} (hc : c ≠ 0) : HermitianLine ℚ where
  poly := X ^ 2 - C d
  monic := monic_X_pow_sub_C d two_ne_zero
  irreducible := irreducible_sub_C hd
  even := by simp
  coeff := algebraMap ℚ _ c
  coeff_ne_zero :=
    haveI := Fact.mk (irreducible_sub_C hd)
    (map_ne_zero (algebraMap ℚ (AdjoinRoot (X ^ 2 - C d)))).2 hc
  involution_coeff := AlgHom.commutes _ c

variable {d : ℚ} (hd : ¬IsSquare d) {c : ℚ} (hc : c ≠ 0)

/-- The element `x`. -/
abbrev x : AdjoinRoot (quadratic hd hc).poly := AdjoinRoot.root _

theorem x_mul_x : x hd hc * x hd hc = algebraMap ℚ _ d := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - C d : ℚ[X])
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact (pow_two _).symm.trans h

/-- The trace of `r + s x` is `2 r`. -/
theorem trace_add_mul_x (r s : ℚ) :
    Algebra.trace ℚ _ (algebraMap ℚ _ r + s • x hd hc) = 2 * r := by
  have h1 : Algebra.trace ℚ _ (x hd hc) = 0 := by
    have := trace_involution _ (quadratic hd hc).even (x hd hc)
    rw [involution_root, map_neg] at this
    linarith
  have h2 : finrank ℚ (AdjoinRoot (quadratic hd hc).poly) = 2 := by
    rw [(AdjoinRoot.powerBasis' (quadratic hd hc).monic).finrank]
    exact natDegree_X_pow_sub_C
  rw [map_add, map_smul, h1, smul_zero, add_zero, Algebra.trace_algebraMap, h2, nsmul_eq_mul]
  rfl

/-- **The values of the Seifert form** in the coordinates of the basis `1`, `x`. -/
theorem seifertForm_quadratic (r s r' s' : ℚ) :
    (quadratic hd hc).seifertForm (algebraMap ℚ _ r + s • x hd hc)
      (algebraMap ℚ _ r' + s' • x hd hc) = 2 * c * (r * r' - r * s' + s * r' - d * s * s') := by
  have hd0 : d ≠ 0 := fun h => hd (h ▸ IsSquare.zero)
  have hA : algebraMap ℚ (AdjoinRoot (quadratic hd hc).poly) d ≠ 0 := (_root_.map_ne_zero _).2 hd0
  have h1 : (x hd hc)⁻¹ = algebraMap ℚ _ d⁻¹ * x hd hc := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [mul_assoc, x_mul_x, ← map_mul, inv_mul_cancel₀ hd0, map_one]
  have h2 := trace_add_mul_x hd hc (c * (r * r' - r * s' + s * r' - d * s * s'))
    (c * (s * r' - r * s' + d⁻¹ * (r * r' - d * s * s')))
  rw [← mul_assoc] at h2
  have h3 : (quadratic hd hc).coeff = algebraMap ℚ _ c := rfl
  rw [← h2, HermitianLine.seifertForm_apply, h1, h3]
  congr 1
  rw [map_add, map_smul, involution_root, AlgHom.commutes]
  simp only [Algebra.smul_def, map_mul, map_add, map_sub, map_inv₀]
  have h4 := x_mul_x hd hc
  set A := algebraMap ℚ (AdjoinRoot (quadratic hd hc).poly)
  field_simp
  linear_combination A c * (A s * A r' - A r * A s' - A d * A s * A s' - A s * A s' * x hd hc) * h4

/-- A form on the plane with the values of a matrix of nonzero determinant is that of the matrix. -/
theorem exists_linearEquiv {M : Matrix (Fin 2) (Fin 2) ℚ} (hM : M.det ≠ 0)
    (L : (Fin 2 → ℚ) →ₗ[ℚ] AdjoinRoot (quadratic hd hc).poly)
    (h : ∀ u v, (quadratic hd hc).seifertForm (L u) (L v) = M.toBilin' u v) :
    ∃ e : (Fin 2 → ℚ) ≃ₗ[ℚ] AdjoinRoot (quadratic hd hc).poly,
      ∀ u v, (quadratic hd hc).seifertForm (e u) (e v) = M.toBilin' u v := by
  have h1 : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    refine (LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' M hM).1 u fun v => ?_
    rw [← h, hu, map_zero, LinearMap.zero_apply]
  have h2 : finrank ℚ (Fin 2 → ℚ) = finrank ℚ (AdjoinRoot (quadratic hd hc).poly) := by
    rw [(AdjoinRoot.powerBasis' (quadratic hd hc).monic).finrank, finrank_fin_fun]
    exact (natDegree_X_pow_sub_C).symm
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq L h1 h2, h⟩

/-- The linear map with `(1, 0) ↦ k (1 + x) / 2` and `(0, 1) ↦ 1`. -/
def plane (k : ℚ) : (Fin 2 → ℚ) →ₗ[ℚ] AdjoinRoot (quadratic hd hc).poly :=
  (LinearMap.proj 0).smulRight ((k / 2) • (1 + x hd hc)) + (LinearMap.proj 1).smulRight 1

theorem plane_apply (k : ℚ) (u : Fin 2 → ℚ) : plane hd hc k u =
    algebraMap ℚ _ (k / 2 * u 0 + u 1) + (k / 2 * u 0) • x hd hc := by
  change u 0 • (k / 2) • (1 + x hd hc) + u 1 • 1 = _
  simp only [Algebra.smul_def, map_add, map_mul]
  ring

theorem not_isSquare_neg_three : ¬IsSquare (-3 : ℚ) := by norm_num

theorem not_isSquare_five : ¬IsSquare (5 : ℚ) := by norm_num

/-- The hermitian form `- y σ(z) / 2` for the polynomial `x² + 3`. -/
abbrev trefoil : HermitianLine ℚ := quadratic not_isSquare_neg_three (c := -1 / 2) (by norm_num)

/-- The hermitian form `y σ(z) / 2` for the polynomial `x² - 5`. -/
abbrev figureEight : HermitianLine ℚ := quadratic not_isSquare_five (c := 1 / 2) (by norm_num)

/-- **The trefoil.** Its Seifert matrix gives the Seifert form of a hermitian form for `x² + 3`. -/
theorem exists_trefoil : ∃ e : (Fin 2 → ℚ) ≃ₗ[ℚ] AdjoinRoot trefoil.poly,
    ∀ u v, trefoil.seifertForm (e u) (e v) =
      (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ).toBilin' u v := by
  refine exists_linearEquiv _ _ (by simp [det_fin_two]) (plane _ _ (-1)) fun u v => ?_
  rw [plane_apply, plane_apply, seifertForm_quadratic, toBilin'_apply]
  simp [Fin.sum_univ_two]
  ring

/-- **The figure eight knot.** Its Seifert matrix gives the Seifert form of a hermitian form for
`x² - 5`. -/
theorem exists_figureEight : ∃ e : (Fin 2 → ℚ) ≃ₗ[ℚ] AdjoinRoot figureEight.poly,
    ∀ u v, figureEight.seifertForm (e u) (e v) =
      (!![-1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).toBilin' u v := by
  refine exists_linearEquiv _ _ (by simp [det_fin_two]) (plane _ _ 1) fun u v => ?_
  rw [plane_apply, plane_apply, seifertForm_quadratic, toBilin'_apply]
  simp [Fin.sum_univ_two]
  ring

/-! ### The operator and the isometry -/

/-- **The involution** takes `x` to `-x`. -/
theorem involution_x (p : ℚ[X]) (hp : p.comp (-X) = p) :
    involution p hp (AdjoinRoot.root p) = -AdjoinRoot.root p :=
  involution_root p hp

/-- **Rational coefficients** are fixed by the involution. -/
theorem exists_coeff_eq_one : ∃ a : HermitianLine ℚ, a.coeff = 1 :=
  ⟨quadratic not_isSquare_neg_three one_ne_zero, map_one _⟩

/-- **Admissible forms.** -/
theorem isAdmissible (a : HermitianLine ℚ) : IsAdmissible a.seifertForm :=
  a.isAdmissible_seifertForm

/-- **The operator.** Multiplication by `x` takes the skew part of the Seifert form to its symmetric
part. -/
theorem sub_flip_root_mul (a : HermitianLine ℚ) (y z : AdjoinRoot a.poly) :
    (a.seifertForm - a.seifertForm.flip) (AdjoinRoot.root _ * y) z =
      (a.seifertForm + a.seifertForm.flip) y z := by
  rw [HermitianLine.seifertForm_sub_flip, HermitianLine.seifertForm_add_flip]
  congr 1
  have := a.root_ne_zero
  field_simp

/-- **Milnor's isometry.** Multiplication by `t = (x - 1) / (x + 1)` preserves the symmetric
part. -/
theorem add_flip_isometry (a : HermitianLine ℚ) (y z : AdjoinRoot a.poly) :
    let t := (AdjoinRoot.root a.poly - 1) / (AdjoinRoot.root a.poly + 1)
    (a.seifertForm + a.seifertForm.flip) (t * y) (t * z) =
      (a.seifertForm + a.seifertForm.flip) y z := by
  intro t
  have := charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot a.poly)).injective
  have h1 : AdjoinRoot.root a.poly + 1 ≠ 0 := fun h => by
    have h2 := congrArg (involution a.poly a.even) h
    rw [map_add, involution_root, map_one, map_zero] at h2
    exact (two_ne_zero : (2 : AdjoinRoot a.poly) ≠ 0) (by linear_combination h + h2)
  have h3 : -AdjoinRoot.root a.poly + 1 ≠ 0 := fun h => h1 <| by
    have h2 := congrArg (involution a.poly a.even) h
    rwa [map_add, map_neg, involution_root, neg_neg, map_one, map_zero] at h2
  have h4 : t * involution a.poly a.even t = 1 := by
    rw [map_div₀, map_sub, map_add, involution_root, map_one, div_mul_div_comm,
      div_eq_one_iff_eq (mul_ne_zero h1 h3)]
    ring
  rw [HermitianLine.seifertForm_add_flip, HermitianLine.seifertForm_add_flip]
  congr 1
  rw [map_mul]
  linear_combination 2 * a.coeff * y * involution a.poly a.even z * h4

/-! ### Signatures -/

/-- **Off the imaginary axis** there are no signatures. -/
theorem signature_of_re_ne_zero (a : HermitianLine ℚ) {z : ℂ} (hz : z.re ≠ 0) : a.signature z = 0 :=
  a.signature_eq_zero fun h => hz h.1

theorem signature_quadratic {z : ℂ} (hz : z.re = 0) (hz' : z ^ 2 = (d : ℂ)) :
    (quadratic hd hc).signature z = SignType.sign (c : ℝ) := by
  have h := HermitianLine.signature_of_isRoot (quadratic hd hc) hz (by simp [quadratic, hz'])
  rw [h, ← Complex.ratCast_re]
  congr 3
  exact (AdjoinRoot.lift_of _).trans (eq_ratCast _ c)

theorem signature_quadratic_of_ne {z : ℂ} (hz : ¬(z.re = 0 ∧ z ^ 2 = (d : ℂ))) :
    (quadratic hd hc).signature z = 0 :=
  HermitianLine.signature_eq_zero _ fun h => hz ⟨h.1, by simpa [quadratic, sub_eq_zero] using h.2⟩

/-- **The trefoil** has the signature `-1` at the two roots of `x² + 3`. -/
theorem signature_trefoil (z : ℂ) : trefoil.signature z = if z ^ 2 = -3 then -1 else 0 := by
  split_ifs with h
  · have h1 : z.re = 0 := by
      have h2 := congrArg Complex.re h
      have h3 : z.re * z.im + z.im * z.re = 0 := by simpa [pow_two] using congrArg Complex.im h
      simp [pow_two] at h2
      rcases mul_eq_zero.1 (show z.re * z.im = 0 by linarith) with h3 | h3
      · exact h3
      · nlinarith
    rw [trefoil, signature_quadratic _ _ h1 (by rw [h]; norm_num), sign_neg (by norm_num)]
    rfl
  · exact signature_quadratic_of_ne _ _ fun h' => h (by rw [h'.2]; norm_num)

/-- **The figure eight knot** has no signatures. -/
theorem signature_figureEight (z : ℂ) : figureEight.signature z = 0 := by
  refine signature_quadratic_of_ne _ _ fun h => ?_
  have h2 := congrArg Complex.re h.2
  simp [pow_two, h.1] at h2
  nlinarith

theorem irreducible_quartic : Irreducible (X ^ 4 + C 5 * X ^ 2 + C 5 : ℚ[X]) := by
  have h : (X ^ 4 + C 5 * X ^ 2 + C 5 : ℤ[X]).Monic := by monicity!
  have h1 : Irreducible (X ^ 4 + C 5 * X ^ 2 + C 5 : ℤ[X]) := by
    have hd : (X ^ 4 + C 5 * X ^ 2 + C 5 : ℤ[X]).natDegree = 4 := by compute_degree!
    have hp : (Ideal.span {(5 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by norm_num)).2 (Int.prime_iff_natAbs_prime.2 Nat.prime_five)
    refine irreducible_of_eisenstein_criterion hp ?_ ?_ ?_ ?_ h.isPrimitive
    · rw [h.leadingCoeff]
      exact fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)
    · intro n hn
      rw [degree_eq_natDegree h.ne_zero, hd] at hn
      have hn : n < 4 := by exact_mod_cast hn
      rw [Ideal.mem_span_singleton]
      interval_cases n <;> simp [coeff_X_pow]
    · rw [degree_eq_natDegree h.ne_zero, hd]
      norm_num
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp
  have h2 := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast h.isPrimitive).1 h1
  rwa [Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_pow, map_X, map_C, map_ofNat] at h2

/-- A form of the polynomial `x⁴ + 5 x² + 5` with the coefficient `2 x² + 5`. -/
def quartic : HermitianLine ℚ where
  poly := X ^ 4 + C 5 * X ^ 2 + C 5
  monic := by monicity!
  irreducible := irreducible_quartic
  even := by simp; ring
  coeff := AdjoinRoot.mk _ (C 2 * X ^ 2 + C 5)
  coeff_ne_zero := AdjoinRoot.mk_ne_zero_of_natDegree_lt (by monicity!)
    (fun h => by have := congrArg (fun q => q.coeff 0) h; simp at this) <| by
      rw [show (X ^ 4 + C 5 * X ^ 2 + C 5 : ℚ[X]).natDegree = 4 by compute_degree!]
      exact (by compute_degree : _ ≤ 2).trans_lt (by norm_num)
  involution_coeff := by
    change eval₂ _ _ _ = _
    simp

/-- **Signs at different places.** The coefficient `2 x² + 5` is positive at one pair of conjugate
roots and negative at the other. -/
theorem signature_quartic {s : ℝ} (hs : s ^ 2 = 5) {z : ℂ} (hz : z.re = 0)
    (h1 : z ^ 2 = (s - 5) / 2) : quartic.signature z = SignType.sign s := by
  have h2 : z ^ 4 + 5 * z ^ 2 + 5 = 0 := by
    have h3 : z ^ 4 = (z ^ 2) ^ 2 := by ring
    have h4 : (s : ℂ) ^ 2 = 5 := by exact_mod_cast hs
    rw [h3, h1]
    linear_combination h4 / 4
  rw [HermitianLine.signature_of_isRoot quartic hz (by simpa [quartic] using h2)]
  congr 2
  refine (congrArg Complex.re (AdjoinRoot.lift_mk _ _)).trans ?_
  rw [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_C, h1, map_ofNat, map_ofNat,
    mul_div_cancel₀ _ two_ne_zero, sub_add_cancel, Complex.ofReal_re]

end

end Published2.AlgebraicConcordance.HermitianLineSanity

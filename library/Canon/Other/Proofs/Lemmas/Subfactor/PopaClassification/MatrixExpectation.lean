import Canon.Other.Proofs.Lemmas.Subfactor.HyperfiniteUniqueness.MatrixApproximation

/-!
# The expectation onto the commutant of a matrix algebra

A unital ⋆-homomorphism of a matrix algebra into a finite von Neumann algebra splits the algebra
into matrix units and their commutant. The average over the matrix units is the expectation onto
the commutant.

## Main definitions

* `Canon.FiniteVonNeumannAlgebra.commutantAverage φ`: the map `z ↦ N⁻¹ ∑ u_ab z u_ba`.
* `Canon.FiniteVonNeumannAlgebra.commutantCoeff φ a b y`: the coefficient `∑ u_ra y u_br` of
  `u_ab` in `y`.
-/

noncomputable section

open Matrix
open scoped InnerProductSpace ComplexOrder

universe u

namespace Canon.FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] {ι : Type} [Fintype ι] [DecidableEq ι]
  (φ : Matrix ι ι ℂ →⋆ₐ[ℂ] M)

theorem map_single_mul_map_single (a b c d : ι) :
    φ (single a b 1) * φ (single c d 1) = if b = c then φ (single a d 1) else 0 := by
  rw [← map_mul]
  split_ifs with h
  · subst h; rw [single_mul_single_same, one_mul]
  · rw [single_mul_single_of_ne _ _ _ _ h, map_zero]

theorem sum_map_single : ∑ a, φ (single a a 1) = 1 := by
  rw [← map_sum, sum_single_one, map_one]

theorem star_map_single (a b : ι) : star (φ (single a b 1)) = φ (single b a 1) := by
  rw [← map_star, star_eq_conjTranspose, conjTranspose_single, star_one]

theorem map_eq_sum_single (X : Matrix ι ι ℂ) : φ X = ∑ a, ∑ b, X a b • φ (single a b 1) := by
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, ← map_smul, smul_single, smul_eq_mul, mul_one]

/-- An element commuting with the matrix units commutes with the whole matrix algebra. -/
theorem commute_map_of_commute_single {w : M} (hw : ∀ a b, Commute (φ (single a b 1)) w)
    (X : Matrix ι ι ℂ) : Commute (φ X) w := by
  rw [map_eq_sum_single φ X]
  exact Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ =>
    (hw a b).smul_left _

/-- The coefficient of `u_ab` in `y` for the decomposition of `M` along a matrix algebra. -/
def commutantCoeff (a b : ι) (y : M) : M :=
  ∑ r, φ (single r a 1) * y * φ (single b r 1)

theorem commute_commutantCoeff (a b : ι) (y : M) (X : Matrix ι ι ℂ) :
    Commute (φ X) (commutantCoeff φ a b y) := by
  refine commute_map_of_commute_single φ (fun c d => ?_) X
  rw [commutantCoeff, Commute, SemiconjBy, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single d (fun r _ hr => ?_) (by simp),
    Finset.sum_eq_single c (fun r _ hr => ?_) (by simp)]
  · rw [← mul_assoc, ← mul_assoc, map_single_mul_map_single, if_pos rfl,
      mul_assoc _ (φ _) (φ (single c d 1)), map_single_mul_map_single, if_pos rfl]
  · rw [mul_assoc _ _ (φ _), map_single_mul_map_single, if_neg hr, mul_zero]
  · rw [← mul_assoc, ← mul_assoc, map_single_mul_map_single, if_neg (Ne.symm hr), zero_mul,
      zero_mul]

/-- An element is the sum of the matrix units times its coefficients. -/
theorem sum_map_single_mul_commutantCoeff (y : M) :
    ∑ a, ∑ b, φ (single a b 1) * commutantCoeff φ a b y = y := by
  have h : ∀ a b, φ (single a b 1) * commutantCoeff φ a b y =
      φ (single a a 1) * y * φ (single b b 1) := fun a b => by
    rw [commutantCoeff, Finset.mul_sum, Finset.sum_eq_single b (fun r _ hr => ?_) (by simp)]
    · rw [← mul_assoc, ← mul_assoc, map_single_mul_map_single, if_pos rfl]
    · rw [← mul_assoc, ← mul_assoc, map_single_mul_map_single, if_neg (Ne.symm hr), zero_mul,
        zero_mul]
  simp only [h, ← Finset.mul_sum]
  rw [sum_map_single, ← Finset.sum_mul, ← Finset.sum_mul, sum_map_single, one_mul, mul_one]

/-- The average `z ↦ N⁻¹ ∑ u_ab z u_ba` over the matrix units. -/
def commutantAverage : M →ₗ[ℂ] M :=
  (Fintype.card ι : ℂ)⁻¹ • ∑ a, ∑ b,
    (LinearMap.mulRight ℂ (φ (single b a 1))).comp (LinearMap.mulLeft ℂ (φ (single a b 1)))

theorem commutantAverage_apply (z : M) : commutantAverage φ z =
    (Fintype.card ι : ℂ)⁻¹ • ∑ a, ∑ b, φ (single a b 1) * z * φ (single b a 1) := by
  simp [commutantAverage, LinearMap.sum_apply]

theorem commutantAverage_eq_sum_coeff (z : M) : commutantAverage φ z =
    (Fintype.card ι : ℂ)⁻¹ • ∑ a, commutantCoeff φ a a z := by
  rw [commutantAverage_apply, Finset.sum_comm]
  rfl

theorem commute_commutantAverage (z : M) (X : Matrix ι ι ℂ) :
    Commute (φ X) (commutantAverage φ z) := by
  rw [commutantAverage_eq_sum_coeff]
  exact (Commute.sum_right _ _ _ fun a _ => commute_commutantCoeff φ a a z X).smul_right _

theorem commutantAverage_of_commute [Nonempty ι] {w : M} (hw : ∀ X, Commute (φ X) w) :
    commutantAverage φ w = w := by
  rw [commutantAverage_apply]
  have h : ∀ a b, φ (single a b 1) * w * φ (single b a 1) = φ (single a a 1) * w := fun a b => by
    rw [mul_assoc, ← (hw _).eq, ← mul_assoc, map_single_mul_map_single, if_pos rfl]
  simp only [h, Finset.sum_const, Finset.card_univ]
  rw [← Finset.smul_sum, ← Finset.sum_mul, sum_map_single, one_mul, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

theorem commutantAverage_star (z : M) :
    commutantAverage φ (star z) = star (commutantAverage φ z) := by
  simp only [commutantAverage_apply, star_smul, star_sum, star_mul, star_map_single, star_inv₀,
    star_natCast, mul_assoc]

variable [FiniteVonNeumannAlgebra M]

theorem tr_commutantAverage_mul (x w : M) :
    tr (commutantAverage φ x * w) = tr (x * commutantAverage φ w) := by
  simp only [commutantAverage_apply, smul_mul_assoc, mul_smul_comm, map_smul, Finset.sum_mul,
    Finset.mul_sum, map_sum]
  congr 1
  rw [Finset.sum_comm (s := Finset.univ) (f := fun a b =>
    tr (x * (φ (single a b 1) * w * φ (single b a 1))))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show φ (single a b 1) * x * φ (single b a 1) * w =
      φ (single a b 1) * (x * φ (single b a 1) * w) by simp only [mul_assoc], tr_mul_comm]
  simp only [mul_assoc]

/-- The average sees only the class of an element modulo commutators with the matrix algebra. -/
theorem commutantAverage_map_mul_comm [Nonempty ι] (X : Matrix ι ι ℂ) (z : M) :
    commutantAverage φ (φ X * z) = commutantAverage φ (z * φ X) := by
  refine sub_eq_zero.1 (eq_zero_of_trace_star_mul_self_re_le_zero (le_of_eq ?_))
  rw [← map_sub, ← commutantAverage_star, tr_commutantAverage_mul,
    commutantAverage_of_commute φ (commute_commutantAverage φ _)]
  rw [← Complex.zero_re]
  congr 1
  have hw : ∀ w : M, (∀ Y, Commute (φ Y) w) → tr (star (φ X * z - z * φ X) * w) = 0 := by
    intro w hw
    rw [star_sub, star_mul, star_mul, sub_mul, map_sub, sub_eq_zero, ← map_star,
      mul_assoc (star z), (hw _).eq, ← mul_assoc, tr_mul_comm (star z * w), ← mul_assoc]
  exact hw _ (commute_commutantAverage φ _)

/-- The average contracts the norm of the trace. -/
theorem norm_toL2_commutantAverage_le [Nonempty ι] (z : M) :
    ‖toL2 (commutantAverage φ z)‖ ≤ ‖toL2 z‖ := by
  have h : ‖toL2 (commutantAverage φ z)‖ ^ 2 =
      (⟪toL2 z, toL2 (commutantAverage φ z)⟫_ℂ).re := by
    rw [norm_toL2_sq, inner_toL2, ← commutantAverage_star, tr_commutantAverage_mul,
      commutantAverage_of_commute φ (commute_commutantAverage φ _)]
  have h2 := (Complex.re_le_norm _).trans (norm_inner_le_norm (toL2 z)
    (toL2 (commutantAverage φ z)) (𝕜 := ℂ))
  rw [← h, sq] at h2
  rcases (norm_nonneg (toL2 (commutantAverage φ z))).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right h2 h0

/-- The average of a conjugate of `y` is near that of `y` if the conjugating element is near the
matrix algebra. -/
theorem norm_toL2_commutantAverage_conj_sub_le [Nonempty ι] {u : M} (hu : u ∈ unitary M) (y : M)
    (X : Matrix ι ι ℂ) :
    ‖toL2 (commutantAverage φ (u * y * star u) - commutantAverage φ y)‖ ≤
      2 * ‖y‖ * ‖toL2 (u - φ X)‖ := by
  set E := commutantAverage φ with hE
  have h : E (u * y * star u) - E y =
      E ((u - φ X) * (y * star u)) + E (y * star u * (φ X - u)) := by
    rw [sub_mul, map_sub, hE, commutantAverage_map_mul_comm, ← hE, mul_sub, map_sub,
      mul_assoc y (star u) u, Unitary.star_mul_self_of_mem hu, mul_one, mul_assoc u]
    abel
  rw [h, map_add]
  have hn : ‖y * star u‖ = ‖y‖ := CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu)
  refine (norm_add_le _ _).trans ?_
  rw [show 2 * ‖y‖ * ‖toL2 (u - φ X)‖ =
    ‖toL2 (u - φ X)‖ * ‖y‖ + ‖y‖ * ‖toL2 (u - φ X)‖ by ring]
  refine add_le_add ((norm_toL2_commutantAverage_le φ _).trans
    ((norm_toL2_mul_le' _ _).trans_eq (by rw [hn])))
    ((norm_toL2_commutantAverage_le φ _).trans ((norm_toL2_mul_le _ _).trans_eq ?_))
  rw [hn, ← neg_sub u, map_neg, norm_neg]

/-- The trace is multiplicative on a matrix algebra and its commutant. -/
theorem tr_map_mul_of_commute [Nonempty ι] {w : M} (hw : ∀ X, Commute (φ X) w)
    (X : Matrix ι ι ℂ) : tr (φ X * w) = (Fintype.card ι : ℂ)⁻¹ * X.trace * tr w := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := Subfactor.MatrixProjection.eq_smul_trace
    (φ := (tr (M := M)).comp ((LinearMap.mulRight ℂ w).comp φ.toAlgHom.toLinearMap))
    (fun A B => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom,
        LinearMap.mulRight_apply, map_mul]
      rw [mul_assoc, (hw B).eq, ← mul_assoc, tr_mul_comm (φ A * w), ← mul_assoc]) i
  have h1 := h 1
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom,
    LinearMap.mulRight_apply, map_one, one_mul, Matrix.trace_one] at h h1
  rw [h, h1]
  field_simp

/-- The coefficients carry the whole mass of an element. -/
theorem sum_norm_toL2_commutantCoeff_sq [Nonempty ι] (y : M) :
    ∑ a, ∑ b, ‖toL2 (commutantCoeff φ a b y)‖ ^ 2 =
      (Fintype.card ι : ℝ) * ‖toL2 y‖ ^ 2 := by
  have h : ∀ a b, star (commutantCoeff φ a b y) * commutantCoeff φ a b y =
      ∑ r, φ (single r b 1) * (star y * φ (single a a 1) * y) * φ (single b r 1) := fun a b => by
    simp only [commutantCoeff, star_sum, star_mul, star_map_single, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single r (fun s _ hs => ?_) (by simp)]
    · rw [show φ (single r b 1) * (star y * φ (single a r 1)) *
          (φ (single r a 1) * y * φ (single b r 1)) = φ (single r b 1) *
            (star y * (φ (single a r 1) * φ (single r a 1)) * y) * φ (single b r 1) by
        simp only [mul_assoc], map_single_mul_map_single, if_pos rfl]
    · rw [show φ (single r b 1) * (star y * φ (single a r 1)) *
          (φ (single s a 1) * y * φ (single b s 1)) = φ (single r b 1) *
            (star y * (φ (single a r 1) * φ (single s a 1)) * y) * φ (single b s 1) by
        simp only [mul_assoc], map_single_mul_map_single, if_neg (Ne.symm hs)]
      simp
  have h2 : ∑ a, ∑ b, tr (star (commutantCoeff φ a b y) * commutantCoeff φ a b y) =
      (Fintype.card ι : ℂ) * tr (star y * y) := by
    simp only [h, map_sum]
    have h3 : ∀ a b r, tr (φ (single r b 1) * (star y * φ (single a a 1) * y) *
        φ (single b r 1)) = tr (star y * φ (single a a 1) * y * φ (single b b 1)) := fun a b r => by
      rw [mul_assoc, tr_mul_comm, mul_assoc, map_single_mul_map_single, if_pos rfl]
    simp only [h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← map_sum]
    simp [← Finset.sum_mul, ← Finset.mul_sum, sum_single_one, sum_map_single]
  simp only [norm_toL2_sq, ← Complex.re_sum, h2, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero]

end Canon.FiniteVonNeumannAlgebra

import Canon.RepresentationTheory.Modular.LusztigConjecture
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions

open Polynomial

namespace RT.Witnesses.RepresentationTheory.Modular.LusztigConjecture

/-- The grading of `ℚ[X]` with `X` in degree `w`: the `n`-th piece is spanned by the monomials
`X^m` with `w m = n`. -/
def grading (w : ℕ) (n : ℤ) : AddSubgroup ℚ[X] where
  carrier := {f | ∀ m, f.coeff m ≠ 0 → (w : ℤ) * m = n}
  zero_mem' := fun m h => absurd (coeff_zero m) h
  add_mem' := by
    intro f g hf hg m h
    rw [coeff_add] at h
    by_cases h' : f.coeff m = 0
    · rw [h', zero_add] at h
      exact hg m h
    · exact hf m h'
  neg_mem' := by
    intro f hf m h
    rw [coeff_neg, neg_ne_zero] at h
    exact hf m h

theorem mem_grading (w : ℕ) (n : ℤ) (f : ℚ[X]) :
    f ∈ grading w n ↔ ∀ m, f.coeff m ≠ 0 → (w : ℤ) * m = n := Iff.rfl

/-- `S_k = ℚ[α]`, as a type synonym of `ℚ[X]` (`X = α`) carrying the `S_k^W`-action. -/
def Sk : Type := ℚ[X]

noncomputable instance : AddCommGroup Sk := inferInstanceAs (AddCommGroup ℚ[X])

/-- `f ∈ S_k^W = ℚ[X]` (`X = α²`) acts on `S_k` by multiplication with `f(α²)`. -/
noncomputable instance : Module ℚ[X] Sk :=
  letI : Module ℚ[X] Sk := inferInstanceAs (Module ℚ[X] ℚ[X])
  Module.compHom Sk (expand ℚ 2 : ℚ[X] →ₐ[ℚ] ℚ[X]).toRingHom

/-- The grading of `S_k^W = ℚ[α²]`: `α²` in degree `4`. -/
def gradingInv (n : ℤ) : AddSubgroup ℚ[X] := grading 4 n

/-- The grading of `S_k = ℚ[α]`: `α` in degree `2`. -/
def gradingSk (n : ℤ) : AddSubgroup Sk := grading 2 n

/-- `(f, g) ↦ f(α²) + α g(α²)`. -/
noncomputable def combine (v : Fin 2 → ℚ[X]) : ℚ[X] := expand ℚ 2 (v 0) + X * expand ℚ 2 (v 1)

/-- `p ↦ (f, g)` with `p = f(α²) + α g(α²)`: the even and the odd part of `p`. -/
noncomputable def split (p : ℚ[X]) : Fin 2 → ℚ[X] := ![contract 2 p, contract 2 (divX p)]

/-- Coefficients of `f(α²) + α g(α²)` in even degree. -/
theorem coeff_combine_even (v : Fin 2 → ℚ[X]) (j : ℕ) :
    (combine v).coeff (2 * j) = (v 0).coeff j := by
  rw [combine, coeff_add, coeff_expand two_pos, if_pos (dvd_mul_right 2 j),
    Nat.mul_div_cancel_left j two_pos]
  rcases j with _ | j
  · rw [mul_zero, coeff_X_mul_zero, add_zero]
  · rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, coeff_X_mul, coeff_expand two_pos,
      if_neg (by omega), add_zero]

/-- Coefficients of `f(α²) + α g(α²)` in odd degree. -/
theorem coeff_combine_odd (v : Fin 2 → ℚ[X]) (j : ℕ) :
    (combine v).coeff (2 * j + 1) = (v 1).coeff j := by
  rw [combine, coeff_add, coeff_X_mul, coeff_expand two_pos, coeff_expand two_pos,
    if_neg (by omega), if_pos (dvd_mul_right 2 j), Nat.mul_div_cancel_left j two_pos, zero_add]

theorem coeff_split_zero (p : ℚ[X]) (j : ℕ) : (split p 0).coeff j = p.coeff (2 * j) := by
  rw [split, Matrix.cons_val_zero, coeff_contract two_ne_zero, mul_comm]

theorem coeff_split_one (p : ℚ[X]) (j : ℕ) : (split p 1).coeff j = p.coeff (2 * j + 1) := by
  rw [split, Matrix.cons_val_one, Matrix.cons_val_fin_one, coeff_contract two_ne_zero,
    coeff_divX, mul_comm]

theorem split_combine (v : Fin 2 → ℚ[X]) : split (combine v) = v := by
  funext i
  fin_cases i <;> ext j
  · rw [Fin.zero_eta, coeff_split_zero, coeff_combine_even]
  · rw [Fin.mk_one, coeff_split_one, coeff_combine_odd]

theorem combine_split (p : ℚ[X]) : combine (split p) = p := by
  ext k
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [coeff_combine_even, coeff_split_zero]
  · rw [coeff_combine_odd, coeff_split_one]

theorem combine_add (v w : Fin 2 → ℚ[X]) : combine (v + w) = combine v + combine w := by
  simp only [combine, Pi.add_apply, map_add]
  ring

theorem combine_smul (f : ℚ[X]) (v : Fin 2 → ℚ[X]) :
    combine (f • v) = expand ℚ 2 f * combine v := by
  simp only [combine, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

/-- The coordinates of `S_k` over `S_k^W`: `p = f(α²) + α g(α²)` goes to `(f, g)`. -/
noncomputable def coords : Sk ≃ₗ[ℚ[X]] (Fin 2 → ℚ[X]) :=
  LinearEquiv.symm
  { toFun := fun v => (combine v : Sk)
    map_add' := combine_add
    map_smul' := fun f v => combine_smul f v
    invFun := fun p => split p
    left_inv := split_combine
    right_inv := combine_split }

/-- The grading law for the decomposition `p = f(α²) + α g(α²)`. -/
theorem mem_grading_iff_split (n : ℤ) (p : ℚ[X]) :
    p ∈ grading 2 n ↔ ∀ i, split p i ∈ grading 4 (n - (![0, 2] : Fin 2 → ℤ) i) := by
  simp only [Fin.forall_fin_two, mem_grading, coeff_split_zero, coeff_split_one, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · intro h
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · have := h _ hm
      push_cast at this
      omega
    · have := h _ hm
      push_cast at this
      omega
  · rintro ⟨h0, h1⟩ k hk
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · have := h0 j hk
      push_cast
      omega
    · have := h1 j hk
      push_cast
      omega

/-- `S_k = ℚ[α]` (`α` in degree `2`) as a free graded module over `S_k^W = ℚ[α²]` (`α²` in degree
`4`), with homogeneous basis `{1, α}` in degrees `0` and `2`: `S = S^W ⊕ α S^W`, so
`S_k ≅ S_k^W ⊕ S_k^W(2)`.

AJS §15.11, p. 203, defines a graded module that is free with a homogeneous basis, each basis
element carrying a degree. That page gives only this general definition; this module is not in
AJS. It applies the definition with the graded polynomial ring `S_k^W` in the role of `S_k`: the
rank-one case of Chevalley's theorem that `S` is free over `S^W`. -/
noncomputable def invariantsGradedBasis : GradedBasis (Fin 2) gradingInv gradingSk where
  basis := Module.Basis.ofEquivFun coords
  degree := ![0, 2]
  mem_iff n p := mem_grading_iff_split n p

/-- `α` is homogeneous of degree `2` in `S_k`, and `α²` of degree `4` in `S_k^W`. -/
theorem X_mem_grading : (X : ℚ[X]) ∈ gradingSk 2 ∧ (X : ℚ[X]) ∈ gradingInv 4 := by
  constructor <;> intro m hm <;> rw [coeff_X] at hm <;> split_ifs at hm with h <;>
    first | exact absurd rfl hm | (subst h; norm_num)

/-- The graded rank of `S_k` over `S_k^W` is `1 + t⁻²`. -/
theorem invariantsGradedBasis_gradedRank :
    invariantsGradedBasis.gradedRank = 1 + LaurentPolynomial.T (-2) := by
  simp [GradedBasis.gradedRank, invariantsGradedBasis, Fin.sum_univ_two, LaurentPolynomial.T_zero]

end RT.Witnesses.RepresentationTheory.Modular.LusztigConjecture

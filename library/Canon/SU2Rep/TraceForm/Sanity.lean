import Canon.SU2Rep.TraceForm
import Canon.Lemmas.SU2Rep.Coordinates

/-!
# Tests for the trace form and the standard generators of `su(2)`

* Pauli matrices: their entries, that they are Hermitian, traceless involutions with
  `σ₁ σ₂ = i σ₃`, and that none of them lies in `su(2)`.
* The trace form: it is the trace of the product, its value in coordinates, symmetry, invariance
  under the bracket, negative definiteness, and the positive definite form `-Tr (X Y)`.
* The standard generators: their entries, the brackets `[T_a, T_b] = ∑ ε_{abc} T_c`, the values
  `Tr (T_a T_b) = -δ_{ab} / 2`, that they are a basis of `su(2)`, and the coordinates of a matrix
  in this basis. The matrices `-i σ_a`, without the factor `1 / 2`, fail the bracket relations.
-/

namespace SU2Rep

open Matrix Complex

/-! ### The Pauli matrices -/

/-- The first Pauli matrix. -/
theorem pauliMatrix_zero : pauliMatrix 0 = !![0, 1; 1, 0] := rfl

/-- The second Pauli matrix. -/
theorem pauliMatrix_one : pauliMatrix 1 = !![0, -I; I, 0] := rfl

/-- The third Pauli matrix. -/
theorem pauliMatrix_two : pauliMatrix 2 = !![1, 0; 0, -1] := rfl

/-- Each Pauli matrix is Hermitian. -/
theorem pauliMatrix_conjTranspose (a : Fin 3) : (pauliMatrix a)ᴴ = pauliMatrix a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMatrix]

/-- Each Pauli matrix has trace zero. -/
theorem pauliMatrix_trace (a : Fin 3) : (pauliMatrix a).trace = 0 := by
  fin_cases a <;> simp [pauliMatrix, trace_fin_two]

/-- Each Pauli matrix squares to the identity. -/
theorem pauliMatrix_mul_self (a : Fin 3) : pauliMatrix a * pauliMatrix a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The product rule `σ₁ σ₂ = i σ₃`, which fixes the sign of `σ₂`. -/
theorem pauliMatrix_zero_mul_one : pauliMatrix 0 * pauliMatrix 1 = I • pauliMatrix 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Pauli matrices anticommute: `σ₁ σ₂ = -σ₂ σ₁`. -/
theorem pauliMatrix_zero_mul_one_anticomm :
    pauliMatrix 0 * pauliMatrix 1 = -(pauliMatrix 1 * pauliMatrix 0) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- No Pauli matrix lies in `su(2)`: they are Hermitian, not skew-Hermitian. -/
theorem pauliMatrix_not_mem (a : Fin 3) : pauliMatrix a ∉ su2 := by
  rintro ⟨h, -⟩
  rw [pauliMatrix_conjTranspose] at h
  have h2 : pauliMatrix a * pauliMatrix a = 0 := by
    have h3 : pauliMatrix a = 0 := by
      have h4 : (2 : ℂ) • pauliMatrix a = 0 := by
        rw [two_smul]
        nth_rewrite 2 [h]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp h4).resolve_left two_ne_zero
    rw [h3, mul_zero]
  rw [pauliMatrix_mul_self] at h2
  exact one_ne_zero h2

/-! ### The trace form -/

/-- The trace form is the trace of the product: the trace of `X * Y` is the real number
`traceForm X Y`. -/
theorem traceForm_apply (X Y : su2) :
    ((traceForm X Y : ℝ) : ℂ) =
      Matrix.trace ((X : Matrix (Fin 2) (Fin 2) ℂ) * (Y : Matrix (Fin 2) (Fin 2) ℂ)) := by
  obtain ⟨a, b, c, hX⟩ := mem_su2_iff_exists.mp X.2
  obtain ⟨a', b', c', hY⟩ := mem_su2_iff_exists.mp Y.2
  have h : Matrix.trace ((X : Matrix (Fin 2) (Fin 2) ℂ) * (Y : Matrix (Fin 2) (Fin 2) ℂ)) =
      ((-2 * (a * a' + b * b' + c * c') : ℝ) : ℂ) := by
    rw [hX, hY, su2Mat_mul]
    simp [su2Mat, trace_fin_two]
    ring
  change (((Matrix.trace ((X : Matrix (Fin 2) (Fin 2) ℂ) * (Y : Matrix (Fin 2) (Fin 2) ℂ))).re : ℝ) : ℂ)
    = _
  rw [h, Complex.ofReal_re]

/-- The trace form in coordinates: on the matrices `!![a i, b + c i; -b + c i, -a i]` it is
`-2` times the dot product of the coordinate vectors. -/
theorem traceForm_su2Mat (a b c a' b' c' : ℝ) :
    traceForm ⟨su2Mat a b c, su2Mat_mem a b c⟩ ⟨su2Mat a' b' c', su2Mat_mem a' b' c'⟩ =
      -2 * (a * a' + b * b' + c * c') := by
  change (Matrix.trace (su2Mat a b c * su2Mat a' b' c')).re = _
  rw [su2Mat_mul]
  simp [su2Mat, trace_fin_two]
  ring

/-- The trace form is symmetric. -/
theorem traceForm_comm (X Y : su2) : traceForm X Y = traceForm Y X := by
  change (Matrix.trace ((X : Matrix (Fin 2) (Fin 2) ℂ) * (Y : Matrix (Fin 2) (Fin 2) ℂ))).re =
    (Matrix.trace ((Y : Matrix (Fin 2) (Fin 2) ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ))).re
  rw [trace_mul_comm]

/-- The bracket `Z X - X Z` of two matrices of `su(2)` lies in `su(2)`. -/
theorem commutator_mem_su2 (Z X : su2) :
    (Z : Matrix (Fin 2) (Fin 2) ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ) -
      (X : Matrix (Fin 2) (Fin 2) ℂ) * (Z : Matrix (Fin 2) (Fin 2) ℂ) ∈ su2 := by
  obtain ⟨hZ1, -⟩ := Z.2
  obtain ⟨hX1, -⟩ := X.2
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hX1, hZ1]
    simp
  · rw [trace_sub, trace_mul_comm, sub_self]

/-- The trace form is invariant under the adjoint action:
`Tr ([Z, X] Y) + Tr (X [Z, Y]) = 0`. -/
theorem traceForm_invariant (X Y Z : su2) :
    traceForm ⟨_, commutator_mem_su2 Z X⟩ Y + traceForm X ⟨_, commutator_mem_su2 Z Y⟩ = 0 := by
  change (Matrix.trace (((Z : Matrix (Fin 2) (Fin 2) ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ) -
      (X : Matrix (Fin 2) (Fin 2) ℂ) * (Z : Matrix (Fin 2) (Fin 2) ℂ)) *
      (Y : Matrix (Fin 2) (Fin 2) ℂ))).re +
    (Matrix.trace ((X : Matrix (Fin 2) (Fin 2) ℂ) * ((Z : Matrix (Fin 2) (Fin 2) ℂ) *
      (Y : Matrix (Fin 2) (Fin 2) ℂ) - (Y : Matrix (Fin 2) (Fin 2) ℂ) *
      (Z : Matrix (Fin 2) (Fin 2) ℂ)))).re = 0
  rw [← Complex.add_re, ← trace_add]
  have h : ((Z : Matrix (Fin 2) (Fin 2) ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ) -
      (X : Matrix (Fin 2) (Fin 2) ℂ) * (Z : Matrix (Fin 2) (Fin 2) ℂ)) *
      (Y : Matrix (Fin 2) (Fin 2) ℂ) + (X : Matrix (Fin 2) (Fin 2) ℂ) *
      ((Z : Matrix (Fin 2) (Fin 2) ℂ) * (Y : Matrix (Fin 2) (Fin 2) ℂ) -
      (Y : Matrix (Fin 2) (Fin 2) ℂ) * (Z : Matrix (Fin 2) (Fin 2) ℂ)) =
      (Z : Matrix (Fin 2) (Fin 2) ℂ) * ((X : Matrix (Fin 2) (Fin 2) ℂ) *
      (Y : Matrix (Fin 2) (Fin 2) ℂ)) - ((X : Matrix (Fin 2) (Fin 2) ℂ) *
      (Y : Matrix (Fin 2) (Fin 2) ℂ)) * (Z : Matrix (Fin 2) (Fin 2) ℂ) := by
    noncomm_ring
  rw [h, trace_sub, trace_mul_comm, sub_self, Complex.zero_re]

/-- The trace form is negative definite. -/
theorem traceForm_self_neg {X : su2} (hX : X ≠ 0) : traceForm X X < 0 := by
  obtain ⟨X, hX'⟩ := X
  obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.mp hX'
  rw [traceForm_su2Mat]
  have hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := fun h =>
    hX (Subtype.ext (su2Mat_eq_zero_iff.mpr h))
  by_contra hcon
  rw [not_lt] at hcon
  apply hne
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]

/-- The negative of the trace form is a positive definite inner product. -/
theorem neg_traceForm_self_pos {X : su2} (hX : X ≠ 0) : 0 < (-traceForm) X X := by
  rw [LinearMap.neg_apply, LinearMap.neg_apply]
  exact neg_pos.mpr (traceForm_self_neg hX)

/-- The trace form itself is not an inner product: its value on the matrix `diag(i, -i)` of
`su(2)` is `-2`. -/
theorem traceForm_diag :
    traceForm ⟨su2Mat 1 0 0, su2Mat_mem 1 0 0⟩ ⟨su2Mat 1 0 0, su2Mat_mem 1 0 0⟩ = -2 := by
  rw [traceForm_su2Mat]
  norm_num

/-! ### The standard generators -/

/-- The first generator is `-(i / 2) σ₁`. -/
theorem standardGenerator_zero :
    (standardGenerator 0 : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -(I / 2); -(I / 2), 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [standardGenerator, pauliMatrix]

/-- The second generator is `-(i / 2) σ₂`, a real matrix. -/
theorem standardGenerator_one :
    (standardGenerator 1 : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -(1 / 2); 1 / 2, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [standardGenerator, pauliMatrix] <;>
    rw [div_mul_eq_mul_div, Complex.I_mul_I] <;> norm_num

/-- The third generator is `-(i / 2) σ₃`. -/
theorem standardGenerator_two :
    (standardGenerator 2 : Matrix (Fin 2) (Fin 2) ℂ) = !![-(I / 2), 0; 0, I / 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [standardGenerator, pauliMatrix]

/-- The generators in the coordinates `!![a i, b + c i; -b + c i, -a i]` of `su(2)`. -/
theorem standardGenerator_eq_su2Mat :
    (standardGenerator 0 : Matrix (Fin 2) (Fin 2) ℂ) = su2Mat 0 0 (-(1 / 2)) ∧
    (standardGenerator 1 : Matrix (Fin 2) (Fin 2) ℂ) = su2Mat 0 (-(1 / 2)) 0 ∧
    (standardGenerator 2 : Matrix (Fin 2) (Fin 2) ℂ) = su2Mat (-(1 / 2)) 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [standardGenerator_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [su2Mat] <;> ring
  · rw [standardGenerator_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [su2Mat]
  · rw [standardGenerator_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [su2Mat] <;> ring

/-- The bracket `[T₁, T₂] = T₃`. -/
theorem standardGenerator_bracket_zero_one :
    (standardGenerator 0 : Matrix (Fin 2) (Fin 2) ℂ) * (standardGenerator 1).1 -
      (standardGenerator 1).1 * (standardGenerator 0).1 = (standardGenerator 2).1 := by
  obtain ⟨h0, h1, h2⟩ := standardGenerator_eq_su2Mat
  rw [h0, h1, h2, su2Mat_mul, su2Mat_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2Mat] <;> ring

/-- The bracket `[T₂, T₃] = T₁`. -/
theorem standardGenerator_bracket_one_two :
    (standardGenerator 1 : Matrix (Fin 2) (Fin 2) ℂ) * (standardGenerator 2).1 -
      (standardGenerator 2).1 * (standardGenerator 1).1 = (standardGenerator 0).1 := by
  obtain ⟨h0, h1, h2⟩ := standardGenerator_eq_su2Mat
  rw [h0, h1, h2, su2Mat_mul, su2Mat_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2Mat] <;> ring

/-- The bracket `[T₃, T₁] = T₂`. -/
theorem standardGenerator_bracket_two_zero :
    (standardGenerator 2 : Matrix (Fin 2) (Fin 2) ℂ) * (standardGenerator 0).1 -
      (standardGenerator 0).1 * (standardGenerator 2).1 = (standardGenerator 1).1 := by
  obtain ⟨h0, h1, h2⟩ := standardGenerator_eq_su2Mat
  rw [h0, h1, h2, su2Mat_mul, su2Mat_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2Mat] <;> ring

/-- The values of the trace form on the generators: `Tr (T_a T_b) = -δ_{ab} / 2`. -/
theorem traceForm_standardGenerator (a b : Fin 3) :
    traceForm (standardGenerator a) (standardGenerator b) = if a = b then -(1 / 2) else 0 := by
  obtain ⟨h0, h1, h2⟩ := standardGenerator_eq_su2Mat
  have e0 : standardGenerator 0 = ⟨su2Mat 0 0 (-(1 / 2)), su2Mat_mem _ _ _⟩ := Subtype.ext h0
  have e1 : standardGenerator 1 = ⟨su2Mat 0 (-(1 / 2)) 0, su2Mat_mem _ _ _⟩ := Subtype.ext h1
  have e2 : standardGenerator 2 = ⟨su2Mat (-(1 / 2)) 0 0, su2Mat_mem _ _ _⟩ := Subtype.ext h2
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2, traceForm_su2Mat] <;>
    norm_num <;> decide

/-- Every matrix of `su(2)` is a real combination of the generators, with coefficients
`-2 Tr (X T_a)`. -/
theorem eq_sum_standardGenerator (X : su2) :
    X = ∑ a, (-2 * traceForm X (standardGenerator a)) • standardGenerator a := by
  obtain ⟨h0, h1, h2⟩ := standardGenerator_eq_su2Mat
  have e0 : standardGenerator 0 = ⟨su2Mat 0 0 (-(1 / 2)), su2Mat_mem _ _ _⟩ := Subtype.ext h0
  have e1 : standardGenerator 1 = ⟨su2Mat 0 (-(1 / 2)) 0, su2Mat_mem _ _ _⟩ := Subtype.ext h1
  have e2 : standardGenerator 2 = ⟨su2Mat (-(1 / 2)) 0 0, su2Mat_mem _ _ _⟩ := Subtype.ext h2
  obtain ⟨X, hX'⟩ := X
  obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.mp hX'
  rw [Fin.sum_univ_three, e0, e1, e2, traceForm_su2Mat, traceForm_su2Mat, traceForm_su2Mat]
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_smul, smul_su2Mat]
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2Mat] <;> ring

/-- The generators are linearly independent over `ℝ`. -/
theorem standardGenerator_linearIndependent : LinearIndependent ℝ standardGenerator := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have h := congrArg (fun X => traceForm X (standardGenerator a)) hg
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_zero,
    LinearMap.zero_apply, traceForm_standardGenerator, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  linarith

/-- The generators span `su(2)`. -/
theorem standardGenerator_span : Submodule.span ℝ (Set.range standardGenerator) = ⊤ := by
  rw [eq_top_iff]
  intro X _
  rw [eq_sum_standardGenerator X]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))

/-- The generators form a real basis of `su(2)`, which therefore has dimension three. -/
theorem finrank_su2_eq_card_standardGenerator : Module.finrank ℝ su2 = 3 := by
  rw [Module.finrank_eq_card_basis (Module.Basis.mk standardGenerator_linearIndependent
    standardGenerator_span.ge), Fintype.card_fin]

/-- The matrices `-i σ_a`, the generators without the factor `1 / 2`, lie in `su(2)` but fail the
bracket relation: `[-i σ₁, -i σ₂] = 2 (-i σ₃)`, which is not `-i σ₃`. -/
theorem bracket_neg_I_smul_pauliMatrix :
    ((-I) • pauliMatrix 0) * ((-I) • pauliMatrix 1) -
        ((-I) • pauliMatrix 1) * ((-I) • pauliMatrix 0) = (2 : ℂ) • ((-I) • pauliMatrix 2) ∧
      (2 : ℂ) • ((-I) • pauliMatrix 2) ≠ (-I) • pauliMatrix 2 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMatrix] <;> ring_nf
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [pauliMatrix] at h00

end SU2Rep

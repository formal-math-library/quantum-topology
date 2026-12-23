/-
Tests for the Rokhlin value of an even unimodular integral form.
-/
import Canon.Lemmas.Links2.IntegralForm.Unimodular
import Canon.LinearAlgebra.BilinearForm.LatticeSignature.Sanity
import Canon.Published2.IntegralForm.RokhlinValue

/-!
# Tests for the Rokhlin value

The form `E₈`, which bounds the Poincaré sphere, has the value `1`, and the hyperbolic plane has the
value `0`.  The sum of eight forms `(1)` is not even and the sum of eight forms `(2)` is not
unimodular: they have the signature eight and no value.  The value is unique, it is additive, and it
does not change with the sign of the form.
-/

namespace Published2.IntegralForm.RokhlinValueSanity

open Matrix Module LinearMap.BilinForm.LatticeSignatureSanity

/-- Evenness by matrices: a symmetric form is even exactly when its Gram matrix in a basis has an
even diagonal. -/
theorem forall_even_iff {V : Type*} [AddCommGroup V] {ι : Type*} (b : Basis ι ℤ V)
    {B : LinearMap.BilinForm ℤ V} (hB : B.IsSymm) :
    (∀ x, Even (B x x)) ↔ ∀ i, Even (B (b i) (b i)) := by
  refine ⟨fun h i => h _, fun h x => ?_⟩
  have hadd : ∀ x y, Even (B x x) → Even (B y y) → Even (B (x + y) (x + y)) := by
    intro x y hx hy
    have h1 : B (x + y) (x + y) = B x x + B y y + 2 * B x y := by
      have h2 : B y x = B x y := hB.eq y x
      simp only [map_add, LinearMap.add_apply, h2]
      ring
    rw [h1]
    exact (hx.add hy).add (even_two_mul _)
  have hx : x ∈ Submodule.span ℤ (Set.range b) := b.mem_span x
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact h i
  | zero => simp
  | add y z _ _ hy hz => exact hadd y z hy hz
  | smul n y _ hy =>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact (hy.mul_left n).mul_left n

/-- The form with a symmetric Gram matrix `M` in the standard basis, in the terms of the matrix: the
diagonal is even, the determinant is `1` or `-1`, and the signature is `8 k`. -/
theorem isRokhlinValue_toBilin'_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : M.IsSymm) (μ : ZMod 2) :
    IsRokhlinValue (Matrix.toBilin' M) μ ↔ (∀ i, Even (M i i)) ∧ IsUnit M.det ∧
      ∃ k : ℤ, (M.map (Int.cast : ℤ → ℝ)).signature = 8 * k ∧ (k : ZMod 2) = μ := by
  have hs := Matrix.isSymm_toBilin' hM
  rw [IsRokhlinValue, forall_even_iff (Pi.basisFun ℤ ι) hs,
    bijective_toBilin'_iff, latticeSignature_toBilin' hM]
  simp [hs]

/-- Example: the form `E₈` has the Rokhlin value `1`, that of the Poincaré sphere. -/
theorem isRokhlinValue_E₈ : IsRokhlinValue (Matrix.toBilin' CartanMatrix.E₈) 1 := by
  refine (isRokhlinValue_toBilin'_iff CartanMatrix.E₈_isSymm 1).2 ⟨?_, ?_, 1, ?_, rfl⟩
  · decide
  · simp [CartanMatrix.E₈_det]
  · rw [CartanMatrix.signature_map_E₈, mul_one]

/-- Example: the hyperbolic plane has the Rokhlin value `0`, that of the 3-sphere. -/
theorem isRokhlinValue_hyperbolic : IsRokhlinValue (Matrix.toBilin' !![(0 : ℤ), 1; 1, 0]) 0 := by
  obtain ⟨h1, h2, h3⟩ := latticeSignature_hyperbolic
  refine ⟨h1, (forall_even_iff (Pi.basisFun ℤ (Fin 2)) h1).2 ?_,
    (bijective_iff_isUnit_det_toMatrix (Pi.basisFun ℤ (Fin 2)) _).2 (by simp [h2]), 0,
    by simp [h3], rfl⟩
  intro i
  fin_cases i <;> simp [Matrix.toBilin'_apply]

/-- Non-example: the sum of eight forms `(1)` is unimodular of signature eight, but it is not even,
and it has no Rokhlin value. -/
theorem not_isRokhlinValue_one (μ : ZMod 2) :
    ¬ IsRokhlinValue (Matrix.toBilin' (1 : Matrix (Fin 8) (Fin 8) ℤ)) μ := fun h => by
  have := ((isRokhlinValue_toBilin'_iff isSymm_one μ).1 h).1 0
  simp at this

/-- Non-example: the sum of eight forms `(2)` is even of signature eight, but it is not unimodular,
and it has no Rokhlin value. -/
theorem not_isRokhlinValue_two (μ : ZMod 2) :
    ¬ IsRokhlinValue (Matrix.toBilin' (diagonal fun _ : Fin 8 => (2 : ℤ))) μ := fun h => by
  have := ((isRokhlinValue_toBilin'_iff (isSymm_diagonal _) μ).1 h).2.1
  rw [det_diagonal, Int.isUnit_iff] at this
  norm_num at this

/-- The value of a form is unique. -/
theorem eq_of_isRokhlinValue {V : Type*} [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V]
    {B : LinearMap.BilinForm ℤ V} {μ ν : ZMod 2} (h : IsRokhlinValue B μ) (h' : IsRokhlinValue B ν) :
    μ = ν := by
  obtain ⟨-, -, -, k, hk, rfl⟩ := h
  obtain ⟨-, -, -, l, hl, rfl⟩ := h'
  have : k = l := by omega
  rw [this]

/-- The value does not change with the sign of the form, hence with the orientation. -/
theorem isRokhlinValue_neg {V : Type*} [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V]
    {B : LinearMap.BilinForm ℤ V} {μ : ZMod 2} (h : IsRokhlinValue B μ) : IsRokhlinValue (-B) μ := by
  obtain ⟨h1, h2, h3, k, hk, rfl⟩ := h
  refine ⟨h1.neg, fun x => (h2 x).neg, (Equiv.neg _).bijective.comp h3, -k, ?_, ?_⟩
  · rw [latticeSignature_neg, hk, mul_neg]
  · rw [Int.cast_neg, ZMod.neg_eq_self_mod_two]

/-- The value is additive under orthogonal sums. -/
theorem isRokhlinValue_fromBlocks {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {A : Matrix m m ℤ} {D : Matrix n n ℤ} {μ ν : ZMod 2}
    (hA : A.IsSymm) (hD : D.IsSymm) (h : IsRokhlinValue (Matrix.toBilin' A) μ)
    (h' : IsRokhlinValue (Matrix.toBilin' D) ν) :
    IsRokhlinValue (Matrix.toBilin' (Matrix.fromBlocks A 0 0 D)) (μ + ν) := by
  have hAD : (Matrix.fromBlocks A 0 0 D).IsSymm := IsSymm.fromBlocks hA (by simp) hD
  obtain ⟨a1, a2, k, a3, rfl⟩ := (isRokhlinValue_toBilin'_iff hA μ).1 h
  obtain ⟨d1, d2, l, d3, rfl⟩ := (isRokhlinValue_toBilin'_iff hD ν).1 h'
  refine (isRokhlinValue_toBilin'_iff hAD _).2 ⟨?_, ?_, k + l, ?_, Int.cast_add k l⟩
  · rintro (i | i)
    exacts [a1 i, d1 i]
  · rw [det_fromBlocks_zero₂₁]
    exact a2.mul d2
  · rw [← latticeSignature_toBilin' hAD, latticeSignature_fromBlocks hA hD,
      latticeSignature_toBilin' hA, latticeSignature_toBilin' hD, a3, d3, mul_add]

end Published2.IntegralForm.RokhlinValueSanity

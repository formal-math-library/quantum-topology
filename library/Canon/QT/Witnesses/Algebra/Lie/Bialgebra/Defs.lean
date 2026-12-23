import Canon.Algebra.Lie.Bialgebra.Defs
import Canon.Algebra.Lie.Bialgebra.Defs.Sanity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QT.Witnesses.Algebra.Lie.Bialgebra.Defs

/-- The invariant scalar product `⟪A, B⟫ = tr(AB) - tr A · tr B` on `gl₂(ℚ)`, Drinfeld's
`(,)_𝔤 - (,)_𝔥` transported along `sl₂ × 𝔥 ≅ gl₂`. -/
def gl2Form : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  LinearMap.mk₂ ℚ (fun A B => Matrix.trace (A * B) - Matrix.trace A * Matrix.trace B)
    (fun A A' B => by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]
      ring)
    (fun c A B => by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul]
      ring)
    (fun A B B' => by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]
      ring)
    (fun c A B => by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul]
      ring)

/-- The scalar product in matrix entries. -/
theorem gl2Form_apply (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    gl2Form A B = A 0 0 * B 0 0 + A 0 1 * B 1 0 + A 1 0 * B 0 1 + A 1 1 * B 1 1 -
      (A 0 0 + A 1 1) * (B 0 0 + B 1 1) := by
  simp only [gl2Form, LinearMap.mk₂_apply, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

/-- The scalar product is symmetric. -/
theorem gl2Form_comm (A B : Matrix (Fin 2) (Fin 2) ℚ) : gl2Form A B = gl2Form B A := by
  rw [gl2Form_apply, gl2Form_apply]; ring

/-- The scalar product is nondegenerate on the left (test against the matrix units). -/
theorem gl2Form_separatingLeft : gl2Form.SeparatingLeft := by
  intro A hA
  have h00 := hA !![1, 0; 0, 0]
  have h01 := hA !![0, 1; 0, 0]
  have h10 := hA !![0, 0; 1, 0]
  have h11 := hA !![0, 0; 0, 1]
  simp only [gl2Form_apply] at h00 h01 h10 h11
  simp at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The scalar product is nondegenerate. -/
theorem gl2Form_nondegenerate : gl2Form.Nondegenerate :=
  ⟨gl2Form_separatingLeft, fun B hB =>
    gl2Form_separatingLeft B fun A => by rw [gl2Form_comm]; exact hB A⟩

/-- The scalar product is invariant, `⟪⁅A, B⁆, C⟫ = -⟪B, ⁅A, C⁆⟫`. -/
theorem gl2Form_lieInvariant : gl2Form.lieInvariant (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro A B C
  simp only [gl2Form_apply, LieRing.of_associative_ring_bracket, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- `p₁ = Im ψ₊ = span{E₁₁, E₁₂}`, the matrices with zero second row. -/
def upperRow : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {A | A 1 0 = 0 ∧ A 1 1 = 0}
  add_mem' := by
    rintro A B ⟨hA0, hA1⟩ ⟨hB0, hB1⟩
    exact ⟨by simp [hA0, hB0], by simp [hA1, hB1]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c A ⟨hA0, hA1⟩
    exact ⟨by simp [hA0], by simp [hA1]⟩
  lie_mem' := by
    rintro A B ⟨hA0, hA1⟩ ⟨hB0, hB1⟩
    constructor <;>
      simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1,
        hB0, hB1]

theorem mem_upperRow {A : Matrix (Fin 2) (Fin 2) ℚ} : A ∈ upperRow ↔ A 1 0 = 0 ∧ A 1 1 = 0 :=
  Iff.rfl

/-- `p₂ = Im ψ₋ = span{E₂₂, E₂₁}`, the matrices with zero first row. -/
def lowerRow : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {A | A 0 0 = 0 ∧ A 0 1 = 0}
  add_mem' := by
    rintro A B ⟨hA0, hA1⟩ ⟨hB0, hB1⟩
    exact ⟨by simp [hA0, hB0], by simp [hA1, hB1]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c A ⟨hA0, hA1⟩
    exact ⟨by simp [hA0], by simp [hA1]⟩
  lie_mem' := by
    rintro A B ⟨hA0, hA1⟩ ⟨hB0, hB1⟩
    constructor <;>
      simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1,
        hB0, hB1]

theorem mem_lowerRow {A : Matrix (Fin 2) (Fin 2) ℚ} : A ∈ lowerRow ↔ A 0 0 = 0 ∧ A 0 1 = 0 :=
  Iff.rfl

/-- `p₁` is isotropic. -/
theorem gl2Form_eq_zero_of_mem_upperRow {A B : Matrix (Fin 2) (Fin 2) ℚ} (hA : A ∈ upperRow)
    (hB : B ∈ upperRow) : gl2Form A B = 0 := by
  obtain ⟨hA0, hA1⟩ := mem_upperRow.mp hA
  obtain ⟨hB0, hB1⟩ := mem_upperRow.mp hB
  rw [gl2Form_apply, hA0, hA1, hB0, hB1]; ring

/-- `p₂` is isotropic. -/
theorem gl2Form_eq_zero_of_mem_lowerRow {A B : Matrix (Fin 2) (Fin 2) ℚ} (hA : A ∈ lowerRow)
    (hB : B ∈ lowerRow) : gl2Form A B = 0 := by
  obtain ⟨hA0, hA1⟩ := mem_lowerRow.mp hA
  obtain ⟨hB0, hB1⟩ := mem_lowerRow.mp hB
  rw [gl2Form_apply, hA0, hA1, hB0, hB1]; ring

/-- `gl₂ = p₁ ⊕ p₂` as modules (split a matrix into its two rows). -/
theorem isCompl_upperRow_lowerRow : IsCompl upperRow.toSubmodule lowerRow.toSubmodule := by
  constructor
  · rw [Submodule.disjoint_def]
    intro A hA hB
    obtain ⟨h10, h11⟩ : A 1 0 = 0 ∧ A 1 1 = 0 := hA
    obtain ⟨h00, h01⟩ : A 0 0 = 0 ∧ A 0 1 = 0 := hB
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> assumption
  · rw [codisjoint_iff, eq_top_iff]
    intro A _
    refine Submodule.mem_sup.mpr
      ⟨Matrix.of fun i j => if i = 0 then A i j else 0, ?_,
        Matrix.of fun i j => if i = 1 then A i j else 0, ?_, ?_⟩
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp

/-- Drinfeld's Manin triple of `b₊ ⊂ sl₂` (ICM 1986, Example 3.2): `(𝔤 × 𝔥, Im ψ₊, Im ψ₋)` for
`𝔤 = sl(2)`, with `ψ±(a) = (a, ±a_𝔥)` and scalar product `(,)_𝔤 - (,)_𝔥`, written on
`gl₂(ℚ) ≅ sl₂ × 𝔥`: the commutator Lie algebra `gl₂(ℚ)` with `⟪A, B⟫ = tr(AB) - tr A · tr B`,
`p₁ = span{E₁₁, E₁₂}` (zero second row) and `p₂ = span{E₂₂, E₂₁}` (zero first row).
See more: drinfeld-icm-1986, §3, Example 3.2.
Catalogue: qt-def-manin-triple. -/
def gl2ManinTriple : ManinTriple ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  form := gl2Form
  isSymm := ⟨gl2Form_comm⟩
  nondegenerate := gl2Form_nondegenerate
  lieInvariant := gl2Form_lieInvariant
  p₁ := upperRow
  p₂ := lowerRow
  isotropic₁ := fun _ hA _ hB => gl2Form_eq_zero_of_mem_upperRow hA hB
  isotropic₂ := fun _ hA _ hB => gl2Form_eq_zero_of_mem_lowerRow hA hB
  isCompl := isCompl_upperRow_lowerRow

/-- The triple is not abelian: `⁅E₁₁, E₁₂⁆ = E₁₂` in `p₁` (so `p₁ ≅ b₊ ≅ 𝔞𝔣𝔣(1)`). -/
theorem lie_E11_E12 :
    ⁅(!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ), (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)⁆ =
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LieRing.of_associative_ring_bracket]

/-- `⁅E₂₂, E₂₁⁆ = E₂₁` in `p₂`: the dual bracket is non-abelian, so the Lie bialgebra induced on
`p₁` is the nondegenerate two-dimensional one (Drinfeld's Example 3.1). -/
theorem lie_E22_E21 :
    ⁅(!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ), (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ)⁆ =
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LieRing.of_associative_ring_bracket]

theorem E11_mem_upperRow : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ∈ gl2ManinTriple.p₁ :=
  ⟨rfl, rfl⟩

theorem E21_mem_lowerRow : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) ∈ gl2ManinTriple.p₂ :=
  ⟨rfl, rfl⟩

end QT.Witnesses.Algebra.Lie.Bialgebra.Defs

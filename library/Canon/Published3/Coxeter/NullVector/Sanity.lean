import Canon.Coxeter.TitsCone.Sanity
import Canon.Lemmas.GarsideBaxter.Artin.Affine.Basic
import Canon.Published3.Coxeter.NullVector

/-!
# Tests for the null vector of an affine matrix

* An irreducible affine Coxeter matrix has a null vector, which spans the radical of the bilinear
  form and is fixed by the group.
* A Coxeter matrix with a positive definite form has none.
* The null vectors of the affine Cartan matrices of types `D₄` and `G₂`.
-/

namespace Published3.Coxeter.NullVectorSanity

open GarsideBaxter Matrix

section Coxeter

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

/-- An irreducible affine Coxeter matrix has a null vector. -/
theorem exists_isNullVector (hM : M.IsIrreducibleAffine) :
    ∃ δ, IsPositiveNullVector M.geometricCartanMatrix δ :=
  ⟨nullVector M, nullVector_pos hM, mulVec_nullVector⟩

/-- The null vectors are unique up to a positive factor. -/
theorem exists_eq_smul (hM : M.IsIrreducibleAffine) {δ δ' : B → ℝ}
    (h : IsPositiveNullVector M.geometricCartanMatrix δ) (h' : IsPositiveNullVector M.geometricCartanMatrix δ') :
    ∃ c : ℝ, 0 < c ∧ δ' = c • δ := by
  obtain ⟨s⟩ := hM.1.nonempty
  have h1 := eq_smul_nullVector_of_mulVec_eq_zero hM h.2 s
  have h2 := eq_smul_nullVector_of_mulVec_eq_zero hM h'.2 s
  have h3 := nullVector_pos hM s
  have h4 := h.1 s
  refine ⟨δ' s / δ s, div_pos (h'.1 s) h4, funext fun r => ?_⟩
  have h5 := congrFun h1 r
  have h6 := congrFun h2 r
  simp only [Pi.smul_apply, smul_eq_mul] at h5 h6 ⊢
  rw [h6, h5]
  field_simp

/-- The null vector spans the radical of the bilinear form. -/
theorem ker_toBilin' (hM : M.IsIrreducibleAffine) {δ : B → ℝ}
    (h : IsPositiveNullVector M.geometricCartanMatrix δ) :
    LinearMap.ker (Matrix.toBilin' M.geometricCartanMatrix) = Submodule.span ℝ {δ} := by
  obtain ⟨c, hc, rfl⟩ := exists_eq_smul hM ⟨nullVector_pos hM, mulVec_nullVector⟩ h
  rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc.ne')]
  exact ker_cartanForm_eq_span_nullVector hM

/-- The group fixes the null vector. -/
theorem titsRepresentation_apply {δ : B → ℝ} (h : IsPositiveNullVector M.geometricCartanMatrix δ)
    (w : M.Group) : M.titsRepresentation w δ = δ := by
  induction w using M.toCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left g i ih =>
    have h1 : cartanForm M (Pi.single i 1) δ = 0 := by simp [cartanForm_eq_dotProduct, h.2]
    simp [M.toCoxeterSystem_simple, titsRepresentation_simple, rootReflection_apply, ih, h1]

omit [DecidableEq B] in
/-- A positive definite form has no null vector. -/
theorem not_isNullVector_of_posDef [Nonempty B] (hM : M.geometricCartanMatrix.PosDef)
    (δ : B → ℝ) : ¬ IsPositiveNullVector M.geometricCartanMatrix δ := by
  rintro ⟨h1, h2⟩
  obtain ⟨s⟩ := ‹Nonempty B›
  have h3 := hM.dotProduct_mulVec_pos (x := δ) fun h => (h1 s).ne' (congrFun h s)
  simp [h2] at h3

end Coxeter

/-- The null vector of the affine Cartan matrix of type `D₄`. -/
theorem isNullVector_affineD₄ : IsPositiveNullVector
    (!![2, -1, -1, -1, -1; -1, 2, 0, 0, 0; -1, 0, 2, 0, 0; -1, 0, 0, 2, 0; -1, 0, 0, 0, 2] :
      Matrix (Fin 5) (Fin 5) ℤ) ![2, 1, 1, 1, 1] := by
  decide

/-- The null vector of the affine Cartan matrix of type `G₂`, which differs from that of the
transposed matrix. -/
theorem isNullVector_affineG₂ :
    IsPositiveNullVector (!![2, -1, 0; -1, 2, -1; 0, -3, 2] : Matrix (Fin 3) (Fin 3) ℤ) ![1, 2, 3] ∧
      IsPositiveNullVector (!![2, -1, 0; -1, 2, -3; 0, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ) ![1, 2, 1] := by
  decide

end Published3.Coxeter.NullVectorSanity

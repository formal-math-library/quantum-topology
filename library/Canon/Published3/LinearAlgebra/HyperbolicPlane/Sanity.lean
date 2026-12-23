/-
Tests for hyperbolic planes of alternating forms.
-/
import Canon.Published3.LinearAlgebra.HyperbolicPlane
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.LinearCombination

/-!
# Tests for hyperbolic planes

* A hyperbolic pair is a basis in which the form has the standard matrix, and conversely.
* In the module `R²` with the determinant as the form, `a` and `b` are a hyperbolic pair exactly
  when their determinant is `1`.
* The standard symplectic form of `ℤ⁴` gives no hyperbolic plane, and neither does twice the
  determinant on `ℤ²` or the symmetric form with the matrix `!![0, 1; 1, 0]`.
-/

namespace Published3.HyperbolicPlaneSanity

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {ω : LinearMap.BilinForm R M}
  {a b : M}

/-- The coordinates of a vector in a hyperbolic plane. -/
theorem eq_smul_add_smul (h : IsHyperbolicPlane ω a b) (v : M) : v = ω v b • a + ω a v • b := by
  have hv : v ∈ Submodule.span R {a, b} := h.span_eq_top ▸ Submodule.mem_top
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hv
  simp [h.isAlt a, h.isAlt b, h.apply_eq_one]

/-- A hyperbolic pair is a basis in which the form has the matrix with the rows `(0, 1)` and
`(-1, 0)`, and every such basis is a hyperbolic pair. -/
theorem isHyperbolicPlane_iff_exists_basis : IsHyperbolicPlane ω a b ↔
    ∃ e : Module.Basis (Fin 2) R M, e 0 = a ∧ e 1 = b ∧
      LinearMap.BilinForm.toMatrix e ω = !![0, 1; -1, 0] := by
  constructor
  · intro h
    have hba : ω b a = -1 := by rw [← h.isAlt.neg_eq, h.apply_eq_one]
    have hli : LinearIndependent R ![a, b] := by
      refine LinearIndependent.pair_iff.2 fun s t hst => ?_
      have h1 := congrArg (ω a) hst
      have h2 := congrArg (ω b) hst
      simp only [map_add, map_smul, smul_eq_mul, h.isAlt a, h.isAlt b, h.apply_eq_one, hba,
        map_zero] at h1 h2
      exact ⟨by simpa using h2, by simpa using h1⟩
    refine ⟨Module.Basis.mk hli (by rw [Matrix.range_cons_cons_empty, h.span_eq_top]), by simp,
      by simp, ?_⟩
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [h.isAlt a, h.isAlt b, h.apply_eq_one, hba]
  · rintro ⟨e, rfl, rfl, he⟩
    have h : ∀ i j, ω (e i) (e j) = !![0, 1; -1, 0] i j := fun i j => by
      rw [← he, LinearMap.BilinForm.toMatrix_apply]
    refine ⟨fun v => ?_, h 0 1, ?_⟩
    · rw [← e.sum_repr v, Fin.sum_univ_two]
      simp [h]
      ring
    · rw [← e.span_eq, ← Matrix.range_cons_cons_empty (e 0) (e 1) ![]]
      congr 2
      ext i
      fin_cases i <;> rfl

/-- The determinant of two vectors of `R²`, as an alternating form. -/
def det (R : Type*) [CommRing R] : LinearMap.BilinForm R (Fin 2 → R) :=
  Matrix.toBilin' !![0, 1; -1, 0]

/-- Two vectors of `R²` are a hyperbolic pair for the determinant exactly when their determinant
is `1`. -/
theorem isHyperbolicPlane_det_iff (a b : Fin 2 → R) :
    IsHyperbolicPlane (det R) a b ↔ a 0 * b 1 - a 1 * b 0 = 1 := by
  have h : ∀ v w : Fin 2 → R, det R v w = v 0 * w 1 - v 1 * w 0 := fun v w => by
    simp [det, Matrix.toBilin'_apply, Fin.sum_univ_two]
    ring
  constructor
  · exact fun H => (h a b).symm.trans H.apply_eq_one
  · refine fun H => ⟨fun v => by rw [h]; ring, (h a b).trans H, ?_⟩
    refine eq_top_iff.2 fun v _ => Submodule.mem_span_pair.2
      ⟨v 0 * b 1 - v 1 * b 0, a 0 * v 1 - a 1 * v 0, ?_⟩
    ext i
    fin_cases i
    · simp
      linear_combination v 0 * H
    · simp
      linear_combination v 1 * H

/-! ### What is not a hyperbolic plane -/

/-- Two vectors do not span a module of rank four, whatever the form is. -/
theorem not_rank_four (ω : LinearMap.BilinForm ℤ (Fin 4 → ℤ)) (a b : Fin 4 → ℤ) :
    ¬ IsHyperbolicPlane ω a b := by
  intro h
  obtain ⟨e, -⟩ := isHyperbolicPlane_iff_exists_basis.1 h
  have h1 := Module.finrank_eq_card_basis e
  rw [Module.finrank_fin_fun, Fintype.card_fin] at h1
  omega

/-- Twice the determinant takes even values only, so that it has no hyperbolic pair. -/
theorem not_two_det (a b : Fin 2 → ℤ) : ¬ IsHyperbolicPlane ((2 : ℤ) • det ℤ) a b := by
  intro h
  have h1 : 2 * det ℤ a b = 1 := h.apply_eq_one
  omega

/-- The form has to be alternating: the symmetric form with the matrix `!![0, 1; 1, 0]` does not
count. -/
theorem not_symmetric :
    ¬ IsHyperbolicPlane (Matrix.toBilin' !![(0 : ℤ), 1; 1, 0]) ![1, 0] ![0, 1] :=
  fun h => absurd (h.isAlt ![1, 1]) (by decide +kernel)

end Published3.HyperbolicPlaneSanity

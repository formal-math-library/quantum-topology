import Canon.Hecke.MarkovTrace
import Canon.Published.Hecke.WenzlRepresentation
import Canon.Published.Young.AdmissibleTableau.Sanity
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Tests for Wenzl's representations

* The images of the generators and of the idempotent generators of the Hecke algebra; a
  representation is determined by the latter.
* The generators act by unitary matrices.
* On a diagram with one row the generators act by `q`, on a diagram with one column by `-1`.
* The components of the Jones–Wenzl representation.
-/

namespace Published.Hecke.WenzlRepresentationSanity

open Real Young

variable {k r : ℕ} {q : ℂ} (hr : 2 < r)
  (hq : q = Complex.exp (2 * π * Complex.I / r) ∨ q = Complex.exp (-(2 * π * Complex.I / r)))
  {μ : YoungDiagram} {n : ℕ}

/-- The image of a generator. -/
theorem wenzlRepresentation_T (i : Fin (n - 1)) :
    wenzlRepresentation k hr hq μ n (HeckeAlgebraB.T (q - 1) q i) =
      q • 1 - (1 + q) • (wenzlMatrix k r μ n i).map Complex.ofReal :=
  HeckeAlgebraB.lift_T _ _ _ _ _ _ i

include hr hq in
/-- For the roots of unity `q = e^{±2πi/r}` with `r > 2` the number `1 + q` is not `0`. -/
theorem one_add_ne_zero : 1 + q ≠ 0 := by
  intro h
  have := inv_sq_mul_sq hr hq
  rw [h, zero_pow two_ne_zero, mul_zero] at this
  rw [← this, add_zero] at h
  exact one_ne_zero h

/-- The image of an idempotent generator. -/
theorem wenzlRepresentation_idem (i : Fin (n - 1)) :
    wenzlRepresentation k hr hq μ n (HeckeAlgebraB.idem q i) =
      (wenzlMatrix k r μ n i).map Complex.ofReal := by
  rw [HeckeAlgebraB.idem, map_smul, map_sub, map_smul, map_one, wenzlRepresentation_T,
    sub_sub_cancel, inv_smul_smul₀ (one_add_ne_zero hr hq)]

/-- The representation is determined by the images of the idempotent generators. -/
theorem eq_wenzlRepresentation (φ : HeckeAlgebraB ℂ (q - 1) q n →ₐ[ℂ]
      Matrix (AdmissibleTableau k r μ n) (AdmissibleTableau k r μ n) ℂ)
    (h : ∀ i : Fin (n - 1),
      φ (HeckeAlgebraB.idem q i) = (wenzlMatrix k r μ n i).map Complex.ofReal) :
    φ = wenzlRepresentation k hr hq μ n := by
  refine HeckeAlgebraB.algHom_ext _ _ fun i => ?_
  have e : HeckeAlgebraB.T (q - 1) q i = q • 1 - (1 + q) • HeckeAlgebraB.idem q i := by
    rw [HeckeAlgebraB.idem, smul_inv_smul₀ (one_add_ne_zero hr hq), sub_sub_cancel]
  rw [e, map_sub, map_sub, map_smul, map_smul, h, map_smul, map_smul, wenzlRepresentation_idem,
    map_one, map_one]

/-- The generators act by unitary matrices. -/
theorem wenzlRepresentation_T_mem_unitary (i : Fin (n - 1)) :
    wenzlRepresentation k hr hq μ n (HeckeAlgebraB.T (q - 1) q i) ∈
      Matrix.unitaryGroup (AdmissibleTableau k r μ n) ℂ := by
  have hn : star q * q = 1 := by
    have hn : ‖q‖ = 1 := by
      rcases hq with rfl | rfl
      · simpa [mul_right_comm, mul_div_right_comm] using
          Complex.norm_exp_ofReal_mul_I (2 * π / r)
      · simpa [mul_right_comm, mul_div_right_comm, neg_mul] using
          Complex.norm_exp_ofReal_mul_I (-(2 * π / r))
    rw [Complex.star_def, Complex.conj_mul', hn]
    simp
  have hs : star ((wenzlMatrix k r μ n i).map Complex.ofReal) =
      (wenzlMatrix k r μ n i).map Complex.ofReal := by
    rw [Matrix.star_eq_conjTranspose]
    conv_rhs => rw [← transpose_wenzlMatrix hr]
    ext
    simp
  have he : (wenzlMatrix k r μ n i).map Complex.ofReal *
      (wenzlMatrix k r μ n i).map Complex.ofReal = (wenzlMatrix k r μ n i).map Complex.ofReal :=
    (map_mul Complex.ofRealHom.mapMatrix _ _).symm.trans
      (congrArg Complex.ofRealHom.mapMatrix (wenzlMatrix_mul_self hr i))
  rw [wenzlRepresentation_T, Matrix.mem_unitaryGroup_iff', star_sub, star_smul, star_smul, star_one,
    hs, star_add, star_one]
  simp only [mul_sub, sub_mul, smul_mul_smul_comm, one_mul, mul_one, he]
  linear_combination (norm := module) hn • (1 - (wenzlMatrix k r μ n i).map Complex.ofReal)

/-- If `i` and `i + 1` are in the same row in all tableaux, for instance if the diagram has one row
only, then the generator acts by `q`. -/
theorem wenzlRepresentation_row (h : μ.colLen 0 ≤ 1) (i : Fin (n - 1)) :
    wenzlRepresentation k hr hq μ n (HeckeAlgebraB.T (q - 1) q i) = q • 1 := by
  have h0 (x : μ.cells) : x.1.1 = 0 := by
    have : x.1.1 < μ.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le _) x.2)
    omega
  have e : wenzlMatrix k r μ n i = 0 := by
    ext s t
    exact wenzlMatrix_of_row i s t ((h0 _).trans (h0 _).symm)
  simp [wenzlRepresentation_T, e]

/-- On a diagram with one column the generators act by `-1`. -/
theorem wenzlRepresentation_column (h : μ.rowLen 0 ≤ 1) (i : Fin (n - 1)) :
    wenzlRepresentation k hr hq μ n (HeckeAlgebraB.T (q - 1) q i) = -1 := by
  have h0 (x : μ.cells) : x.1.2 = 0 := by
    have : x.1.2 < μ.rowLen 0 :=
      YoungDiagram.mem_iff_lt_rowLen.1 (μ.up_left_mem (Nat.zero_le _) le_rfl x.2)
    omega
  have e : wenzlMatrix k r μ n i = 1 := by
    ext s t
    rw [wenzlMatrix_of_column hr i s t ((h0 _).trans (h0 _).symm),
      Matrix.one_apply]
  rw [wenzlRepresentation_T, e, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  module

/-- For `r = 4` and `k = 2` the row of two cells has an admissible standard tableau, and the
generator acts on its vector by `q = e^{2πi/4}`. -/
theorem wenzlRepresentation_domino :
    ∃ t, wenzlRepresentation 2 (r := 4) (by norm_num) (Or.inl rfl) (.ofRowLens [2] (by decide)) 2
      (HeckeAlgebraB.T _ _ 0) t t = Complex.exp (2 * π * Complex.I / (4 : ℕ)) := by
  have h : 0 < Fintype.card (AdmissibleTableau 2 4 (.ofRowLens [2] (by decide)) 2) := by
    rw [AdmissibleTableauSanity.card_domino.2.2.1]
    exact one_pos
  obtain ⟨t⟩ := Fintype.card_pos_iff.1 h
  refine ⟨t, ?_⟩
  rw [wenzlRepresentation_row]
  · simp
  · rw [YoungDiagram.colLen_eq_card]
    decide

/-- The component of the Jones–Wenzl representation at a diagram. -/
theorem jonesWenzlRepresentation_apply (x : HeckeAlgebraB ℂ (q - 1) q n)
    (μ : {μ : YoungDiagram // μ.IsWenzlDiagram k r ∧ μ.card = n}) :
    jonesWenzlRepresentation k hr hq n x μ = wenzlRepresentation k hr hq μ n x :=
  rfl

/-- For `r = 4` and `k = 2` the Jones–Wenzl representation on two strands has a vector on which the
generator acts by `q = e^{2πi/4}`. -/
theorem jonesWenzlRepresentation_two :
    ∃ μ t, jonesWenzlRepresentation 2 (r := 4) (by norm_num) (Or.inl rfl) 2
      (HeckeAlgebraB.T _ _ 0) μ t t = Complex.exp (2 * π * Complex.I / (4 : ℕ)) := by
  obtain ⟨t, ht⟩ := wenzlRepresentation_domino
  exact ⟨⟨_, AdmissibleTableauSanity.shape_of_admissibleTableau t⟩, t, ht⟩

end Published.Hecke.WenzlRepresentationSanity

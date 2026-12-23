/-
Tests for the formal connection form of the punctured plane.
-/
import Canon.Published2.FormalConnection.Fuchsian
import Canon.StrandChord.KZConnection
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Tests for the formal connection form of the punctured plane

The integral of the form around one of the poles is the residue. With the poles `0` and `1` and the
diagrams with one chord as residues the form is the Knizhnik–Zamolodchikov form of the library. For
series in noncommuting letters the form is given coefficient by coefficient.
-/

namespace Published2.FormalConnection.FuchsianSanity

/-- The integral of the form around a pole `p l` is the residue `r l`, if no other pole lies in the
disc. -/
theorem circleIntegral_fuchsianForm {L A : Type*} [Fintype L] [AddCommGroup A] [Module ℂ A]
    (p : L → ℂ) (r : L → A) (φ : Module.Dual ℂ A) (l : L) {R : ℝ} (hR : 0 < R)
    (h : ∀ k ≠ l, R < dist (p k) (p l)) :
    ∮ z in C(p l, R), φ (fuchsianForm p r z 1) = φ (r l) := by
  classical
  have hF : DifferentiableOn ℂ (fun z => φ (r l) + (z - p l) * ∑ k ∈ Finset.univ.erase l,
      (z - p k)⁻¹ * φ (r k)) (Metric.closedBall (p l) R) := by
    refine (differentiableOn_const _).add ((differentiableOn_id.sub_const _).mul ?_)
    refine DifferentiableOn.fun_sum fun k hk => ?_
    refine ((differentiableOn_id.sub_const _).inv fun z hz => ?_).mul_const _
    rw [sub_ne_zero]
    rintro rfl
    exact absurd (Metric.mem_closedBall.1 hz) (not_le.2 (h k (Finset.ne_of_mem_erase hk)))
  have h1 := hF.circleIntegral_sub_inv_smul (Metric.mem_ball_self hR)
  have h2 : ∀ z ∈ Metric.sphere (p l) R, φ (fuchsianForm p r z 1) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ((z - p l)⁻¹ • (φ (r l) + (z - p l) *
        ∑ k ∈ Finset.univ.erase l, (z - p k)⁻¹ * φ (r k))) := by
    intro z hz
    have hz' : z - p l ≠ 0 := sub_ne_zero.2 (Metric.ne_of_mem_sphere hz hR.ne')
    rw [fuchsianForm, LinearMap.toSpanSingleton_apply, one_smul, map_smul, map_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    simp only [map_smul, smul_eq_mul]
    rw [mul_add (z - p l)⁻¹, inv_mul_cancel_left₀ hz']
  rw [circleIntegral.integral_congr hR.le h2, circleIntegral.integral_smul, h1]
  rw [smul_smul, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul, sub_self, zero_mul, add_zero]

/-- With the poles `0` and `1` and the two diagrams with one chord on three strands as residues the
form is the Knizhnik–Zamolodchikov connection form. -/
theorem fuchsianForm_eq_kzConnectionForm (z : ℂ) :
    fuchsianForm ![0, 1] ![StrandChord.CompletedChordAlgebra.ofDiagram ℂ
        (StrandChord.Diagram.chord (0 : Fin 3) 1),
      StrandChord.CompletedChordAlgebra.ofDiagram ℂ (StrandChord.Diagram.chord (1 : Fin 3) 2)] z =
      StrandChord.kzConnectionForm z := by
  refine LinearMap.ext_ring ?_
  rw [fuchsianForm, LinearMap.toSpanSingleton_apply, one_smul, Fin.sum_univ_two, smul_add,
    smul_comm _ (z - _)⁻¹, smul_comm _ (z - _)⁻¹]
  simp [StrandChord.kzConnectionForm]

/-- For series in noncommuting letters, given by the coefficients of the words, the coefficient of a
word in the form is the form with the coefficients of the word in the residues. -/
theorem fuchsianForm_apply_word {L X : Type*} [Fintype L] (p : L → ℂ) (r : L → List X → ℂ)
    (z v : ℂ) (w : List X) : fuchsianForm p r z v w = fuchsianForm p (fun l => r l w) z v := by
  simp [fuchsianForm]

end Published2.FormalConnection.FuchsianSanity

import Canon.Topology.ThreeManifold.TuraevViro.Coloring
import Canon.Models.DoubledTetrahedron
import Mathlib.RingTheory.RootsOfUnity.Complex


noncomputable section

namespace TuraevViro.ConstantTwoFaceExample

open QuantumGroup TuraevViro Canon.Models.DoubledTetrahedron

theorem constTwo_isAdmissibleColoring_five :
    doubleGluing.IsAdmissibleColoring 5 (fun _ => 2) := fun _ => by
  show IsAdmissibleTetrahedronColoring 5 (fun _ => 2)
  unfold IsAdmissibleTetrahedronColoring IsAdmissibleColorTriple levelColors
  decide

theorem not_constTwo_isAdmissibleColoring_four :
    ¬doubleGluing.IsAdmissibleColoring 4 (fun _ => 2) := fun h => by
  have h0 := h 0
  change IsAdmissibleTetrahedronColoring 4 (fun _ => 2) at h0
  revert h0
  unfold IsAdmissibleTetrahedronColoring IsAdmissibleColorTriple levelColors
  decide

theorem faceWeight_constTwo_one :
    (∀ (t : Fin 2) (a : Fin 4), doubleGluing.faceWeight 1 (fun _ => 2) t a = -3) ∧
      doubleGluing.faceWeight 1 (fun _ => 0) 0 3 = 1 := by
  have f0 : balancedFactorial (1 : ℂˣ) 0 = 1 := by simp [balancedFactorial]
  have f1 : balancedFactorial (1 : ℂˣ) 1 = 1 := by simp [balancedFactorial, balancedInt]
  have f2 : balancedFactorial (1 : ℂˣ) 2 = 2 := by
    norm_num [balancedFactorial, balancedInt, Finset.prod_range_succ, Finset.sum_range_succ]
  have f4 : balancedFactorial (1 : ℂˣ) 4 = 24 := by
    norm_num [balancedFactorial, balancedInt, Finset.prod_range_succ, Finset.sum_range_succ]
  refine ⟨fun t a => ?_, ?_⟩
  · simp only [TetrahedralGluing.faceWeight, TetrahedralGluing.tetrahedronColoring,
      trihedralCoefficient]
    norm_num [f1, f2, f4]
  · simp only [TetrahedralGluing.faceWeight, TetrahedralGluing.tetrahedronColoring,
      trihedralCoefficient]
    norm_num [f0, f1]

theorem faceWeight_constTwo_turaevViroRoot_five (t : Fin 2) (a : Fin 4) :
    doubleGluing.faceWeight (turaevViroRoot 5) (fun _ => 2) t a =
      ((-(1 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  set u : ℂ := ((turaevViroRoot 5 : ℂˣ) : ℂ) with hu_def
  have hu0 : u ≠ 0 := Units.ne_zero _
  have hq : u = Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    simp only [hu_def, turaevViroRoot, Units.val_mk0, Complex.expPrimitiveRoot]
    congr 1
    push_cast
    ring
  have hsum : u + u⁻¹ = (((Real.sqrt 5 - 1) / 2 : ℝ) : ℂ) := by
    have hc : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
      rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
        Real.cos_pi_div_five]
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      linear_combination h5 / 8
    rw [hq, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg, ← Complex.ofReal_cos, hc]
    push_cast
    ring
  simp only [TetrahedralGluing.faceWeight, TetrahedralGluing.tetrahedronColoring,
    trihedralCoefficient]
  norm_num [balancedFactorial, balancedInt, Finset.prod_range_succ, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val]
  rw [← hu_def]
  have hui : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
  have h2 : u ^ 2 + 1 + (u ^ 2)⁻¹ = (u + u⁻¹) ^ 2 - 1 := by
    rw [← inv_pow]
    linear_combination (-2 : ℂ) * hui
  have h3 : u ^ 3 + u + u⁻¹ + (u ^ 3)⁻¹ = (u + u⁻¹) ^ 3 - 2 * (u + u⁻¹) := by
    rw [← inv_pow]
    linear_combination (-3 * (u + u⁻¹)) * hui
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx2 : ((((Real.sqrt 5 - 1) / 2 : ℝ)) : ℂ) ^ 2 = 1 - (((Real.sqrt 5 - 1) / 2 : ℝ) : ℂ) := by
    have hr : ((Real.sqrt 5 - 1) / 2 : ℝ) ^ 2 = 1 - (Real.sqrt 5 - 1) / 2 := by
      linear_combination h5 / 4
    exact_mod_cast hr
  have hx0 : (((Real.sqrt 5 - 1) / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show ((Real.sqrt 5 - 1) / 2 : ℝ) ≠ 0 by intro h; linarith)
  have key : ∀ x : ℂ, x ^ 2 = 1 - x → x ≠ 0 →
      -(x * (x ^ 2 - 1) * (x ^ 3 - 2 * x)) / (x * x * x) = -(1 + x) := by
    intro x hx hx0
    have e1 : x ^ 2 - 1 = -x := by linear_combination hx
    have e2 : x ^ 3 - 2 * x = x * (-1 - x) := by linear_combination x * hx
    rw [e1, e2]
    field_simp
    ring
  rw [h2, h3, hsum, key _ hx2 hx0]
  push_cast
  ring

def edgeZeroOneColors (e : TetrahedronEdge) : ℕ :=
  if (e : Sym2 (Fin 4)) = s(0, 1) then 1 else 0

def edgeZeroOneColoring : doubleGluing.Edge → ℕ :=
  Quot.lift (fun x : Fin 2 × TetrahedronEdge => edgeZeroOneColors x.2) (by
    rintro ⟨t, x⟩ ⟨t', y⟩ ⟨a, -, -, hy⟩
    have hxy : y = x := Subtype.ext (by simpa [doubleGluing] using hy)
    simp only [hxy])

theorem not_edgeZeroOneColoring_isAdmissibleColoring (r : ℕ) :
    ¬doubleGluing.IsAdmissibleColoring r edgeZeroOneColoring := fun h => by
  obtain ⟨-, -, -, -, -, -, he, -⟩ := h 0 3
  exact absurd he (by decide)

theorem faceWeight_edgeZeroOneColoring (q : ℂˣ) :
    doubleGluing.faceWeight q edgeZeroOneColoring 0 3 = 1 := by
  have h₀₁ : doubleGluing.tetrahedronColoring edgeZeroOneColoring 0 (faceEdge 3 0 1) = 1 := by
    decide
  have h₁₂ : doubleGluing.tetrahedronColoring edgeZeroOneColoring 0 (faceEdge 3 1 2) = 0 := by
    decide
  have h₀₂ : doubleGluing.tetrahedronColoring edgeZeroOneColoring 0 (faceEdge 3 0 2) = 0 := by
    decide
  have f0 : balancedFactorial q 0 = 1 := by simp [balancedFactorial]
  have f1 : balancedFactorial q 1 = 1 := by simp [balancedFactorial, balancedInt]
  simp only [TetrahedralGluing.faceWeight, h₀₁, h₁₂, h₀₂, trihedralCoefficient]
  norm_num [f0, f1]

end TuraevViro.ConstantTwoFaceExample

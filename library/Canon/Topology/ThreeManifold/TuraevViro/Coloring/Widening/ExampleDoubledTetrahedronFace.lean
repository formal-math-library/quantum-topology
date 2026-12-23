import Canon.Topology.ThreeManifold.TuraevViro.Coloring
import Canon.Models.DoubledTetrahedron
import Mathlib.RingTheory.RootsOfUnity.Complex


noncomputable section

namespace TuraevViro.DoubledTetrahedronColoring

open QuantumGroup TuraevViro Canon.Models.DoubledTetrahedron

def cycleColors (e : TetrahedronEdge) : ℕ :=
  if (e : Sym2 (Fin 4)) = s(0, 2) ∨ (e : Sym2 (Fin 4)) = s(1, 3) then 0 else 1

def sphereColoring : doubleGluing.Edge → ℕ :=
  Quot.lift (fun x : Fin 2 × TetrahedronEdge => cycleColors x.2) (by
    rintro ⟨t, x⟩ ⟨t', y⟩ ⟨a, -, -, hy⟩
    have hxy : y = x := Subtype.ext (by simpa [doubleGluing] using hy)
    simp only [hxy])

theorem tetrahedronColoring_sphereColoring (t : Fin 2) :
    doubleGluing.tetrahedronColoring sphereColoring t = cycleColors :=
  rfl

theorem sphereColoring_edge_zero_one_edge_zero_two :
    sphereColoring (doubleGluing.edge 0 0 1) = 1 ∧
      sphereColoring (doubleGluing.edge 0 0 2) = 0 := by
  decide

theorem sphereColoring_isAdmissibleColoring_three :
    doubleGluing.IsAdmissibleColoring 3 sphereColoring := fun _ => by
  show IsAdmissibleTetrahedronColoring 3 cycleColors
  unfold IsAdmissibleTetrahedronColoring IsAdmissibleColorTriple levelColors
  decide

theorem not_sphereColoring_isAdmissibleColoring_two :
    ¬doubleGluing.IsAdmissibleColoring 2 sphereColoring := fun h => by
  have h0 := h 0
  change IsAdmissibleTetrahedronColoring 2 cycleColors at h0
  revert h0
  unfold IsAdmissibleTetrahedronColoring IsAdmissibleColorTriple levelColors
  decide

theorem faceWeight_sphereColoring (q : ℂˣ) :
    doubleGluing.faceWeight q sphereColoring 0 3 = -((q : ℂ) + (q : ℂ)⁻¹) := by
  have h₀₁ : doubleGluing.tetrahedronColoring sphereColoring 0 (faceEdge 3 0 1) = 1 := by
    decide
  have h₁₂ : doubleGluing.tetrahedronColoring sphereColoring 0 (faceEdge 3 1 2) = 1 := by
    decide
  have h₀₂ : doubleGluing.tetrahedronColoring sphereColoring 0 (faceEdge 3 0 2) = 0 := by
    decide
  have f0 : balancedFactorial q 0 = 1 := by simp [balancedFactorial]
  have f1 : balancedFactorial q 1 = 1 := by simp [balancedFactorial, balancedInt]
  have f2 : balancedFactorial q 2 = (q : ℂ) + (q : ℂ)⁻¹ := by
    norm_num [balancedFactorial, balancedInt, Finset.prod_range_succ, Finset.sum_range_succ,
      Units.val_zpow_eq_zpow_val, show Int.sign 2 = 1 from rfl]
  simp only [TetrahedralGluing.faceWeight, h₀₁, h₁₂, h₀₂, trihedralCoefficient]
  norm_num [f0, f1, f2]

theorem faceWeight_sphereColoring_one :
    doubleGluing.faceWeight 1 sphereColoring 0 3 = -2 ∧
      doubleGluing.faceWeight 1 (fun _ => 0) 0 3 = 1 := by
  have f0 : balancedFactorial (1 : ℂˣ) 0 = 1 := by simp [balancedFactorial]
  have f1 : balancedFactorial (1 : ℂˣ) 1 = 1 := by simp [balancedFactorial, balancedInt]
  refine ⟨?_, ?_⟩
  · rw [faceWeight_sphereColoring]
    norm_num
  · simp only [TetrahedralGluing.faceWeight, TetrahedralGluing.tetrahedronColoring,
      trihedralCoefficient]
    norm_num [f0, f1]

theorem sphereColoring_isAdmissibleColoring_five :
    doubleGluing.IsAdmissibleColoring 5 sphereColoring := fun _ => by
  show IsAdmissibleTetrahedronColoring 5 cycleColors
  unfold IsAdmissibleTetrahedronColoring IsAdmissibleColorTriple levelColors
  decide

theorem faceWeight_sphereColoring_turaevViroRoot_five :
    doubleGluing.faceWeight (turaevViroRoot 5) sphereColoring 0 3 =
      (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  rw [faceWeight_sphereColoring]
  have hq : ((turaevViroRoot 5 : ℂˣ) : ℂ) =
      Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    simp only [turaevViroRoot, Units.val_mk0, Complex.expPrimitiveRoot]
    congr 1
    push_cast
    ring
  have hsum : ((turaevViroRoot 5 : ℂˣ) : ℂ) + ((turaevViroRoot 5 : ℂˣ) : ℂ)⁻¹ =
      2 * ((Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) := by
    rw [hq, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg, ← Complex.ofReal_cos]
    ring
  have hc : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination h5 / 8
  rw [hsum, hc]
  push_cast
  ring

theorem faceWeight_sphereColoring_turaevViroRoot_three :
    doubleGluing.faceWeight (turaevViroRoot 3) sphereColoring 0 3 = 1 := by
  rw [faceWeight_sphereColoring]
  have hp : IsPrimitiveRoot ((turaevViroRoot 3 : ℂˣ) : ℂ) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have h := hp.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
  have hinv : ((turaevViroRoot 3 : ℂˣ) : ℂ)⁻¹ = ((turaevViroRoot 3 : ℂˣ) : ℂ) ^ 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination hp.pow_eq_one)
  rw [hinv]
  linear_combination (-1 : ℂ) * h

end TuraevViro.DoubledTetrahedronColoring

import Canon.AlgebraicTopology.TQFT.ChernSimons.DeterminantLine
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Analysis.Complex.Basic

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.ChernSimons.DeterminantLine

open AddMonoidAlgebra ComplexConjugate

/-- The phase by which the adjoint of `Cl₁(ℂ) = ℂ[ℤ/2]` multiplies a homogeneous coefficient:
`1` in even degree, `i` in odd degree. -/
def koszulPhase (g : ZMod 2) : ℂ :=
  if g = 0 then 1 else Complex.I

/-- The conjugate-linear adjoint `(α + β e)* = ᾱ + i β̄ e` on `ℂ[ℤ/2]`. -/
def cliffordOneAdjoint : AddMonoidAlgebra ℂ (ZMod 2) →ₗ⋆[ℂ] AddMonoidAlgebra ℂ (ZMod 2) where
  toFun a := single 0 (conj (a.coeff 0)) + single 1 (Complex.I * conj (a.coeff 1))
  map_add' a b := by
    simp only [coeff_add, Finsupp.add_apply, map_add, mul_add, single_add]
    abel
  map_smul' c a := by
    simp only [coeff_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, smul_add,
      smul_single]
    congr 2
    ring

theorem cliffordOneAdjoint_apply (a : AddMonoidAlgebra ℂ (ZMod 2)) :
    cliffordOneAdjoint a =
      single 0 (conj (a.coeff 0)) + single 1 (Complex.I * conj (a.coeff 1)) :=
  rfl

theorem zmod_two_cases (g : ZMod 2) : g = 0 ∨ g = 1 := by
  revert g
  decide

theorem cliffordOneAdjoint_single (g : ZMod 2) (x : ℂ) :
    cliffordOneAdjoint (single g x) = single g (koszulPhase g * conj x) := by
  rw [cliffordOneAdjoint_apply]
  rcases zmod_two_cases g with rfl | rfl <;>
    simp [koszulPhase, coeff_single]

/-- The Koszul-compatible adjoint on the Clifford algebra `Cl₁(ℂ) = ℂ[ℤ/2]` graded by parity:
`(α + β e)* = ᾱ + i β̄ e`, the smallest instance of Freed–Hopkins' Remark A.37, where the odd
generator satisfies `e* = i e` (A.39).
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, Remark A.37. -/
def cliffordOneKoszulStar :
    KoszulStarStructure (grade ℂ : ZMod 2 → Submodule ℂ (AddMonoidAlgebra ℂ (ZMod 2))) where
  adjoint := cliffordOneAdjoint
  adjoint_adjoint a := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    ext g
    rcases zmod_two_cases g with rfl | rfl <;>
      simp [cliffordOneAdjoint_apply, coeff_add, coeff_single, h10, h10.symm,
        ← mul_assoc]
  adjoint_mem i a ha := by
    obtain ⟨x, rfl⟩ := (mem_grade_iff' ℂ i a).mp ha
    rw [lsingle_apply, cliffordOneAdjoint_single]
    exact single_mem_grade i _
  adjoint_mul i j a b ha hb := by
    obtain ⟨x, rfl⟩ := (mem_grade_iff' ℂ i a).mp ha
    obtain ⟨y, rfl⟩ := (mem_grade_iff' ℂ j b).mp hb
    simp only [lsingle_apply, single_mul_single, cliffordOneAdjoint_single, smul_single,
      smul_eq_mul, map_mul]
    rw [add_comm j i]
    congr 1
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hv : (1 : ZMod 2).val = 1 := rfl
    rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
    all_goals simp [koszulPhase, h10, h11, hv]
    all_goals first | ring1 | linear_combination (conj x * conj y) * Complex.I_mul_I

/-- The odd generator `e` of `Cl₁(ℂ)` squares to `1` and has adjoint `e* = i e` (A.39). -/
theorem cliffordOneKoszulStar_generator :
    (single 1 1 : AddMonoidAlgebra ℂ (ZMod 2)) * single 1 1 = 1 ∧
      cliffordOneKoszulStar.adjoint (single 1 1) = Complex.I • single 1 1 := by
  refine ⟨?_, ?_⟩
  · rw [single_mul_single, one_def, mul_one]
    congr 1
  · change cliffordOneAdjoint _ = _
    rw [cliffordOneAdjoint_single, smul_single]
    simp [koszulPhase]

end QT.Witnesses.AlgebraicTopology.TQFT.ChernSimons.DeterminantLine

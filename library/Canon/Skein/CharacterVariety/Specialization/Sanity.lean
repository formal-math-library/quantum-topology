import Canon.Skein.CharacterVariety.Specialization
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section

open Set Filter Topology LaurentPolynomial TensorProduct Matrix
open scoped Manifold ContDiff
open scoped MatrixGroups

namespace Kauffman

/-- `exp(iπ · 1) = -1`: the limit point of an admissible sequence with `a/b = 1` is `A = -1`.
Catalogue: qt-def-geometric-trace-tr-on-the-skein-algebra-as-a-tqft-limit. -/
theorem expPiIUnit_one : (expPiIUnit 1 : ℂ) = -1 := by
  simp [expPiIUnit, Complex.exp_pi_mul_I]

end Kauffman

namespace Skein

/-- The trivial group has no irreducible SL₂(ℂ) character: `X^irr(1) = ∅`.
Catalogue: qt-not-irreducible-characters-of-a-character-variety. -/
theorem irreducibleLocus_eq_empty_of_subsingleton (π : Type*) [Group π] [Subsingleton π] :
    sl2CharacterVariety.irreducibleLocus π = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨ρ, hρ, -⟩ : sl2CharacterVariety.IsIrreducible x := hx
  refine hρ ⟨![1, 0], fun h => by simpa using congrFun h 0, fun g => ⟨1, ?_⟩⟩
  rw [Subsingleton.elim g 1, map_one, SpecialLinearGroup.coe_one, one_mulVec, one_smul]

/-- The one-point space (`π₁ = 1`) has no irreducible character: `X^irr(pt) = ∅`.
Catalogue: qt-not-irreducible-characters-of-a-character-variety. -/
theorem irreducibleCharacters_unit : irreducibleCharacters Unit = ∅ :=
  irreducibleLocus_eq_empty_of_subsingleton _

/-- The upper unipotent `(1 1; 0 1) ∈ SL₂(ℂ)`. -/
def upperUnipotent : SL(2, ℂ) := ⟨!![1, 1; 0, 1], by simp [det_fin_two_of]⟩

/-- The lower unipotent `(1 0; 1 1) ∈ SL₂(ℂ)`. -/
def lowerUnipotent : SL(2, ℂ) := ⟨!![1, 0; 1, 1], by simp [det_fin_two_of]⟩

/-- The representation of the free group on two generators sending them to the two unipotents. -/
def unipotentPair : FreeGroup (Fin 2) →* SL(2, ℂ) :=
  FreeGroup.lift ![upperUnipotent, lowerUnipotent]

/-- The character of the pair of unipotents `(1 1; 0 1)`, `(1 0; 1 1)` (no common eigenvector)
lies in `X^irr(F₂)`.
Catalogue: qt-not-irreducible-characters-of-a-character-variety. -/
theorem mk_unipotentPair_mem_irreducibleLocus :
    sl2CharacterVariety.mk unipotentPair ∈
      sl2CharacterVariety.irreducibleLocus (FreeGroup (Fin 2)) := by
  refine ⟨unipotentPair, ?_, rfl⟩
  rintro ⟨v, hv, h⟩
  obtain ⟨c, hc⟩ := h (FreeGroup.of 0)
  obtain ⟨e, he⟩ := h (FreeGroup.of 1)
  have h0 : v 0 + v 1 = c * v 0 := by
    simpa [unipotentPair, upperUnipotent, SpecialLinearGroup.coe_mk, mulVec, dotProduct,
      Fin.sum_univ_two] using congrFun hc 0
  have h1 : v 1 = c * v 1 := by
    simpa [unipotentPair, upperUnipotent, SpecialLinearGroup.coe_mk, mulVec, dotProduct,
      Fin.sum_univ_two] using congrFun hc 1
  have e1 : v 0 + v 1 = e * v 1 := by
    simpa [unipotentPair, lowerUnipotent, SpecialLinearGroup.coe_mk, mulVec, dotProduct,
      Fin.sum_univ_two] using congrFun he 1
  have hv1 : v 1 = 0 := by
    by_contra hne
    have hc1 : c = 1 := by
      have : (c - 1) * v 1 = 0 := by linear_combination -h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)
    apply hne
    rw [hc1] at h0
    linear_combination h0
  have hv0 : v 0 = 0 := by
    rw [hv1] at e1
    linear_combination e1
  exact hv (funext fun i => by fin_cases i <;> simp [hv0, hv1])

end Skein


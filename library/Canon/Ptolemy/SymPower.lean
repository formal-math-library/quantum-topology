/-
The irreducible representation of `SL(2, ℂ)` of dimension `n`, in matrix form.
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Canon.NumberTheory.Automorphic.Ramanujan

/-!
# The irreducible representations of `SL(2, ℂ)` by matrices

The group `SL(2, ℂ)` acts on the homogeneous polynomials of degree `n - 1` in two variables
(`Matrix.GeneralLinearGroup.symPowRep`). In the basis `X₀ ^ (n - 1 - j) * X₁ ^ j`, `j < n`, this
is a homomorphism into `SL(n, ℂ)`.

## Main definitions

* `Ptolemy.symPowerRep n`: the homomorphism `σₙ : SL(2, ℂ) →* SL(n, ℂ)`.
-/

open MvPolynomial Matrix
open Matrix.GeneralLinearGroup (symPowRep)

noncomputable section

namespace Ptolemy

/-- The exponent of the basis polynomial `X₀ ^ (n - 1 - j) * X₁ ^ j`. -/
def symExponent (n : ℕ) (j : Fin n) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (n - 1 - j) + Finsupp.single 1 (j : ℕ)

theorem symExponent_injective (n : ℕ) : Function.Injective (symExponent n) := fun i j h => by
  refine Fin.ext ?_
  simpa [symExponent] using DFunLike.congr_fun h 1

theorem monomial_symExponent_mem (n : ℕ) (j : Fin n) :
    monomial (symExponent n j) (1 : ℂ) ∈ homogeneousSubmodule (Fin 2) ℂ (n - 1) :=
  (mem_homogeneousSubmodule _ _).2 <| isHomogeneous_monomial _ <| by
    have := j.isLt
    simp [symExponent, Finsupp.degree_eq_sum, Fin.sum_univ_two]
    omega

theorem eq_sum_coeff_symExponent {n : ℕ} (hn : n ≠ 0)
    (p : homogeneousSubmodule (Fin 2) ℂ (n - 1)) :
    p = ∑ j : Fin n, coeff (symExponent n j) p.1 •
      (⟨monomial (symExponent n j) 1, monomial_symExponent_mem n j⟩ :
        homogeneousSubmodule (Fin 2) ℂ (n - 1)) := by
  refine Subtype.ext (MvPolynomial.ext _ _ fun m => ?_)
  simp only [Submodule.coe_sum, Submodule.coe_smul, coeff_sum, coeff_smul, coeff_monomial,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hm : m 0 + m 1 = n - 1
  · have hj : m = symExponent n ⟨m 1, by omega⟩ := by
      refine Finsupp.ext fun i => ?_
      fin_cases i <;> simp [symExponent]
      omega
    rw [Finset.sum_eq_single ⟨m 1, by omega⟩
      (fun j _ hne => if_neg fun e => hne (symExponent_injective n (e.trans hj)))
      (fun h => absurd (Finset.mem_univ _) h), if_pos hj.symm, ← hj]
  · rw [Finset.sum_eq_zero fun j _ => if_neg ?_]
    · refine ((mem_homogeneousSubmodule _ _).1 p.2).coeff_eq_zero ?_
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hm
    · rintro rfl
      have := j.isLt
      simp [symExponent] at hm
      omega

/-- The matrix of the action of `g` on the homogeneous polynomials of degree `n - 1`: its entry
`(i, j)` is the coefficient of the `i`th basis polynomial in the image of the `j`th. -/
def symPowerMatrix (n : ℕ) (g : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => coeff (symExponent n i)
    (symPowRep (n - 1) (SpecialLinearGroup.toGL g)
      ⟨monomial (symExponent n j) 1, monomial_symExponent_mem n j⟩).1

theorem symPowerMatrix_one (n : ℕ) : symPowerMatrix n 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [symPowerMatrix, Matrix.of_apply, map_one, map_one, Module.End.one_apply, coeff_monomial,
    Matrix.one_apply]
  by_cases h : i = j
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg fun e => h (symExponent_injective n e.symm)]

theorem symPowerMatrix_mul (n : ℕ) (g h : SpecialLinearGroup (Fin 2) ℂ) :
    symPowerMatrix n (g * h) = symPowerMatrix n g * symPowerMatrix n h := by
  refine Matrix.ext fun i j => ?_
  simp only [symPowerMatrix, Matrix.of_apply, Matrix.mul_apply, map_mul, Module.End.mul_apply]
  conv_lhs => rw [eq_sum_coeff_symExponent (by have := i.isLt; omega)
    (symPowRep (n - 1) (SpecialLinearGroup.toGL h)
      ⟨monomial (symExponent n j) 1, monomial_symExponent_mem n j⟩), map_sum]
  simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul, coeff_sum, coeff_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The matrices of the action, as a homomorphism to all matrices. -/
def symPowerHom (n : ℕ) : SpecialLinearGroup (Fin 2) ℂ →* Matrix (Fin n) (Fin n) ℂ where
  toFun := symPowerMatrix n
  map_one' := symPowerMatrix_one n
  map_mul' := symPowerMatrix_mul n

theorem det_symPowerMatrix (n : ℕ) (g : SpecialLinearGroup (Fin 2) ℂ) :
    (symPowerMatrix n g).det = 1 := by
  let d : SpecialLinearGroup (Fin 2) ℂ →* ℂˣ := (Matrix.detMonoidHom.comp (symPowerHom n)).toHomUnits
  have hg : g ∈ commutator (SpecialLinearGroup (Fin 2) ℂ) := by
    rw [Matrix.SL2.commutator_eq_top (a := (2 : ℂ)) two_ne_zero (by norm_num)]
    exact Subgroup.mem_top g
  exact congrArg Units.val (MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker d hg))

/-- The irreducible representation `σₙ` of `SL(2, ℂ)` of dimension `n`: the action on the
homogeneous polynomials of degree `n - 1` in `X₀`, `X₁` by `Xᵢ ↦ ∑ⱼ gⱼᵢ Xⱼ`, written in the basis
`X₀ ^ (n - 1 - j) * X₁ ^ j`, `j = 0, …, n - 1`.

See more: gtz-complex-volume-sl p.4
Convention: the source fixes no basis; in this one upper unitriangular matrices go to upper unitriangular ones, and another basis gives a conjugate homomorphism; for `n ≤ 1` it is the trivial map. -/
def symPowerRep (n : ℕ) :
    SpecialLinearGroup (Fin 2) ℂ →* SpecialLinearGroup (Fin n) ℂ where
  toFun g := ⟨symPowerMatrix n g, det_symPowerMatrix n g⟩
  map_one' := Subtype.ext (symPowerMatrix_one n)
  map_mul' g h := Subtype.ext (symPowerMatrix_mul n g h)

end Ptolemy

end

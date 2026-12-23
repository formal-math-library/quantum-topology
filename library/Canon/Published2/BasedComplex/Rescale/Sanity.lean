import Canon.Algebra.Homology.AcyclicTorsion.Sanity
import Canon.Published2.BasedComplex.Rescale

/-!
# Tests for based chain complexes with multiplied basis vectors

The basis vectors; the matrices of the differentials; multiplying twice; the torsion of a complex
changes with its bases.
-/

namespace Published2.BasedComplexRescaleSanity

open CategoryTheory MulOpposite BasedModule Published2.BasedComplex BasedChainComplex

universe u

variable {R : Type u} [Ring R]

/-- The matrix of a linear map when the basis vectors are multiplied by units. -/
theorem toMatrix_unitsSMul {ι κ X Y : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [AddCommGroup X] [Module Rᵐᵒᵖ X] [AddCommGroup Y] [Module Rᵐᵒᵖ Y]
    (e : Module.Basis ι Rᵐᵒᵖ X) (f : Module.Basis κ Rᵐᵒᵖ Y) (g : X →ₗ[Rᵐᵒᵖ] Y) (w : ι → Rˣ)
    (z : κ → Rˣ) :
    toMatrix (e.unitsSMul fun i => Units.opEquiv.symm (op (w i)))
        (f.unitsSMul fun i => Units.opEquiv.symm (op (z i))) g =
      Matrix.diagonal (fun a => ((z a)⁻¹ : Rˣ).val) * toMatrix e f g *
        Matrix.diagonal (fun a => (w a).val) := by
  ext b a
  set f' := f.unitsSMul fun i => Units.opEquiv.symm (op (z i)) with hf'
  have h : ∀ y, f.repr y b = f'.repr y b * op (z b : R) := fun y => by
    conv_lhs => rw [← f'.sum_repr y]
    simp_rw [hf', Module.Basis.unitsSMul_apply, ← hf', Units.smul_def, smul_smul]
    exact congrFun (f.repr_sum_self _) b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, toMatrix, toMatrix, Matrix.of_apply,
    Matrix.of_apply, h, unop_mul, unop_op, Units.inv_mul_cancel_left, Module.Basis.unitsSMul_apply,
    Units.smul_def, map_smul, map_smul, Finsupp.smul_apply]
  rfl

variable (C : BasedChainComplex R) (u v : ∀ n, Fin (C.rank n) → Rˣ)

theorem rescale_basis_apply (n : ℤ) (i : Fin (C.rank n)) :
    (rescale C u).basis n i = op (u n i : R) • C.basis n i :=
  Module.Basis.unitsSMul_apply (v := C.basis n)
    (w := fun i => Units.opEquiv.symm (op (u n i))) i

/-- The matrices of the differentials are multiplied by diagonal matrices. -/
theorem toMatrix_rescale (i j : ℤ) :
    toMatrix ((rescale C u).basis i) ((rescale C u).basis j) ((rescale C u).complex.d i j).hom =
      Matrix.diagonal (fun a => ((u j a)⁻¹ : Rˣ).val) *
        toMatrix (C.basis i) (C.basis j) (C.complex.d i j).hom *
          Matrix.diagonal (fun a => (u i a).val) :=
  toMatrix_unitsSMul (C.basis i) (C.basis j) _ (u i) (u j)

/-- Multiplying by units twice is multiplying by their products. -/
theorem rescale_rescale : rescale (rescale C u) v = rescale C fun n i => u n i * v n i := by
  unfold rescale
  congr 1
  refine funext fun n => Module.Basis.eq_of_apply_eq fun i => ?_
  rw [Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply,
    smul_smul]
  rfl

/-- Multiplying by `2` doubles every basis vector. -/
theorem rescale_rat_two (C : BasedChainComplex ℚ) (n : ℤ) (i : Fin (C.rank n)) :
    (rescale C fun _ _ => Units.mk0 2 two_ne_zero).basis n i = C.basis n i + C.basis n i :=
  (rescale_basis_apply C _ n i).trans (two_smul ℚᵐᵒᵖ _)

/-- Multiplying by `1` changes nothing. -/
theorem rescale_one : rescale C (fun _ _ => 1) = C := by
  unfold rescale
  congr 1
  refine funext fun n => Module.Basis.eq_of_apply_eq fun i => ?_
  rw [Module.Basis.unitsSMul_apply]
  exact one_smul _ _

/-- The complex `ℚ → ℚ`, `x ↦ x`, in the degrees `1` and `0` has the torsion `1` for the standard
bases and the torsion `2` when the basis vector of degree `1` is doubled. -/
theorem isReidemeisterTorsion_rescale :
    (rescale (scaledSimple (oneRank 1) (oneRank_finite 1) (1 : ℚ))
        fun n _ => if n = 1 then Units.mk0 (2 : ℚ) two_ne_zero else 1).IsReidemeisterTorsion
        (RingHom.id ℚ) (QuotientGroup.mk (Units.mk0 (2 : ℚ) two_ne_zero)) ∧
      (scaledSimple (oneRank 1) (oneRank_finite 1) (1 : ℚ)).IsReidemeisterTorsion
        (RingHom.id ℚ) 1 :=
  AcyclicTorsionSanity.isReidemeisterTorsion_rescale_rat_two

end Published2.BasedComplexRescaleSanity

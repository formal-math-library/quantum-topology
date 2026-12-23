import Canon.Algebra.Homology.BasedChainComplex.Sanity
import Canon.Published2.BasedComplex.Dual
import Canon.RingTheory.KTheory.K1
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Tests for the dual of a based chain complex

The bases are the dual bases; the matrices of the differentials are the conjugate transposes; a
complex of length `m` has a dual of length `m`; the dual of the dual has the matrices of the complex
itself; a multiplication by a complex number becomes the multiplication by its conjugate.
-/

namespace Published2.BasedComplexDualSanity

open CategoryTheory MulOpposite BasedModule Published2.BasedComplex
open scoped Matrix

universe u

variable {R : Type u} [Ring R]

/-- A linear map with the values `0` and `1` on a basis is a coordinate function. -/
theorem apply_eq_unop_repr {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (e : Module.Basis ι Rᵐᵒᵖ M) {φ : M →ₗ[Rᵐᵒᵖ] R} {a : ι}
    (h : ∀ b, φ (e b) = if a = b then 1 else 0) (x : M) : φ x = unop (e.repr x a) := by
  conv_lhs => rw [← e.sum_repr x, map_sum]
  simp only [map_smul, h, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact one_mul _

variable [StarRing R] (m : ℤ) (C : BasedChainComplex R)

/-- The coordinates of a linear map `φ` in the basis of the dual are its conjugated values. -/
theorem unop_repr_dual (j : ℤ) (φ : C.complex.X (m - j) →ₗ[Rᵐᵒᵖ] R) (b : Fin ((dual m C).rank j)) :
    unop (((dual m C).basis j).repr φ b) = star (φ (C.basis (m - j) b)) := by
  exact congrArg unop (Module.Basis.ofEquivFun_repr_apply _ _ _)

/-- The basis of the dual is the dual basis: its vectors are the coordinate functions. -/
theorem dual_basis_apply (j : ℤ) (a : Fin ((dual m C).rank j)) (x : C.complex.X (m - j)) :
    (show C.complex.X (m - j) →ₗ[Rᵐᵒᵖ] R from (dual m C).basis j a) x =
      unop ((C.basis (m - j)).repr x a) := by
  refine apply_eq_unop_repr (C.basis (m - j)) (a := a) (fun b => star_injective ?_) x
  refine ((unop_repr_dual m C j ((dual m C).basis j a) b).symm.trans
    (congrArg (fun f => unop (f b)) (Module.Basis.repr_self ((dual m C).basis j) a))).trans ?_
  rcases eq_or_ne a b with rfl | h
  · rw [Finsupp.single_eq_same]
    exact (star_one R).symm.trans (congrArg star (if_pos rfl).symm)
  · rw [Finsupp.single_eq_of_ne' h]
    exact (star_zero R).symm.trans (congrArg star (if_neg h).symm)

/-- The matrices of the differentials of the dual are the conjugate transposes. -/
theorem toMatrix_dual (i j : ℤ) :
    toMatrix ((dual m C).basis i) ((dual m C).basis j) ((dual m C).complex.d i j).hom =
      (toMatrix (C.basis (m - j)) (C.basis (m - i)) (C.complex.d (m - j) (m - i)).hom)ᴴ := by
  ext b a
  exact (unop_repr_dual m C j _ b).trans (congrArg star (dual_basis_apply m C i a _))

/-- The dual of a complex `C_m → ⋯ → C_0` has its terms in the same degrees. -/
theorem rank_dual_ne_zero (h : ∀ i, C.rank i ≠ 0 → 0 ≤ i ∧ i ≤ m) (j : ℤ)
    (hj : (dual m C).rank j ≠ 0) : 0 ≤ j ∧ j ≤ m := by
  have := h (m - j) hj
  omega

/-- The dual of the dual has the matrices of the complex itself. -/
theorem toMatrix_dual_dual (i j : ℤ) :
    toMatrix ((dual m (dual m C)).basis i) ((dual m (dual m C)).basis j)
        ((dual m (dual m C)).complex.d i j).hom =
      toMatrix (C.basis (m - (m - i))) (C.basis (m - (m - j)))
        (C.complex.d (m - (m - i)) (m - (m - j))).hom :=
  (toMatrix_dual m (dual m C) i j).trans <|
    (congrArg Matrix.conjTranspose (toMatrix_dual m C (m - j) (m - i))).trans
      (Matrix.conjTranspose_conjTranspose _)

open BasedChainComplex.Sanity

/-- The dual of the complex `R → R` whose differential is the multiplication by `a` is the complex
whose differential is the multiplication by `star a`. -/
theorem toMatrix_dual_twoTerm (a : R) (i j) :
    toMatrix ((dual 1 (twoTerm (op a))).basis 1) ((dual 1 (twoTerm (op a))).basis 0)
      ((dual 1 (twoTerm (op a))).complex.d 1 0).hom i j = star a := by
  have h0 : (⟨0, by decide⟩ : Fin (twoTermRank 1)) = i :=
    Subsingleton.elim (α := Fin 1) ⟨0, by decide⟩ i
  have h1 : ((twoTerm (op a)).complex.d 1 0).hom ((twoTerm (op a)).basis 1 i) = fun _ => op a := by
    refine (twoTerm_d_apply (op a) _).trans (funext fun _ => ?_)
    rw [h0]
    exact (congrArg (· * op a) ((congrFun (Pi.basisFun_apply _ _ i) i).trans
      (Pi.single_eq_same i 1))).trans (one_mul _)
  rw [toMatrix_dual]
  exact congrArg (fun x => star (unop ((twoTerm (op a)).basis 0 |>.repr x j))) h1

/-- **Example.** The dual of `ℂ → ℂ` with the differential `i` has the differential `-i`. -/
theorem toMatrix_dual_complex (i j) :
    toMatrix ((dual 1 (twoTerm (op Complex.I))).basis 1) ((dual 1 (twoTerm (op Complex.I))).basis 0)
      ((dual 1 (twoTerm (op Complex.I))).complex.d 1 0).hom i j = -Complex.I :=
  (toMatrix_dual_twoTerm Complex.I i j).trans Complex.conj_I

end Published2.BasedComplexDualSanity

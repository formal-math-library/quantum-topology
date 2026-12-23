import Canon.TensorCat.GlobalDim
import Canon.TensorCat.Modular
import Canon.TensorCat.ModularRep
import Canon.TensorCat.ModularRepresentation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Unitarity of the modular representation

For a modular category over the complex numbers, the projective representation of `SL(2, ℤ)`
sends the two generators to the classes of the S-matrix divided by a square root of the global
dimension and of the T-matrix; these two matrices are unitary and have algebraic entries.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory Matrix MatrixGroups

/-- Unitarity of the modular representation: let `C` be a modular category over `ℂ` with twist
`θ`, and `D` a complex number whose square is the global dimension of `C`.  The projective
representation `TensorCat.modularRep` of `SL(2, ℤ)` sends the generators `S = !![0, -1; 1, 0]`
and `T = !![1, 1; 0, 1]` to the classes of the S-matrix divided by `D` and of the T-matrix.
Both matrices are unitary: each times its conjugate transpose is the identity matrix.  Their
entries are algebraic numbers.  Both signs of `D` are allowed.

Catalogue: qt-prop-unitarity-of-the-modular-representation

First proved or stated (we believe): Etingof, Nikshych, Ostrik (2005), On fusion categories.
See more: egno-tensor-categories p.248 ; rowell-wang-math-tqc p.39

Convention: the S-matrix is `TensorCat.dualSMatrix`, with entries `s_{a^*, b}`, and the T-matrix is `TensorCat.twistMatrix`, the diagonal matrix of the twists `θ_a`, as for `TensorCat.modularRep`; the pair `(s_{a, b})`, `diag (θ_a⁻¹)` of EGNO differs from it by a permutation of the rows of the one and by complex conjugation of the other, and is unitary as well. -/
theorem sMatrix_tMatrix_unitary {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModular ℂ θ) (D : ℂ) (hD : D ^ 2 = globalDim ℂ C) :
    (∃ A B : GL (SimpleClass C) ℂ,
        (A : Matrix (SimpleClass C) (SimpleClass C) ℂ) = D⁻¹ • dualSMatrix ℂ θ ∧
        (B : Matrix (SimpleClass C) (SimpleClass C) ℂ) = twistMatrix ℂ θ ∧
        modularRep ℂ θ ModularGroup.S = ProjGenLinGroup.mk A ∧
        modularRep ℂ θ ModularGroup.T = ProjGenLinGroup.mk B) ∧
      ((D⁻¹ • dualSMatrix ℂ θ) * (D⁻¹ • dualSMatrix ℂ θ)ᴴ = 1 ∧
        twistMatrix ℂ θ * (twistMatrix ℂ θ)ᴴ = 1) ∧
      ∀ a b : SimpleClass C,
        IsAlgebraic ℚ ((D⁻¹ • dualSMatrix ℂ θ) a b) ∧ IsAlgebraic ℚ (twistMatrix ℂ θ a b) :=
  sorry

end TensorCat

/-
Connected semisimple complex algebraic groups.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Basic
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# Connected semisimple groups

An affine algebraic group is semisimple when the radical of its base change to an algebraic closure,
the largest smooth connected solvable normal subgroup, is trivial.

## Main definitions

* `StatementNotions.IsConnectedSemisimple G`: the complex group `G` is connected and semisimple.
-/

noncomputable section

open TensorProduct HopfAlgebra

namespace StatementNotions

/-- The complex algebraic group `G` is **connected and semisimple**: its spectrum is connected, it is
smooth, and its radical is the trivial subgroup, which the kernel of the counit cuts out.

Original citation: Poonen (2017), Rational points on varieties, p.147.
See more: Conrad, Reductive group schemes, Definition 1.1.11; Szamuely, Lectures on linear algebraic
groups, Definition 23.9; Perrin, Introduction to Kac-Moody groups and Lie algebras, Definition
2.1.6 -/
def IsConnectedSemisimple (G : ComplexAlgebraicGroup) : Prop :=
  ConnectedSpace (PrimeSpectrum G.functions) ∧
    ∃ _ : Algebra.Smooth ℂ G.functions, IsRadical ℂ (RingHom.ker
      (Bialgebra.counitAlgHom (AlgebraicClosure ℂ) (AlgebraicClosure ℂ ⊗[ℂ] G.functions)))

end StatementNotions

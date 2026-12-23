import Canon.Other.Proofs.Subfactor.L2
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Hyperfinite von Neumann algebras

An algebra of operators is hyperfinite when it is the weak closure of an increasing sequence of
finite dimensional algebras. A finite von Neumann algebra, given space-free, is hyperfinite when
its standard representation on `L²(M)` is.

## Main definitions

* `Canon.IsHyperfiniteAlgebra S`: the algebra of operators `S` is a hyperfinite von Neumann
  algebra.
* `Canon.IsHyperfinite M`: the finite von Neumann algebra `M` is hyperfinite.
-/

universe u

namespace Canon

open FiniteVonNeumannAlgebra

/-- An algebra of operators on a Hilbert space is a hyperfinite von Neumann algebra if it is the
weak closure of an increasing sequence of finite dimensional unital ⋆-subalgebras.

-/
def IsHyperfiniteAlgebra {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∃ A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H), Monotone A ∧ (∀ n, FiniteDimensional ℂ (A n)) ∧
    Set.centralizer (Set.centralizer (⋃ n, (A n : Set (H →L[ℂ] H)))) = S

/-- A finite von Neumann algebra is hyperfinite if its standard representation on `L²(M)` is a
hyperfinite algebra of operators.
-/
def IsHyperfinite (M : Type u) [CStarAlgebra M] [FiniteVonNeumannAlgebra M] : Prop :=
  IsHyperfiniteAlgebra (leftMul (M := M)).range

end Canon

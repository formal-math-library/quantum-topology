import Canon.Other.Proofs.Manifold.ChernSimons
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The Chern–Simons functional of a compact simple group

A compact Lie group is given as a closed group `G` of special unitary matrices. A connection on the
trivial `G`-bundle is then an `SU(N)`-connection with values in the Lie algebra of `G`, and its
Chern–Simons functional is taken in the basic inner product of `G`. The form `-tr` of `SU(N)` is a
multiple of the basic one on a simple Lie algebra `g`, by the Dynkin index of the embedding: the
least index of a copy of `su(2)` in `g`, which is that of a long root.

## Main definitions

* `Canon.matrixGroupLieAlgebra`: the Lie algebra of a closed group of special unitary matrices;
* `Canon.suTwoIndices`: the indices of the copies of `su(2)` in a Lie algebra of matrices;
* `Canon.IsGroupConnection`: a connection with values in it;
* `Canon.IsGroupChernSimonsInvariant`: the invariant in the basic inner product.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

attribute [local instance] LieRing.ofAssociativeRing

variable {N : ℕ}

/-- The Lie algebra of a closed group of special unitary matrices: the real Lie algebra of the
matrices whose one-parameter subgroup lies in the group.


-/
def matrixGroupLieAlgebra (G : Subgroup (Matrix.specialUnitaryGroup (Fin N) ℂ)) :
    LieSubalgebra ℝ (Matrix (Fin N) (Fin N) ℂ) :=
  LieSubalgebra.lieSpan ℝ _
    {X | ∀ t : ℝ, ∃ g ∈ G, (g : Matrix (Fin N) (Fin N) ℂ) = NormedSpace.exp (t • X)}

/-- The indices of the non-zero homomorphisms `f : su(2) → g`: the factors `j` by which `f`
multiplies the trace form, `tr (f X)² = j tr X²`. -/
def suTwoIndices (g : LieSubalgebra ℝ (Matrix (Fin N) (Fin N) ℂ)) : Set ℝ :=
  {j | ∃ f : matrixGroupLieAlgebra (⊤ : Subgroup (Matrix.specialUnitaryGroup (Fin 2) ℂ)) →ₗ⁅ℝ⁆ g,
    f ≠ 0 ∧ ∀ X, (Matrix.trace ((f X : Matrix (Fin N) (Fin N) ℂ) * (f X : Matrix (Fin N) (Fin N) ℂ))).re =
      j * (Matrix.trace ((X : Matrix (Fin 2) (Fin 2) ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ))).re}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- A connection on the trivial bundle of a closed group `G` of special unitary matrices: an
`SU(N)`-connection with values in the Lie algebra of `G`.


-/
def IsGroupConnection [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (G : Subgroup (Matrix.specialUnitaryGroup (Fin N) ℂ)) (A : MatrixOneForm I M N) : Prop :=
  IsSUConnection A ∧ ∀ x v, A x v ∈ matrixGroupLieAlgebra G

/-- `S` is the Chern–Simons invariant of a connection `A` for the compact simple group `G`: the
functional with the basic inner product in place of `-tr`. If `j` is the least index of a copy of
`su(2)` in the Lie algebra, that of a long root, then `-tr` is `j` times the basic inner product, so
`S` is the functional of `SU(N)` divided by `j`.


-/
def IsGroupChernSimonsInvariant [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [BoundarylessManifold I M] (o : ManifoldOrientation I M)
    (G : Subgroup (Matrix.specialUnitaryGroup (Fin N) ℂ)) (A : MatrixOneForm I M N) (S : ℝ) :
    Prop :=
  LieAlgebra.IsSimple ℝ (matrixGroupLieAlgebra G) ∧ IsGroupConnection G A ∧ ∃ j S₀ : ℝ,
    IsLeast (suTwoIndices (matrixGroupLieAlgebra G)) j ∧ IsChernSimonsInvariant o A S₀ ∧ S = S₀ / j

end Canon

end

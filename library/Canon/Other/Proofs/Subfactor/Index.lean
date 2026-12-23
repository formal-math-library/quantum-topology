import Canon.Other.Proofs.Subfactor.CondExp
import Canon.Other.Proofs.Subfactor.ModuleBasis

/-!
# The index of a subfactor

The Jones index of a subfactor `N` of `M` is the coupling constant of `L²(M)` over `N`.

## Main definitions

* `Canon.Subfactor.index N`: the Jones index `[M : N]`.
* `Canon.Subfactor.HasFiniteIndex N`: the index is finite.
-/

open scoped ENNReal

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- The action of a subfactor on `L²(M)` by left multiplication. -/
noncomputable def leftAction (N : Subfactor M) : N →⋆ₐ[ℂ] (L2 M →L[ℂ] L2 M) :=
  leftMul.comp N.toStarSubalgebra.subtype

/-- The Jones index `[M : N]` of a subfactor: the coupling constant of `L²(M)` over `N`.
-/
noncomputable def index (N : Subfactor M) : ℝ≥0∞ :=
  moduleDim N.leftAction

/-- A subfactor has finite index if its Jones index is not `∞`.
-/
def HasFiniteIndex (N : Subfactor M) : Prop :=
  N.index ≠ ∞

end Canon.Subfactor

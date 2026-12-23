import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.AlgebraicTopology.MooreComplex

universe w v u

open CategoryTheory Limits

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- An object `M` of the derived category `D(C)` is *connective* if `H^i(M) = 0` for all
`i > 0` (cohomological grading), i.e. `M` lies in `D^{≤ 0}` for the canonical t-structure.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, §1, unnumbered (before §2), p. 12.
Catalogue: nt-def-connective-object-coconnective-object. -/
def IsConnective (M : DerivedCategory C) : Prop :=
  DerivedCategory.IsLE M 0

/-- An object `M` of the derived category `D(C)` is *coconnective* if `H^i(M) = 0` for all
`i < 0` (cohomological grading), i.e. `M` lies in `D^{≥ 0}` for the canonical t-structure.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, §1, unnumbered (before §2), p. 12.
Catalogue: nt-def-connective-object-coconnective-object. -/
def IsCoconnective (M : DerivedCategory C) : Prop :=
  DerivedCategory.IsGE M 0

/-- An object `M` of the derived category `D(C)` is *discrete* if `H^i(M) = 0` for all
`i ≠ 0`, i.e. it is both connective and coconnective (it lies in the heart of the canonical
t-structure).
See more: Bhatt–Scholze, Prisms and prismatic cohomology, §1, unnumbered (before §2), p. 11.
Catalogue: nt-def-discrete-object-in-the-derived-category. -/
def IsDiscrete (M : DerivedCategory C) : Prop :=
  M.IsConnective ∧ M.IsCoconnective

end DerivedCategory

namespace CategoryTheory.SimplicialObject

open AlgebraicTopology

/-- A simplicial commutative ring `A` is *discrete* if its homotopy groups `π_i(A)` vanish for
all `i > 0`. Here `π_i(A)` is the `i`-th homology of the normalized Moore complex of the
underlying simplicial abelian group of `A`; no condition is put on `π_0(A)`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, §1, unnumbered (before §2), p. 11.
Catalogue: nt-def-discrete-object-in-the-derived-category. -/
def IsDiscrete (A : SimplicialObject CommRingCat.{u}) : Prop :=
  ∀ i : ℕ, 0 < i → IsZero (((normalizedMooreComplex AddCommGrpCat.{u}).obj
    (A ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)).homology i)

end CategoryTheory.SimplicialObject

import Canon.Other.Proofs.LinkHomology.Khovanov.Bracket
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Khovanov homology of an oriented link diagram

The bracket is shifted by the numbers of positive and negative crossings, and the homology of
its differential at `h = t = 0` is taken in each bidegree.
-/

namespace Canon.LinkHomology

variable {D : LinkDiagram}

namespace KhovanovGenerator

/-- The homological degree of a generator of an oriented diagram: its height less `n₋`.


-/
def homologicalDegree (g : KhovanovGenerator D.toUnorientedDiagram) : ℤ :=
  g.bracketHeight - D.numNegative

/-- The quantum degree of a generator of an oriented diagram: its bracket degree plus
`n₊ - 2 n₋`.


-/
def quantumDegree (g : KhovanovGenerator D.toUnorientedDiagram) : ℤ :=
  g.bracketDegree + D.numPositive - 2 * D.numNegative

end KhovanovGenerator

variable (R : Type*) [CommRing R] (D : LinkDiagram)

/-- The Khovanov differential of a diagram: that of its bracket at `h = t = 0`.



-/
def khovanovDifferential :
    (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.toUnorientedDiagram → R) :=
  bracketDifferential R D.toUnorientedDiagram 0 0

/-- The Khovanov chain group `C^{i,j}`: the span of the generators of homological degree `i` and
quantum degree `j`.

-/
def khovanovChains (i j : ℤ) : Submodule R (KhovanovGenerator D.toUnorientedDiagram → R) :=
  supportedChains R D.toUnorientedDiagram fun g =>
    g.homologicalDegree = i ∧ g.quantumDegree = j

/-- The cocycles of bidegree `(i, j)`: the kernel of the differential on `C^{i,j}`.

-/
def khovanovCycles (i j : ℤ) : Submodule R (KhovanovGenerator D.toUnorientedDiagram → R) :=
  khovanovChains R D i j ⊓ LinearMap.ker (khovanovDifferential R D)

/-- The coboundaries of bidegree `(i, j)`: the image of `C^{i-1,j}`.

-/
def khovanovBoundaries (i j : ℤ) : Submodule R (KhovanovGenerator D.toUnorientedDiagram → R) :=
  (khovanovChains R D (i - 1) j).map (khovanovDifferential R D)

/-- The Khovanov homology `H^{i,j}` of a diagram over a commutative ring: cocycles of bidegree
`(i, j)` modulo coboundaries.



-/
abbrev khovanovHomology (i j : ℤ) : Type _ :=
  khovanovCycles R D i j ⧸ (khovanovBoundaries R D i j).comap (khovanovCycles R D i j).subtype

end Canon.LinkHomology

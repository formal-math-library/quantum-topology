import Canon.Other.Proofs.LinkHomology.Khovanov.Homology
import Mathlib.Algebra.Field.Rat

/-!
# Lee homology and its quantum filtration

Lee's theory is the deformation of the Khovanov bracket at `h = 0`, `t = 1`, with rational
coefficients. Its differential does not keep the quantum degree but never lowers it, so the
generators of quantum degree at least `j` span a filtration of the complex, which passes to the
homology.

The homology is that of the whole complex, all homological degrees at once.
-/

namespace Canon.LinkHomology

open KhovanovGenerator

variable (D : LinkDiagram)

/-- Lee's differential on the rational vector space spanned by all labelled resolutions of a
diagram: the cube differential for the algebra with `x * x = 1` and
`Δ x = x ⊗ x + 1 ⊗ 1`.

-/
def leeDifferential :
    (KhovanovGenerator D.toUnorientedDiagram → ℚ) →ₗ[ℚ]
      (KhovanovGenerator D.toUnorientedDiagram → ℚ) :=
  bracketDifferential ℚ D.toUnorientedDiagram 0 1

/-- The boundaries of Lee's complex, as a submodule of its cycles.


-/
abbrev leeBoundaries : Submodule ℚ (LinearMap.ker (leeDifferential D)) :=
  (LinearMap.range (leeDifferential D)).comap (LinearMap.ker (leeDifferential D)).subtype

/-- Lee homology `Kh'`: the cycles of Lee's complex modulo boundaries, in all homological degrees
together.


-/
def leeHomology : Type :=
  LinearMap.ker (leeDifferential D) ⧸ leeBoundaries D
deriving AddCommGroup, Module ℚ

/-- The class of a cycle in Lee homology. -/
def leeClass : LinearMap.ker (leeDifferential D) →ₗ[ℚ] leeHomology D := Submodule.mkQ _

/-- The quantum filtration of the Lee complex: the `j`-th piece is spanned by the generators of
quantum degree at least `j`.


-/
def leeFiltration (j : ℤ) : Submodule ℚ (KhovanovGenerator D.toUnorientedDiagram → ℚ) :=
  supportedChains ℚ D.toUnorientedDiagram fun g => j ≤ g.quantumDegree

/-- The filtration induced on Lee homology: a class lies in the `j`-th piece when some cycle
representing it lies in the `j`-th piece of the complex.

-/
def leeHomologyFiltration (j : ℤ) : Submodule ℚ (leeHomology D) :=
  ((leeFiltration D j).comap (LinearMap.ker (leeDifferential D)).subtype).map (leeClass D)

end Canon.LinkHomology

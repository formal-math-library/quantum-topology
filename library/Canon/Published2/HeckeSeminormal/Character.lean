import Canon.Published2.HeckeSeminormal.Representation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The irreducible characters of the Hecke algebra of type A

The character of a Young diagram with `n` cells is the trace in the seminormal representation of the
Hecke algebra on `n` strands that belongs to the diagram.

## Main definition

* `Published2.HeckeSeminormal.character ht n μ`: the character.
-/

namespace Published2.HeckeSeminormal

open HeckeAlgebraB.ContentRep

variable {R : Type*} [CommRing R] {t : Rˣ}

/-- The **irreducible character** of the Hecke algebra on `n` strands that belongs to the Young
diagram `μ` with `n` cells: the functional that sends an element to its trace in the simple module
`V_μ`.

See more: maulik-stable-pairs-homfly p.28
Convention: `t = z ^ 2` for the parameter `z` of the source, and `T i = z g_i`; `t` is a unit of a commutative ring for which all quantum integers `[1], [2], …` are units; the character is zero if `μ` does not have `n` cells. -/
noncomputable def character (ht : Admissible t) (n : ℕ) (μ : YoungDiagram) :
    HeckeAlgebraB R ((t : R) - 1) t n →ₗ[R] R :=
  Matrix.traceLinearMap (StandardTableau n μ) R R ∘ₗ (representation ht n μ).toLinearMap

end Published2.HeckeSeminormal

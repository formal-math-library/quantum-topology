/-
The chain complex of the spine dual to a triangulation, with twisted coefficients.
-/
import Canon.Lemmas.Links2.TwistedSpine.Boundary
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The twisted chain complex of the dual spine

The boundary maps of the dual spine of a triangulation, with local coefficients, form a chain
complex in the degrees `0`, `1` and `2`.

## Main definition

* `Published2.TwistedSpine.chainComplex A`: this chain complex.
-/

universe u v w

open CategoryTheory TuraevViro

noncomputable section

namespace Published2.TwistedSpine

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M} {R : Type v} [Ring R]
  {V : T.Tet → Type w} [∀ t, AddCommGroup (V t)] [∀ t, Module R (V t)] (A : Coefficients T R V)

/-- The chains on the `n`-dimensional cells of the dual spine. -/
def chains : ℕ → ModuleCat.{w} R
  | 0 => .of R (∀ t, V t)
  | 1 => .of R (∀ f : T.Face, V (T.side (f, false)).1)
  | 2 => .of R (edgeChains A.transport)
  | _ + 3 => .of R PUnit

/-- The boundary map from the chains of degree `n + 1` to those of degree `n`. -/
def boundary : ∀ n, chains A (n + 1) ⟶ chains A n
  | 0 => ModuleCat.ofHom (faceBoundary A)
  | 1 => ModuleCat.ofHom (edgeBoundary A)
  | _ + 2 => 0

/-- The **twisted chain complex of the dual spine** of a triangulation: the cellular chain complex
of the spine with local coefficients.  It has a copy of the fibre for every tetrahedron in degree
`0`, for every face in degree `1` and for every edge in degree `2`, and vanishes above.  For an
ideal triangulation of a hyperbolic 3-manifold, and the adjoint representation of its holonomy, the
torsion of this complex is the adjoint torsion of the manifold.

See more: standard textbooks -/
def chainComplex : ChainComplex (ModuleCat.{w} R) ℕ :=
  .of (chains A) (boundary A) fun
    | 0 => ModuleCat.hom_ext (LinearMap.ext (faceBoundary_edgeBoundary A))
    | _ + 1 => Limits.zero_comp

end Published2.TwistedSpine

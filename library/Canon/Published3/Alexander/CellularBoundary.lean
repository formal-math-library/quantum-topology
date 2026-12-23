/-
The boundary map of the 2-cells in a covering of the complex of a group presentation.
-/
import Canon.Published3.Alexander.FoxJacobian
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The cellular boundary map of a presentation

The complex of a group presentation has one vertex, an edge for every generator and a 2-cell for
every relator, glued along the edges that the relator names.  The edges and the 2-cells of its
coverings generate free modules over a group ring, and Fox's free derivatives of the relators are
the coefficients of the boundary map between them.

## Main definition

* `Published3.cellularBoundary φ r`: the boundary map from the 2-cells to the edges.
-/

namespace Published3

variable {α ι R : Type*} [DecidableEq α] [Ring R]

/-- The **cellular boundary map** `∂ : C₂ → C₁` of a covering of the complex of the group
presentation with generators `x_j` and relators `r_i`.  The modules `C₂` and `C₁` are free over `R`,
with a basis element `f_i` for every relator and `[x_j]` for every generator, and `∂ f_i = [r_i]` is
the chain of the edges through which the relator runs.  For words `w` this chain is given by the
rules `[1] = 0`, `[x_j w] = [x_j] + φ(x_j) [w]` and `[x_j⁻¹ w] = φ(x_j)⁻¹ ([w] - [x_j])`, so that
its coefficients are the images of the Fox derivatives of the relator.

For the covering with the group `Q` of covering transformations the ring `R` is the group ring
`k[Q]` and `φ` sends a word to its class in `Q`.  Then `C₂` has a basis over `k` with one 2-cell for
every relator and every element of `Q`, and `C₁` one with an edge for every generator and every
element of `Q`: this is the cellular chain complex of the Cayley complex.

See more: bigelow-braid-groups-linear p.11
Convention: modules are left modules; the source takes the relators of one group and Laurent polynomials as ring, here relators, ring and homomorphism are arbitrary; for infinitely many generators the target is the larger module of all functions on the generators. -/
noncomputable def cellularBoundary (φ : FreeGroup α →* R) (r : ι → FreeGroup α) :
    (ι →₀ R) →ₗ[R] α → R :=
  Finsupp.linearCombination R (foxJacobian φ r)

end Published3

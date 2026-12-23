/-
Triples of a closed oriented 3-manifold, a coloured ribbon graph in it and a cohomology class of
the complement of the graph.
-/
import Canon.Bordism.Basic
import Canon.CGP.CompatibleTriple
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# The triples `(M, T, ω)`

The invariants of 3-manifolds built from the unrolled quantum group of `sl(2)` are invariants of
triples `(M, T, ω)`: a closed oriented 3-manifold `M`, a ribbon graph `T` in `M` coloured by weight
modules, and a class `ω` of `H¹(M ∖ T; ℂ/2ℤ)`.  They are asked to be compatible
(`CGP.IsCompatible`) and, in the simplest case, to have an edge with a projective colour.

## Main definitions

* `Published3.ColouredTriple r`: the triples at level `r`.
* `Published3.HasProjectiveEdge T`: an edge of the ribbon graph `T` has a projective colour.
-/

open CategoryTheory AlgebraicTopology BordismB RibbonGraphB
open QuantumGroup.UnrolledSl2 (WeightModuleB)
open scoped Manifold ContDiff

namespace Published3

/-- A **triple** `(M, T, ω)` at level `r ≥ 1`: a closed oriented 3-manifold `M`, a ribbon graph `T`
in `M` coloured by the weight modules of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}`,
and a cohomology class `ω` of the complement of `T` with coefficients in the abelian group `ℂ/2ℤ`.

By universal coefficients `ω` is a homomorphism from `H₁(M ∖ T; ℤ)` to `ℂ/2ℤ`.  No condition ties
`ω` to the colours: a triple is compatible when `CGP.IsCompatible r T ω` holds.  The graph may be
empty, and `M` may have several components, or none.

See more: bcgp-non-semisimple-tqft p.8
See more: costantino-geer-patureau-surgery-non-semisimple p.11
Convention: `M` is closed, as it must be to have the surgery presentations of the sources, and need not be connected; the graph has no free ends. -/
structure ColouredTriple (r : ℕ) [NeZero r] where
  /-- The closed oriented 3-manifold `M`. -/
  manifold : ClosedOrientedManifold 3
  /-- The coloured ribbon graph `T` in `M`. -/
  graph : InManifold (WeightModuleB r) manifold.orientation
  /-- The class `ω` of `H¹(M ∖ T; ℂ/2ℤ)`. -/
  cohomologyClass :
    singularCohomologyB ℤ ↥(graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1

/-- The ribbon graph `T` of an oriented 3-manifold, coloured by objects of `C`, **has an edge whose
colour is projective**: one of its ribbons or annuli is coloured by a projective object of `C`.
For the category `C` of weight modules of the unrolled quantum group of `sl(2)` this is the
condition on the graph in the definition of an admissible triple.

See more: bcgp-non-semisimple-tqft p.8 -/
def HasProjectiveEdge {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {o : Manifold.Orientation I M} (T : InManifold C o) : Prop :=
  ∃ (e : Set M) (X : C), T.IsEdge e X ∧ Projective X

end Published3

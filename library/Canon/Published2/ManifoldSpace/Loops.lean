import Canon.Published2.FamilyLoops
import Canon.Published2.ManifoldSpace.Space
import Mathlib.AlgebraicTopology.TopologicalSimplex

/-!
# Loops in spaces of submanifolds

The spaces of submanifolds with a tangential structure are based at the empty manifold. Their loop
spaces consist of the families over a cube that vanish at the boundary of the cube; scanning leads
to them from the cobordism category.

## Main definitions

* `Published2.ManifoldSpace.loopSpace`: the `q`-fold loop space, as a simplicial set.
* `Published2.ManifoldSpace.loopSpaceInclusion`: the map of loop spaces induced by an inclusion.
-/

open CategoryTheory Opposite

universe u v

noncomputable section

namespace Published2.ManifoldSpace

variable {V : Type u} {Y : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Y]
  {n : ℕ∞} {d : ℕ} {U : Set V} {ξ : Y → Submodule ℝ V}

/-- The `q`-fold **loop space** of a space of submanifolds of `U` with a `ξ`-structure, based at the
empty manifold, as a simplicial set. A simplex is a continuous family of such manifolds over the
product of a topological simplex with the `q`-dimensional cube that is empty over the boundary of
the cube. The space `G` is the space of all these manifolds or a subspace of it that contains the
empty one.

See more: schommer-pries-invertible-tft p.26
See more: schommer-pries-invertible-tft p.27
Convention: the loop space is the simplicial set of its families over the topological simplices, in place of a topological space. -/
def loopSpace (G : Subfunctor (structuredFamilies n d U ξ))
    (hG : emptyFamily n d U ξ (op (TopCat.of PUnit)) ∈ G.obj _) (q : ℕ) : SSet.{max u v} :=
  SimplexCategory.toTop₀.op ⋙ FamilyLoops.loops G.toFunctor ⟨emptyFamily n d U ξ _, hG⟩ q

/-- The map of `q`-fold loop spaces that is induced by the inclusion of the subspace `G` of the
space of submanifolds with a `ξ`-structure into a larger subspace `G'`.

See more: standard textbooks -/
def loopSpaceInclusion {G G' : Subfunctor (structuredFamilies n d U ξ)} (h : G ≤ G')
    (hG : emptyFamily n d U ξ (op (TopCat.of PUnit)) ∈ G.obj _) (q : ℕ) :
    loopSpace G hG q ⟶ loopSpace G' (h _ hG) q :=
  Functor.whiskerLeft _ (FamilyLoops.loopsMap (Subfunctor.homOfLe h) rfl q)

end Published2.ManifoldSpace

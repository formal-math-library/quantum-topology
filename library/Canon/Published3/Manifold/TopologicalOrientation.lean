/-
The orientation in local homology which belongs to an orientation of the tangent spaces.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.Lemmas.Manifold.LocalCycle
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.TopManifold.Orientation

/-!
# The topological orientation of an oriented smooth manifold

A smooth manifold is oriented by orientations of its tangent spaces, a topological manifold by
generators of its local homology groups.  In a chart, an affine simplex around a point whose edge
vectors form a positive frame gives the generator that belongs to the orientation of the tangent
space.

## Main definition

* `Published3.IsTopologicalOrientation o μ`.
-/

open AlgebraicTopology Module

namespace Published3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The orientation `μ` of the manifold `M` in local homology is the **topological orientation**
that belongs to the orientation `o` of its tangent spaces.  At every interior point `x` the class
`μ_x`, seen in `H_n(M, M ∖ x; ℤ)`, is that of a singular chain which represents `o` at `x`: of an
affine simplex around `x`, in the chart at `x`, whose edge vectors form a positively oriented frame,
or of minus a simplex whose frame is negatively oriented.

Original citation: Bredon, Topology and Geometry.
See more: standard notion (Friedl, Algebraic Topology I–VI, Prop 86.11 (and its proof); Lemma 86.3; §41.1
(orientation of the simplex); Cohen, Bundles, Homotopy, and Manifolds, Definition 1.2)
Convention: the frame of a simplex with vertices `a_0, …, a_n` is `(a_1 - a_0, …, a_n - a_0)`, as for the fundamental cycles `Manifold.IsFundamentalCycle`; `n` is the dimension of `M`, since otherwise a nonempty `M` has no orientation `μ`. -/
def IsTopologicalOrientation (o : Manifold.Orientation I M) {n : ℕ}
    (μ : TopManifold.Orientation n M) : Prop :=
  ∀ x : ↥(TopManifold.manifoldInterior n M), ∃ z : singularChain M n,
    Manifold.IsLocalCycleAt o z x ∧ relChainClass {(x : M)}ᶜ n z =
      (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x n).hom
        (μ.toFun x).val

end Published3

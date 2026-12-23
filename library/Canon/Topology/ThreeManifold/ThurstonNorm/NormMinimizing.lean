import Canon.AlgebraicTopology.SingularHomology.GromovNorm
import Canon.Topology.ThreeManifold.TwoSided
import Canon.Surface.ThurstonComplexity
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Thurston-norm-minimising surfaces

* `ContinuousMap.IsNormMinimizing`: the surface has the least complexity in its homology class.
-/

open scoped Manifold

universe u

/-- The compact oriented surface `f : F → M`, properly embedded in the compact orientable
3-manifold `M`, is *Thurston-norm-minimising*: its Thurston complexity `χ₋` is at most that of
every such surface with the same class in `H₂(M, ∂M; ℝ)`. The surfaces may be disconnected or empty.

Properly embedded means that `f` is a closed embedding with a bicollar and takes the boundary of `F`
into that of `M`. An orientation is a fundamental cycle modulo the boundary: `o` orients `F`, and
its image represents the class of the surface; `M` is orientable because it has such a cycle.

See more: lackenby-algorithms-3-manifold-theory p.31
Convention: The manifolds are topological and lie in one universe. The bicollar excludes only wild surfaces, since an oriented surface in an orientable 3-manifold is two-sided. -/
def ContinuousMap.IsNormMinimizing {F M : Type u} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [CompactSpace F] [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M] [T2Space M] (f : C(F, M))
    (o : (TopCat.of F).OrientingCycle ((𝓡∂ 2).boundary F) 2)
    (_hM : Nonempty ((TopCat.of M).OrientingCycle ((𝓡∂ 3).boundary M) 3)) : Prop :=
  (f.IsTwoSided ∧ f '' (𝓡∂ 2).boundary F ⊆ (𝓡∂ 3).boundary M) ∧
    ∀ (F₂ : Type u) [TopologicalSpace F₂] [ChartedSpace (EuclideanHalfSpace 2) F₂]
      [CompactSpace F₂] (f₂ : C(F₂, M))
      (o₂ : (TopCat.of F₂).OrientingCycle ((𝓡∂ 2).boundary F₂) 2),
      (f₂.IsTwoSided ∧ f₂ '' (𝓡∂ 2).boundary F₂ ⊆ (𝓡∂ 3).boundary M) →
      ((TopCat.of M).relativeBoundaries ((𝓡∂ 3).boundary M) 2).mkQ
          (TopCat.pushRealChain (TopCat.ofHom f₂) 2 o₂.cycle) =
        ((TopCat.of M).relativeBoundaries ((𝓡∂ 3).boundary M) 2).mkQ
          (TopCat.pushRealChain (TopCat.ofHom f) 2 o.cycle) →
      Surface.chiMinus F ≤ Surface.chiMinus F₂

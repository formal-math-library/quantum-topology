import Canon.Manifold.FundamentalCycle
import Canon.Manifold.HomologyIntersectionForm

/-!
# Isometric intersection forms and orientations of boundaries

The two hypotheses of the classification of simply connected 4-manifolds up to homeomorphism:
two oriented manifolds have isometric intersection forms on their middle homology, and a
homeomorphism of their boundaries carries the boundary orientation of one to that of the other.

## Main definitions

* `TopologicalFour.HCobordism.IsometricIntersectionForms o o' k`: the intersection forms on
  `H_k` are isometric.
* `TopologicalFour.HCobordism.PreservesBoundaryOrientation o o' f`: the homeomorphism `f` of the
  boundaries carries `∂[M, ∂M]` to `∂[M', ∂M']`.
-/

open scoped Manifold
open CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace TopologicalFour.HCobordism

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}

/-- The oriented manifolds `(M, o)` and `(M', o')` of dimension `2k` have **isometric intersection
forms**: there are an intersection form `Q` on `H_k(M; ℤ)`, an intersection form `Q'` on
`H_k(M'; ℤ)`, and an isomorphism of these groups carrying `Q` to `Q'`.  A boundary is allowed.

See more: fnop-foundations-four-manifolds p.100
Convention: the form of a manifold with boundary is the one of `Manifold.IsHomologyIntersectionForm`, on all of `H_k(M; ℤ)`, torsion included; an isometry is any isomorphism of the groups preserving the values. -/
def IsometricIntersectionForms {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {M' : Type v} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' 1 M'] (o : Manifold.Orientation I M) (o' : Manifold.Orientation I' M')
    (k : ℕ) : Prop :=
  ∃ (Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))
    (Q' : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{v} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of M')))
    (e : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) ≃ₗ[ℤ]
      ((singularHomologyFunctor (ModuleCat.{v} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of M')),
    Manifold.IsHomologyIntersectionForm o Q ∧ Manifold.IsHomologyIntersectionForm o' Q' ∧
      ∀ x y, Q' (e x) (e y) = Q x y

/-- The homeomorphism `f : ∂M ≃ ∂M'` between the boundaries of compact oriented manifolds
**preserves the boundary orientations**: it carries the class `∂[M, ∂M]` to `∂[M', ∂M']`.  In
detail, there are fundamental cycles `z` of `M` and `z'` of `M'`, chains `c` of `∂M` and `c'` of
`∂M'` which the inclusions carry to `∂z` and `∂z'`, and a chain of `∂M'` with boundary
`f c - c'`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.173.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Proposition 87.27(1)
Convention: a boundary is oriented by the image of the fundamental class under the connecting map, with no sign, on both sides alike; no smoothness of `f` is asked; fundamental cycles exist only for compact manifolds, and the degree is taken positive, so other manifolds have no such `f`. -/
def PreservesBoundaryOrientation {M M' : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    (o : Manifold.Orientation I M) (o' : Manifold.Orientation I' M')
    (f : I.boundary M ≃ₜ I'.boundary M') : Prop :=
  ∃ (n : ℕ) (z : singularChain M (n + 1)) (z' : singularChain M' (n + 1))
    (c : singularChain (I.boundary M) n) (c' : singularChain (I'.boundary M') n)
    (w : singularChain (I'.boundary M') (n + 1)),
    Manifold.IsFundamentalCycle o z ∧ Manifold.IsFundamentalCycle o' z' ∧
      Finsupp.mapDomain
          ((TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id M).restrict (I.boundary M)))).app
            (op ⦋n⦌)) c = singularChainBoundary M (n + 1) z ∧
      Finsupp.mapDomain
          ((TopCat.toSSet.map (TopCat.ofHom
            ((ContinuousMap.id M').restrict (I'.boundary M')))).app (op ⦋n⦌)) c' =
        singularChainBoundary M' (n + 1) z' ∧
      singularChainBoundary (I'.boundary M') (n + 1) w =
        Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom (f : C(_, _)))).app (op ⦋n⦌)) c - c'

end TopologicalFour.HCobordism

end

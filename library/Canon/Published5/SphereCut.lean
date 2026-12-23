/-
Cutting a decorated cobordism along a sphere, after Blanchet, Costantino, Geer and Patureau-Mirand.
-/
import Canon.CGP.DecoratedCobordism
import Canon.Published5.SphereSum
import Canon.QuantumGroup.UnrolledSimple

/-!
# Cutting a decorated cobordism along a sphere

A decorated cobordism `M` which contains a 2-sphere that its ribbon graph crosses in two points of
the colour `V_α` can be cut along the sphere.  A ball with an unknotted arc of the same colour is
then glued to each of the two new boundary spheres.  So a piece `S² × B¹` of `M` is replaced by
`B³ × S⁰`.  Read the other way, `M` comes from the new cobordism `M'` by removing two disjoint balls
and gluing their boundary spheres, which is a 1-surgery on `M'`.

## Main definitions

* `Published5.DecoratedCobordism.IsSphereCut α M M'`: cutting the decorated cobordism `M` along a
  sphere which its graph crosses twice in the colour `V_α`, and filling with balls, gives `M'`.
-/

open AlgebraicTopology CGP Metric QuantumGroup.UnrolledSl2 RibbonGraphB Set
open Published5.IsSphereSum (IsArc outside)
open scoped Manifold Topology

noncomputable section

namespace Published5.DecoratedCobordism

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

/-- **Cutting along a sphere.**  The decorated cobordism `M'` is obtained from the decorated
cobordism `M` by replacing a cylinder over the sphere `S_α`, which has two marked points of the
colour `V_α` and of opposite signs, by two balls with one unknotted arc of the colour `V_α` each.
In other words `M` is obtained from `M'` by removing two such balls and gluing their boundary
spheres.

In full: there are balls `i₁, i₂ : ℝ³ → M'`, a map `f : M' → M`, and vectors `p` and `v` of space,
such that

* `f` presents the manifold of `M` as that of `M'` without the two balls, with the boundary spheres
  glued (`Published5.IsSelfSum.IsGluing`), and near the boundary it carries the collars of the two
  ends of `M'` to those of `M`;
* the graph of `M'` runs through the first ball in the direction `p` and through the second ball in
  the direction `-p`, both times in one straight arc of the colour `V_α` and framed by `v`, and it
  has no coupons there (`Published5.IsSphereSum.IsArc`);
* the graph of `M` is the part of the graph of `M'` outside the two balls, joined along the sphere;
* the cohomology classes of `M` and `M'` have the same restriction to the complement of the balls;
* the weights of `M` and `M'` are equal.

The manifold of `M'` can have one component more than that of `M`, when the sphere separates.

See more: bcgp-non-semisimple-tqft p.22
Convention: a relation between representatives whose boundaries have collars; `α` is any complex number, where the source takes `(ℂ ∖ ℤ) ∪ r ℤ`; the source's surgery for `p = 3`, read backwards, decorated as in its Proposition 4.8; balls are charts on all of `ℝ³`, glued by the inversion in the unit sphere. -/
def IsSphereCut (α : ℂ) (M M' : DecoratedCobordism S S') : Prop :=
  ∃ (i₁ i₂ : EuclideanSpace ℝ (Fin 3) → M'.toBordismB.carrier)
    (f : M'.toBordismB.carrier → M.toBordismB.carrier) (p v : EuclideanSpace ℝ (Fin 3)),
    IsSelfSum.IsGluing M'.toBordismB.orientation M.toBordismB.orientation i₁ i₂ f ∧
    (∀ᶠ t in 𝓝 (0 : EuclideanHalfSpace 1),
      (∀ x, f (M'.toBordismB.inCollar (t, x)) = M.toBordismB.inCollar (t, x)) ∧
        ∀ x, f (M'.toBordismB.outCollar (t, x)) = M.toBordismB.outCollar (t, x)) ∧
    IsArc i₁ M'.graph.figure (some (typicalModule r α)) p v ∧
    IsArc i₂ M'.graph.figure (some (typicalModule r α)) (-p) v ∧
    ManifoldFigure.IsSame (outside (𝓡∂ (2 + 1)) M'.graph.figure (i₁ '' ball 0 1 ∪ i₂ '' ball 0 1) f)
      M.graph.figure ∧
    (∃ c : relativeCohomology ℤ ↥(M'.graph.support ∪ (i₁ '' ball 0 1 ∪ i₂ '' ball 0 1))ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' (M'.toBordismB.inEnd '' range S.base ∪
          M'.toBordismB.outEnd '' range S'.base)) 1,
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id c
        M'.cohomologyClass ∧
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f c
        M.cohomologyClass) ∧
    M.weight = M'.weight

end Published5.DecoratedCobordism

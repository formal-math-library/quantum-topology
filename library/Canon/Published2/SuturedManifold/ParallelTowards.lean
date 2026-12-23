/-
Boundary curves of a surface that are parallel towards a distinguished suture.
-/
import Canon.Published2.SuturedManifold.Decorated
import Canon.Published2.SuturedManifold.Parts
import Canon.Topology.ThreeManifold.TwoSided

/-!
# Boundary curves parallel towards a `u`-suture

A sutured manifold may be decomposed along a surface some of whose boundary curves are trivial: such
a curve and some `u`-sutures bound a planar surface in the boundary.  In the simplest case this is
an annulus with a single `u`-suture at its other end.  The surface should then be oriented so that
it continues into the annulus with the orientation of the boundary.

## Main definitions

* `Published2.SuturedManifold.IsTrivialisingAnnulus γ C A`: the annulus `A` in the boundary leads
  from the curve `C` to a `u`-suture.
* `Published2.SuturedManifold.IsParallelTowards γ B C`: the boundary curve `C` of a surface is
  parallel towards a `u`-suture.
-/

open scoped Manifold ContDiff
open Set Topology

namespace Published2.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : DecoratedSuturedManifold o)

/-- The subset `A` of the boundary is a **trivialising annulus** for the curve `C`: an annulus in
`R₊(M)` or in `R₋(M)` one of whose boundary circles is `C`, which is disjoint from the sutures,
while the other one is a `u`-suture.

See more: lackenby-certification-knottedness p.10 ; lackenby-certification-knottedness p.18
Convention: `R₊(M)` and `R₋(M)` are taken closed up to the sutures, as in the source. -/
def IsTrivialisingAnnulus (C A : Set M) : Prop :=
  (A ⊆ positivePart γ.toSuturedManifold ∨ A ⊆ negativePart γ.toSuturedManifold) ∧
    Disjoint C (sutures γ.toSuturedManifold) ∧
      ∃ i ∈ γ.uSutures, ∃ e : C(Circle × unitInterval, M), IsEmbedding e ∧ range e = A ∧
        e '' {p | p.2 = 0} = C ∧ e '' {p | p.2 = 1} = range (γ.suture i)

/-- The boundary curve `C` of a transversely oriented surface in `M` is **parallel towards a
`u`-suture**: it has a trivialising annulus `A` whose transverse orientation agrees with that of the
surface near `C`.  In `R₊(M)`, where the transverse orientation of `A` points out of `M`, this means
that `A` leaves `C` on the negative side of the surface, and in `R₋(M)` on the positive side.

The surface is the image of `f`, and the coordinate of the bicollar `B` grows in the direction of
its transverse orientation.

See more: lackenby-certification-knottedness p.18
Convention: for any embedded surface with a bicollar. -/
def IsParallelTowards {F : Type*} [TopologicalSpace F] {f : C(F, M)} (B : f.Bicollar) (C : Set M) :
    Prop :=
  C ⊆ range f ∧ ∃ A, IsTrivialisingAnnulus γ C A ∧
    ((A ⊆ positivePart γ.toSuturedManifold ∧
        ∀ x ∈ C, ∀ᶠ y in 𝓝[A \ C] x, y ∈ B.toFun '' {p | p.2 < 0}) ∨
      (A ⊆ negativePart γ.toSuturedManifold ∧
        ∀ x ∈ C, ∀ᶠ y in 𝓝[A \ C] x, y ∈ B.toFun '' {p | 0 < p.2}))

end Published2.SuturedManifold

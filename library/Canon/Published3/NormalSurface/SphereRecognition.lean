/-
Casson's algorithm for the recognition of the 3-sphere.
-/
import Canon.AlgebraicTopology.HomologySphere
import Canon.Published3.NormalSurface.Crushing
import Canon.TopManifold.Closed

/-!
# The recognition of the 3-sphere

To find out whether a triangulated 3-manifold is the 3-sphere one makes its triangulation smaller by
crushing it along normal spheres.  When only trivial normal spheres are left, almost normal spheres
decide.

## Main definitions

* `Published3.HasSphereReduction g`: the triangulation `g` can be crushed to one with an almost
  normal sphere in each component.
* `Published3.IsRecognisedAsSphere g`: the algorithm answers that `g` triangulates the 3-sphere.
-/

namespace Published3

open Metric

universe u

/-- The triangulation `g'` arises from the triangulation `g` by crushing along a non-trivial normal
sphere. -/
def IsSphereCrushing (g g' : Σ τ : Type u, TetrahedralGluing τ) : Prop :=
  ∃ (S : Set g.2.space) (x : g.1 × Fin 10 → ℕ)
    (h : TetrahedralGluing (uncrushed (polarization fun t k => x (t, (k.natAdd 4).castAdd 3)))),
    IsNontrivialNormalSphere g.2 S ∧ g.2.HasPieceCoordinates S x ∧ IsCrushing g.2 _ h ∧ g' = ⟨_, h⟩

/-- The triangulation `g` can be crushed along non-trivial normal spheres, one after the other,
until there are none, and then there is an almost normal sphere in each component of the space.  It
may happen that no tetrahedra are left. -/
def HasSphereReduction {τ : Type u} (g : TetrahedralGluing τ) : Prop :=
  ∃ g' : Σ τ : Type u, TetrahedralGluing τ, Relation.ReflTransGen IsSphereCrushing ⟨τ, g⟩ g' ∧
    (∀ S, ¬ IsNontrivialNormalSphere g'.2 S) ∧
      ∀ v : g'.2.space, ∃ S ⊆ connectedComponent v, g'.2.IsAlmostNormalSurface S ∧
        ¬ g'.2.HasParallelTube S ∧ Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The answer of **Casson's algorithm** for the triangulation `g` is that its space is the
3-sphere.  The algorithm first checks that the space is a closed 3-manifold with the homology of the
3-sphere.  Then it crushes the triangulation along non-trivial normal spheres until there are none,
and looks for an almost normal sphere in each component of what is left.

See more: schleimer-sphere-recognition-lies p.26
Convention: any non-trivial normal sphere may be used, not only a fundamental one, and the components with almost normal spheres are removed together; the tube of an almost normal annulus joins discs of different types, as every triangulation has spheres with a tube between parallel links. -/
def IsRecognisedAsSphere {τ : Type u} (g : TetrahedralGluing τ) : Prop :=
  TopManifold.IsClosedManifold 3 g.space ∧ AlgebraicTopology.HasHomologyOfSphere ℤ 3 g.space ∧
    HasSphereReduction g

end Published3

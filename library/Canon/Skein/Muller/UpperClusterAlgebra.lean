/-
The quantum upper cluster algebra of a marked surface, by Laurent expansions in its
triangulations.
-/
import Canon.Skein.Muller.Cluster

/-!
# The quantum upper cluster algebra of a marked surface

The skein algebra of a triangulable marked surface sits in a skew field of fractions.  An
element of the skew field is Laurent with respect to a triangulation when it is a linear
combination of products of integer powers of the edges of the triangulation, and the quantum
upper cluster algebra of the marked surface consists of the elements that are Laurent with
respect to every triangulation.

## Main definitions

* `Skein.MullerSkein.IsQuantumUpperClusterAlgebra.IsLaurent R s x`: the element `x` of a
  division ring is a linear combination, over `R`, of products of integer powers of elements of
  the set `s`.
* `Skein.MullerSkein.IsQuantumUpperClusterAlgebra o v U φ B`: the subalgebra `B` of the skew
  field of fractions `φ` of the skein algebra is the quantum upper cluster algebra of the marked
  surface.
-/

open scoped Manifold ContDiff

/-- The element `x` of the division ring `K` is *Laurent* in the elements of the set `s`, over
`R`: it is an `R`-linear combination of products of integer powers of elements of `s`, that is,
of finite products whose factors are elements of `s` and inverses of elements of `s`, the empty
product `1` among them. -/
def Skein.MullerSkein.IsQuantumUpperClusterAlgebra.IsLaurent (R : Type*) [CommSemiring R]
    {K : Type*} [DivisionRing K] [Algebra R K] (s : Set K) (x : K) : Prop :=
  x ∈ Submodule.span R (Submonoid.closure (s ∪ (fun y => y⁻¹) '' s) : Set K)

namespace Skein.MullerSkein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {R : Type*} [CommRing R] {K : Type*} [DivisionRing K] [Algebra R K]

/-- The subalgebra `B` of the division ring `K` is the *quantum upper cluster algebra* of the
marked surface `(S, Uᶜ)`, at the parameter `q = v ^ 2`: the map `φ` makes `K` a skew field of
fractions of the skein algebra of the marked surface, the marked surface has a triangulation,
and the elements of `B` are exactly the elements of `K` that are Laurent with respect to every
triangulation of the marked surface.

An element of `K` is Laurent with respect to a triangulation when it is a linear combination of
products of integer powers of the images in `K` of the classes of the edges of the
triangulation: a skew Laurent polynomial in the edges.  The notion holds for one subalgebra at
most.  That the skein algebra has a skew field of fractions, that it lies in the quantum upper
cluster algebra, and that this algebra is the quantum upper cluster algebra of the quantum seed
of a triangulation, are theorems of Muller and no part of the definition.

See more: muller-skein-cluster-marked-surfaces p.4
See more: muller-skein-cluster-marked-surfaces p.5
See more: muller-skein-cluster-marked-surfaces p.29; muller-skein-cluster-marked-surfaces p.5 ; muller-skein-cluster-marked-surfaces p.4
Convention: a triangulation is an ideal triangulation of the complement of the marked points that is a triangulation of the marked surface, its triangles and edges indexed by types of the lowest universe; the ground ring is any commutative ring with a unit `v` in the place of `q ^ (1 / 2)`. -/
def IsQuantumUpperClusterAlgebra (o : Manifold.Orientation (𝓡∂ 2) S) (v : Rˣ)
    (U : TopologicalSpace.Opens S) (φ : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K)
    (B : Subalgebra R K) : Prop :=
  IsSkewFieldOfFractions φ.toRingHom ∧
    (∃ (F E : Type) (T : Surface.IdealTriangulation U F E), IsTriangulation o T) ∧
    ∀ x : K, x ∈ B ↔
      ∀ (F E : Type) (T : Surface.IdealTriangulation U F E), IsTriangulation o T →
        IsQuantumUpperClusterAlgebra.IsLaurent R {y | ∃ e c, IsEdgeClass o v T e c ∧ y = φ c} x

end Skein.MullerSkein

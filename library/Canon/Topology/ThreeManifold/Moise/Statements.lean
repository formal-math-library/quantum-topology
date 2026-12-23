import Canon.TopManifold.Basic
import Canon.Topology.PiecewiseLinear.LocallyFinite
import Canon.Topology.PiecewiseLinear.Smoothing
import Canon.Topology.PiecewiseLinear.Triangulated
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Moise's theorems on 3-manifolds: statements

Topological 3-manifolds can be triangulated, any two triangulations of a 3-manifold have
isomorphic subdivisions, and piecewise linear 3-manifolds can be smoothed.
-/

open Geometry.SimplicialComplex
open scoped Manifold ContDiff

universe u v w x

namespace Manifold3

/-- The triangulation theorem of Moise and Bing: every topological 3-manifold, possibly with
boundary, possibly neither compact nor connected, is homeomorphic to the polyhedron of a
countable, locally finite simplicial complex all of whose simplices have dimension at most
three.

Catalogue: qt-thm-w-triangulation-theorem-for-topological-3-manifold
First proved or stated (we believe): Moise (1952), Affine structures in 3-manifolds V: The triangulation theorem and Hauptvermutung; Bing (1954), Locally tame sets are tame. -/
theorem exists_triangulation {M : Type u} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (K : Geometry.SimplicialComplex ℝ E),
      K.faces.Countable ∧ K.IsStarFinite ∧ (∀ s ∈ K.faces, s.card ≤ 4) ∧
        Nonempty (K.Polyhedron ≃ₜ M) :=
  sorry

/-- Moise's Hauptvermutung in dimension three: if two 3-manifolds without boundary are
homeomorphic, then given triangulations of each have subdivisions, again locally finite, that are
isomorphic as simplicial complexes; consequently the polyhedra of the triangulations are piecewise
linearly homeomorphic. With `N = M`, all triangulations of one 3-manifold give the same PL
manifold up to PL homeomorphism.

Catalogue: qt-thm-w-hauptvermutung-for-3-manifolds-moise
First proved or stated (we believe): Moise (1952), Affine structures in 3-manifolds V. -/
theorem hauptvermutung {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {N : Type v} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (e : M ≃ₜ N)
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type x} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : SpaceTriangulation M E) (S : SpaceTriangulation N F) :
    (∃ (K' : Geometry.SimplicialComplex ℝ E) (L' : Geometry.SimplicialComplex ℝ F),
      K'.IsStarFinite ∧ L'.IsStarFinite ∧ K'.IsSubdivisionOf T.complex ∧
        L'.IsSubdivisionOf S.complex ∧
        PreAbstractSimplicialComplex.IsIsomorphic K'.toPreAbstractSimplicialComplex
          L'.toPreAbstractSimplicialComplex) ∧
      ∃ f : T.complex.space ≃ S.complex.space, IsPLHomeomorphism f :=
  sorry

/-- Smoothability in dimension three. (1) A topological 3-manifold with boundary with a PL
triangulation `T`, one in which every point has a closed neighbourhood piecewise linearly
homeomorphic to a 3-simplex, carries a smooth structure compatible with `T`. (2) Every
topological 3-manifold with boundary has a smooth structure.

Catalogue: qt-thm-w-smoothability-of-pl-and-topological-3-manifolds
First proved or stated (we believe): Cairns (1940), Homeomorphisms between topological manifolds and analytic manifolds; Moise (1952), Affine structures in 3-manifolds V. -/
theorem smoothability :
    (∀ {M : Type u} [TopologicalSpace M], TopManifold.IsTopologicalManifold 3 M →
      ∀ {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : SpaceTriangulation M E),
        T.complex.IsLocallyPLBall 3 →
          ∃ cs : ChartedSpace (EuclideanHalfSpace 3) M,
            letI := cs
            IsManifold (𝓡∂ 3) ∞ M ∧ T.IsCompatibleSmoothing (𝓡∂ 3)) ∧
    ∀ {M : Type u} [TopologicalSpace M], TopManifold.IsTopologicalManifold 3 M →
      ∃ cs : ChartedSpace (EuclideanHalfSpace 3) M,
        letI := cs
        IsManifold (𝓡∂ 3) ∞ M :=
  sorry

end Manifold3

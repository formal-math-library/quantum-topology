import Canon.Other.Proofs.Manifold.FundamentalCycle
import Canon.Other.Proofs.Manifold.Triangulation
import Canon.Other.Proofs.Manifold.Triangulation.Singular
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Oriented triangulations of three-manifolds

An oriented singular 3-manifold with a simplicial structure triangulates an oriented 3-manifold
when the signed sum of its tetrahedra, carried over by a homeomorphism from the geometric
realisation, is a fundamental cycle of the manifold.
-/

open Set
open scoped Manifold

namespace Canon

noncomputable section

namespace OrderedSimplicialComplex.Simplex

variable {V : Type} [DecidableEq V] [Fintype V] {K : OrderedSimplicialComplex V} {n : ℕ}

theorem map_mem_geometricRealization (t : K.Simplex n) (s : stdSimplex ℝ (Fin (n + 1))) :
    ⇑(stdSimplex.map t.1 s) ∈ geometricRealization K.toAbstractSimplicialComplex := by
  refine mem_iUnion₂.2 ⟨t.vertices, t.2.2, (stdSimplex.map t.1 s).2, fun v hv => ?_⟩
  rw [stdSimplex.map_coe]
  rw [FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun i hi => absurd
    (Finset.mem_image.2 ⟨i, Finset.mem_univ i, by simpa using hi⟩) hv

/-- An ordered simplex as a map of the standard simplex to the geometric realisation: linear,
sending the `i`-th vertex to the `i`-th vertex. -/
def toRealization (t : K.Simplex n) :
    C(stdSimplex ℝ (Fin (n + 1)), geometricRealization K.toAbstractSimplicialComplex) where
  toFun s := ⟨stdSimplex.map t.1 s, t.map_mem_geometricRealization s⟩
  continuous_toFun :=
    (continuous_subtype_val.comp (stdSimplex.continuous_map t.1)).subtype_mk _

end OrderedSimplicialComplex.Simplex

variable {V : Type} [DecidableEq V] [Fintype V] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]

namespace OrientedSingularManifold

/-- A homeomorphism from the realisation of an oriented singular 3-manifold onto an oriented
3-manifold triangulates it as an oriented manifold: each tetrahedron, as a singular simplex with
its vertices in increasing order and counted with its sign, gives in sum a fundamental cycle. So
the sign is `+` exactly when the manifold's orientation is that of the order of the vertices.


-/
def IsOrientedTriangulation (T : OrientedSingularManifold V)
    (h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M)
    (o : ManifoldOrientation (𝓡 3) M) : Prop :=
  IsFundamentalCycle o
    (∑ t : T.Simplex 3, (T.sign t : ℤ) • SingularSimplex.toChain
      (ContinuousMap.comp ⟨h, h.continuous⟩
        (OrderedSimplicialComplex.Simplex.toRealization t)))

end OrientedSingularManifold

end

end Canon

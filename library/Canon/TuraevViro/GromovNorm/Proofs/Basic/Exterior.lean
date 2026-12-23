/-
Toral manifolds as exteriors of tubes: triangulations, and invariance of their SO(3) state sums.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.TuraevViro.FilledModel
import Canon.Bridge.Proofs.TuraevViro.OfOther
import Canon.Bridge.Proofs.TuraevViro.TubesMonotone
import Canon.Manifold3.BoundaryTori
import Canon.TopManifold.ROrientation

/-!
# Triangulations of manifolds with toral boundary

A compact oriented topological 3-manifold whose boundary consists of tori becomes closed when all
the tori are filled, so it is homeomorphic to the exterior of framed tubes in a smooth closed
oriented manifold.  Hence it has triangulations, and at the odd levels the SO(3) state sum does not
depend on the triangulation or on the manifold within its homeomorphism class.

## Main results

* `Manifold3.BoundaryTori.exists_tubesModel`
* `TuraevViro.nonempty_gluedTetrahedra_of_boundaryTori`
* `TuraevViro.GluedTetrahedra.invariantSO3_eq_of_homeomorph`
-/

noncomputable section

open Set Function
open scoped Manifold Real

namespace Manifold3.BoundaryTori

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ}

/-- A compact oriented manifold bounded by tori is the exterior of framed tubes in a closed smooth
oriented manifold. -/
theorem exists_tubesModel (B : BoundaryTori M k)
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ) :
    ∃ (X : Canon.ClosedOrientedManifold 3) (t : Fin k → Circle × ℂ → X.carrier),
      Canon.IsFramedLinkTubes X.orientation t ∧
        Nonempty (M ≃ₜ ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ) := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hN : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.IsTopologicalManifold.ofOther Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  obtain ⟨Y, _, hY⟩ := exists_isDehnFilling B.torus
    (fun i => (B.isEmbedding i).continuous.isClosedEmbedding (B.isEmbedding i).injective)
    (fun i l hil => B.disjoint hil) hN fun i => by
      rw [TopManifold.boundary_eq_modelBoundary, ← B.iUnion_range]
      exact subset_iUnion (fun l => range (B.torus l)) i
  obtain ⟨X, t, _, ht, e, -⟩ := hY.exists_tubesModel B μ
  exact ⟨X, t, ht, e⟩

end Manifold3.BoundaryTori

namespace TuraevViro

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ}

/-- A compact oriented manifold bounded by tori has a triangulation by glued tetrahedra. -/
theorem nonempty_gluedTetrahedra_of_boundaryTori (B : Manifold3.BoundaryTori M k)
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ) :
    Nonempty (GluedTetrahedra M) := by
  obtain ⟨X, t, ht, ⟨e⟩⟩ := B.exists_tubesModel μ
  obtain ⟨hc, cs, hE, -⟩ := ht.exists_oriented_exterior
  obtain ⟨G⟩ := Canon.nonempty_gluedTriangulation ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ
  exact GluedTetrahedra.nonempty_of_homeomorph _ (G.homeomorph.trans e.symm)

/-- **Invariance.**  At the odd levels the SO(3) state sums of all triangulations of all manifolds
homeomorphic to a compact oriented manifold bounded by tori are equal. -/
theorem GluedTetrahedra.invariantSO3_eq_of_homeomorph (B : Manifold3.BoundaryTori M k)
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ) {N : Type}
    [TopologicalSpace N] (e : M ≃ₜ N) (T : GluedTetrahedra M) (T' : GluedTetrahedra N) {r : ℕ}
    (hodd : Odd r) (hr : 3 ≤ r) :
    T.invariantSO3 r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
      T'.invariantSO3 r
        (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) := by
  obtain ⟨X, t, ht, ⟨g⟩⟩ := B.exists_tubesModel μ
  obtain ⟨x, y, hx, hy, -, hxy⟩ :=
    ht.exists_invariantSO3_le_of_embedding (Embedding.refl _) g (e.symm.trans g) T T' hodd hr
  obtain ⟨y', x', hy', hx', -, hyx⟩ :=
    ht.exists_invariantSO3_le_of_embedding (Embedding.refl _) (e.symm.trans g) g T' T hodd hr
  obtain rfl : x' = x := Complex.ofReal_injective (hx'.symm.trans hx)
  obtain rfl : y' = y := Complex.ofReal_injective (hy'.symm.trans hy)
  rw [hx, hy, le_antisymm hxy hyx]

end TuraevViro

end

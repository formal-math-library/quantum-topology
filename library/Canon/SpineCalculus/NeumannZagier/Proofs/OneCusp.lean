/-
A manifold bounded by one torus gives an ideal triangulation one cusp.
-/
import Canon.Bridge.Proofs.TuraevViro.TorusBoundary
import Canon.Lemmas.SpineCalculus.OneCusped

/-!
# One boundary torus, one cusp

The surface at a cusp is a component of the boundary of the manifold.  If the boundary is one
torus, all these surfaces are that torus, so there is only one cusp.

## Main results

* `SpineCalculus.subsingleton_cusp`: an oriented ideal triangulation of a compact manifold bounded
  by one torus has at most one cusp.
* `SpineCalculus.isOneCusped_of_boundaryTori`: it is a one-cusped triangulation.
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace SpineCalculus

open TuraevViro TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {T : GluedTetrahedra M}

/-- An oriented ideal triangulation of a compact manifold whose boundary is one torus has at most
one cusp. -/
theorem subsingleton_cusp (hT : T.IsOrientedIdeal)
    (hM : Nonempty (Manifold3.BoundaryTori M 1)) : Subsingleton T.Cusp := by
  obtain ⟨b⟩ := hM
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have hman : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    ⟨inferInstance, ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M,
      fun x => ⟨chartAt _ x, mem_chart_source _ x⟩⟩
  let G := T.toOtherGluing
  let e : G.GluedSpace ≃ₜ M := T.otherSpaceHomeomorph.symm.trans T.homeo
  have : T2Space G.GluedSpace := e.isEmbedding.t2Space
  have hideal : ∀ d : G.Vertex, ∀ t v, G.vertex t v = d → G.IsIdealCorner t v :=
    fun _ t v _ => hT.1 t v
  have hbd : Canon.manifoldBoundary 3 M = range (b.torus 0) := by
    rw [Canon.manifoldBoundary_eq_boundary, ← b.iUnion_range]
    ext x
    simp [Fin.exists_fin_one]
  have hwhole : ∀ d : G.Vertex, e '' G.cuspSurface d = range (b.torus 0) := fun d => by
    obtain ⟨y, hy⟩ := G.nonempty_cuspSurface d
    have hyT := Canon.TetrahedralGluing.cuspSurface_subset (G := G) (hideal d) hy
    have hey : e y ∈ range (b.torus 0) := by
      rw [← hbd, ← G.image_truncationTriangles_eq_manifoldBoundary e hman]
      exact mem_image_of_mem e hyT
    rw [Canon.TetrahedralGluing.cuspSurface_eq_connectedComponentIn (G := G) (hideal d) hy,
      e.image_connectedComponentIn hyT, G.image_truncationTriangles_eq_manifoldBoundary e hman,
      hbd]
    exact (isConnected_range (b.isEmbedding 0).continuous).isPreconnected.connectedComponentIn hey
  refine ⟨fun h h' => T.otherClassEquiv.injective (?_ : T.otherClassEquiv h = T.otherClassEquiv h')⟩
  have heq : G.cuspSurface (T.otherClassEquiv h) = G.cuspSurface (T.otherClassEquiv h') :=
    e.injective.image_injective ((hwhole _).trans (hwhole _).symm)
  obtain ⟨y, hy⟩ := G.nonempty_cuspSurface (T.otherClassEquiv h)
  have hy' : y ∈ G.cuspSurface (T.otherClassEquiv h') := heq ▸ hy
  obtain ⟨p, rfl⟩ := Quot.exists_rep y
  obtain ⟨a, hca, ha⟩ := (hy : G.OnCusp (T.otherClassEquiv h) p)
  obtain ⟨a', hca', ha'⟩ := (hy' : G.OnCusp (T.otherClassEquiv h') p)
  rw [← hca, ← hca', Canon.TetrahedralGluing.eq_of_eq_two_thirds p ha ha']

/-- An oriented ideal triangulation of a compact manifold whose boundary is one torus is
one-cusped. -/
theorem isOneCusped_of_boundaryTori [ConnectedSpace M] (hT : T.IsOrientedIdeal)
    (hM : Nonempty (Manifold3.BoundaryTori M 1)) : T.IsOneCusped := by
  have := subsingleton_cusp hT hM
  obtain ⟨y⟩ := (inferInstance : Nonempty M)
  obtain ⟨p, -⟩ := Quot.exists_rep (T.homeo.symm y)
  refine isOneCusped_of_eqvGen hT (x := (p.1, 0)) (fun z => ?_)
    (hT.isTorusCusped hM).card_edge_eq_card_tet
  exact Quot.eqvGen_exact (Subsingleton.elim (T.cuspAt p.1 0) (T.cuspAt z.1 z.2))

end SpineCalculus

end

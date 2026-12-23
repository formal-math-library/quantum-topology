import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundarySide
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryTails
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.TriangleEdges

/-!
# The order of the points of a boundary side

A face runs along a boundary side in the positive direction of the boundary: a point of the side
with smaller parameter comes before one with larger parameter.

## Main results

* `Canon.IdealTriangulation.boundaryPrecedes_sidePath`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

open Skein

variable {S : MarkedSurface}

/-- A positive half plane chart of the surface less its marked points is one of the surface. -/
lemma MarkedSurface.isPositiveHalfPlaneChart_val {ψ : EuclideanHalfSpace 2 → S.punctured}
    (h : IsPositiveHalfPlaneChart S.puncturedOrientation ψ) :
    IsPositiveHalfPlaneChart S.orientation fun q => (ψ q).1 := by
  refine ⟨S.punctured.2.isOpenEmbedding_subtypeVal.comp h.1, contMDiff_subtype_val.comp h.2.1,
    fun q => ?_⟩
  obtain ⟨hd, hiff⟩ := S.orientation.isOrientationPreserving_restrict S.punctured (ψ q)
  refine (congrArg (Canon.IsPositiveFrame _) (funext fun i => ?_)).mp ((hiff _).1 (h.2.2 q))
  exact (DFunLike.congr_fun (mfderiv_comp q
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (h.2.1.mdifferentiableAt (by simp))) _).symm

namespace IdealTriangulation

/-- Along a boundary side the parameter of the face increases in the direction of the boundary. -/
theorem boundaryPrecedes_sidePath (T : IdealTriangulation S) {F : Fin T.numFaces} {k : Fin 3}
    (hb : (T.edge (T.side F k)).IsBoundary) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hst : s < t) :
    S.BoundaryPrecedes (T.face F (sidePath k s)) (T.face F (sidePath k t)) := by
  have hedge : ∀ {a : ℝ}, a ∈ Ioo (0 : ℝ) 1 →
      T.face F (sidePath k a) ∈ (T.edge (T.side F k)).inner := fun ha =>
    (T.face_side F k).mapsTo (sidePath_image k ▸ mem_image_of_mem _ ha)
  have hmk : ∀ {a : ℝ}, a ∈ Ioo (0 : ℝ) 1 → T.face F (sidePath k a) ∈ S.punctured :=
    fun ha hm => by
      obtain ⟨u, hu, he⟩ := hedge ha
      exact (T.edge _).notMem_marked u hu (he ▸ hm)
  set x : S.punctured := ⟨_, hmk hs⟩
  set y : S.punctured := ⟨_, hmk ht⟩
  have hx : (𝓡∂ 2).IsBoundaryPoint x :=
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2 (hb (hedge hs))
  obtain ⟨ψ, hψ, hr⟩ := exists_edgeChart_finite (o := S.puncturedOrientation) hx
    (finite_singleton y) (by simpa using T.sameBoundaryEdge_of_mem_edge hx (hedge hs) (hedge ht))
  obtain ⟨v, hv⟩ := hψ.eq_edgePoint hx (hr (mem_insert _ _))
  obtain ⟨w, hw⟩ := hψ.eq_edgePoint
    (T.sameBoundaryEdge_of_mem_edge hx (hedge hs) (hedge ht)).symm.mem_boundary
    (hr (mem_insert_of_mem _ rfl))
  obtain ⟨F', k', -, σ, hσm, hanti, hσ⟩ := T.exists_side_param_of_interval
    (MarkedSurface.isPositiveHalfPlaneChart_val hψ) ordConnected_univ isOpen_univ univ_nonempty
    (fun z _ => (ψ (halfPlanePoint !₂[0, z, 0])).2)
  have hpt : ∀ z : ℝ, halfPlanePoint !₂[0, z, 0] = edgePoint z := fun z => by
    refine Subtype.ext ?_
    rw [edgePoint_val, val_halfPlanePoint (by simp)]
    simp
  simp only [hpt] at hσ
  have hside : ∀ z, sidePath k' (σ z) ∈ stdTriangleSide k' := fun z =>
    sidePath_image k' ▸ mem_image_of_mem _ (hσm (mem_univ z))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (T.eq_of_isBoundarySide (h := (F, k)) (h' := (F', k')) hb
    (x := x.1) (hedge hs)
    (by rw [← hv, ← hσ v (mem_univ v)]; exact (T.face_side F' k').mapsTo (hside v)))
  have key : ∀ {a : ℝ}, a ∈ Ioo (0 : ℝ) 1 → ∀ z, (ψ (edgePoint z) : S.carrier) =
      T.face F' (sidePath k' a) → σ z = a := fun ha z e =>
    sidePath_injective k' ((T.face_side F' k').injOn (hside z)
      (sidePath_image k' ▸ mem_image_of_mem _ ha) ((hσ z (mem_univ z)).trans e))
  have hvs : σ v = s := key hs v (congrArg Subtype.val hv)
  have hwt : σ w = t := key ht w (congrArg Subtype.val hw)
  have hwv : w < v := (hanti.lt_iff_gt (mem_univ v) (mem_univ w)).1 (by rw [hvs, hwt]; exact hst)
  simpa [hv, hw, x, y] using hψ.boundaryPrecedes hwv

end IdealTriangulation

end Canon

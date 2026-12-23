import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryCircles
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Surjectivity.BoundaryPieces
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeMotion
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.UnslideCurves

/-!
# Moving boundary points onto landing intervals

Each boundary edge of an ideal triangulation has a landing interval, so finitely many points of
the boundary edges are carried onto landing intervals by one motion of the surface with compact
support: along each edge the targets are taken in the order of the points.

## Main results

* `Canon.IdealTriangulation.exists_family_landing`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

open MarkedSurface Skein Skein.Shift

variable {S : MarkedSurface}

/-- Along the boundary edges the order is transitive. -/
lemma boundaryPrecedes_trans (T : IdealTriangulation S) {x y z : S.punctured}
    (hxy : S.BoundaryPrecedes x.1 y.1) (hyz : S.BoundaryPrecedes y.1 z.1) :
    S.BoundaryPrecedes x.1 z.1 := by
  have h1 := sameBoundaryEdge_of_boundaryPrecedes hxy
  have h2 := h1.trans (sameBoundaryEdge_of_boundaryPrecedes hyz)
  obtain ⟨ψ, hψ, hr⟩ := exists_edgeChart_finite (o := S.puncturedOrientation) h1.mem_boundary
    (A := {y, z}) (toFinite _) (by rintro _ (rfl | rfl) <;> assumption)
  obtain ⟨u, rfl⟩ := hψ.eq_edgePoint h1.mem_boundary (hr (mem_insert _ _))
  obtain ⟨v, rfl⟩ := hψ.eq_edgePoint h1.symm.mem_boundary
    (hr (mem_insert_of_mem _ (mem_insert _ _)))
  obtain ⟨w, rfl⟩ := hψ.eq_edgePoint h2.symm.mem_boundary
    (hr (mem_insert_of_mem _ (mem_insert_of_mem _ rfl)))
  have hm : ∀ r, HasMarkedCircle (ψ (edgePoint r)) := fun r =>
    T.exists_marked_mem_boundary
      ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (hψ.isBoundaryPoint_edgePoint r))
  exact hψ.boundaryPrecedes
    (((hψ.boundaryPrecedes_iff (hm v)).1 hyz).trans ((hψ.boundaryPrecedes_iff (hm u)).1 hxy))

/-- Two points of one edge in the boundary lie on one boundary edge of the punctured surface. -/
lemma sameBoundaryEdge_of_mem_inner {T : IdealTriangulation S} {e : Fin T.numEdges}
    (he : (T.edge e).IsBoundary) {x y : S.punctured} (hx : (x : S.carrier) ∈ (T.edge e).inner)
    (hy : (y : S.carrier) ∈ (T.edge e).inner) : SameBoundaryEdge x y := by
  have hC : IsPreconnected ((Subtype.val : S.punctured → S.carrier) ⁻¹' (T.edge e).inner) := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    refine (congrArg IsPreconnected ?_).mpr
      (isPreconnected_Ioo.image _ ((T.edge e).continuousOn.mono Ioo_subset_Icc_self))
    refine image_preimage_eq_of_subset ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨_, (T.edge e).notMem_marked t ht⟩, rfl⟩
  exact hC.subset_connectedComponentIn hx
    (fun z hz => (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (he hz)) hy

/-- Finitely many points of the boundary edges are carried onto landing intervals by a motion
with compact support. -/
theorem exists_family_landing (T : IdealTriangulation S) (B : ShiftBoxes S) {ι : Type*} [Finite ι]
    {x : ι → S.punctured} (hx : ∀ i, (𝓡∂ 2).IsBoundaryPoint (x i)) (hinj : Injective x) :
    ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × S.punctured => Φ p.1 p.2) ∧
      (∀ z, Φ 0 z = z) ∧ (∃ K, IsCompact K ∧ ∀ a z, z ∉ K → Φ a z = z) ∧
      ∀ i, ∃ q : S.marked, (Φ 1 (x i) : S.carrier) ∈ B.landing q := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hxb : ∀ i, (x i : S.carrier) ∈ S.boundary := fun i =>
    (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (hx i)
  choose s hsb hs using fun i => T.exists_boundarySide (singleton_nonempty (x i : S.carrier))
    isPreconnected_singleton (singleton_subset_iff.2 (hxb i)) (fun _ h => h ▸ (x i).2)
  choose q hq using fun i => B.exists_tailPath_mapsTo_inner T (hsb i)
  -- the number of the points that follow
  let v : ι → ℝ := fun i =>
    ((Finset.univ.filter fun j => S.BoundaryPrecedes (x i).1 (x j).1).card : ℝ)
  let y : ι → S.punctured := fun i => B.edgeChart (q i) (edgePoint (v i))
  have hy : ∀ i, (y i : S.carrier) = B.tailPath (q i) (shiftAngle (v i)) := fun i => by
    show (B.box _).point (ShiftBoxes.edgeSqueeze _) = (B.box _).point _
    congr 1
    rw [edgePoint_val]
    ext k
    fin_cases k <;> simp [ShiftBoxes.edgeSqueeze]
  have hxy : ∀ i, SameBoundaryEdge (x i) (y i) := fun i =>
    sameBoundaryEdge_of_mem_inner (hsb i) (hs i rfl) (by
      rw [hy i]
      exact hq i ⟨(shiftAngle_mem _).1, (shiftAngle_mem _).2.le.trans (by norm_num)⟩)
  obtain ⟨Φ, hΦ, h0, hK, hΦy⟩ := exists_family_edgePoints hxy
    (fun i => T.exists_marked_mem_boundary
      ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (hxy i).symm.mem_boundary))
    hinj fun i j hij => by
      have hqe : q i = q j := by
        refine B.eq_of_landing_mem_inner T (x := B.tailPath (q i) (shiftAngle 0))
          (y := B.tailPath (q j) (shiftAngle 0)) ⟨0, rfl⟩ ⟨0, rfl⟩
          (hq i ⟨(shiftAngle_mem 0).1, (shiftAngle_mem 0).2.le.trans (by norm_num)⟩) ?_
        obtain ⟨e, he, -⟩ := T.exists_inner_subset_of_isPreconnected
          (C := Subtype.val '' connectedComponentIn ((𝓡∂ 2).boundary S.punctured) (x i))
          ⟨_, mem_image_of_mem _ (mem_connectedComponentIn (hx i))⟩
          (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn)
          (by
            rintro _ ⟨z, hz, rfl⟩
            exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
              (connectedComponentIn_subset ((𝓡∂ 2).boundary S.punctured) _ hz))
          (by rintro _ ⟨z, -, rfl⟩; exact z.2)
        have hi : T.side (s i).1 (s i).2 = e := by_contra fun hne =>
          disjoint_left.1 (T.edge_disjoint hne) (hs i rfl)
            (he (mem_image_of_mem _ (mem_connectedComponentIn (hx i))))
        have hj : T.side (s j).1 (s j).2 = e := by_contra fun hne =>
          disjoint_left.1 (T.edge_disjoint hne) (hs j rfl)
            (he (mem_image_of_mem _ (sameBoundaryEdge_of_boundaryPrecedes hij)))
        rw [hi, ← hj]
        exact hq j ⟨(shiftAngle_mem 0).1, (shiftAngle_mem 0).2.le.trans (by norm_num)⟩
      have hlt : v j < v i := by
        refine Nat.cast_lt.2 (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨j, ?_⟩))
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact T.boundaryPrecedes_trans hij hk
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hij,
            MarkedSurface.not_boundaryPrecedes_self (T.exists_marked_mem_boundary (hxb j))⟩
      show S.BoundaryPrecedes (B.edgeChart (q i) _).1 (B.edgeChart (q j) _).1
      rw [← hqe]
      exact (B.isPositiveHalfPlaneChart_edgeChart (q i)).boundaryPrecedes hlt
  exact ⟨Φ, hΦ, h0, hK, fun i => ⟨q i, by rw [hΦy i, hy i]; exact ⟨v i, rfl⟩⟩⟩

end Canon.IdealTriangulation

end

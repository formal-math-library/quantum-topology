/-
A flat simple subpolyhedron is in the interior.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Boundary
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Transport
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.LinkPairs.Vertex
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineSubdivision

/-!
# Shadows avoid the boundary

The link of a point of a flat simple subpolyhedron of a 4-manifold is a 3-sphere, and the boundary
of a sphere is empty; so the polyhedron misses the boundary of the manifold.

## Main results

* `HandleCalculus.space_boundary_eq_empty_of_sphere`: spheres have no boundary.
* `HandleCalculus.disjoint_boundary_of_flat`: the polyhedron misses the boundary.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Filter Topology
open StandardSimplex (verts affineIndependent_verts)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {m : ℕ}

/-- A complex carried onto the sphere of the cube has no boundary. -/
theorem space_boundary_eq_empty_of_sphere {L : SimplicialComplex ℝ E} (hL : L.faces.Finite)
    {q : E → Fin (m + 2) → ℝ}
    (hq : IsPiecewiseAffineBijOn q L.space (Metric.sphere 0 1)) :
    (L.boundary (m + 1)).space = ∅ := by
  classical
  obtain ⟨p, hp⟩ := exists_bijOn_sphereModel (m + 1)
  obtain ⟨r, hr, -⟩ := exists_symm_space finite_properFaceComplex hp
  have hf := hr.comp hq
  set S := properFaceComplex (verts (m + 2)) (affineIndependent_verts (m + 2))
  have hSs : S.IsCombinatorialSphere (m + 1) :=
    isCombinatorialSphere_properFaceComplex _ (card_verts (m + 2))
  have hSm : S.IsCombinatorialManifoldWithBoundary (m + 1) :=
    isCombinatorialManifoldWithBoundary_sphere_or_ball finite_properFaceComplex (.inl hSs)
  have hLm : L.IsCombinatorialManifoldWithBoundary (m + 1) :=
    isCombinatorialManifoldWithBoundary_of_bijOn hSm hL hf
  have hS0 : (S.boundary (m + 1)).space = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨s, ⟨-, h, hh, -, hhc, w, ⟨hw, hhw, hwc⟩, huniq⟩, -⟩ := mem_space_iff.1 hx
    obtain ⟨a, ha, haw⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show w.card < (verts (m + 2)).card by rw [hwc, card_verts]; omega)
    have hah : a ∉ h := fun e ↦ haw (hhw e)
    have hc : (insert a h).card = m + 2 := by rw [Finset.card_insert_of_notMem hah, hhc]
    have hmem : insert a h ∈ S.faces := ⟨Finset.insert_nonempty _ _,
      Finset.insert_subset ha hh.2.1, fun e ↦ by
        have := congrArg Finset.card e
        rw [hc, card_verts] at this
        omega⟩
    exact haw (huniq (insert a h) ⟨hmem, Finset.subset_insert _ _, hc⟩ ▸ Finset.mem_insert_self a h)
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  have := hS0 ▸ image_space_boundary hLm hSm hf ▸ mem_image_of_mem _ hx
  exact this

/-- **A flat simple subpolyhedron misses the boundary.** -/
theorem disjoint_boundary_of_flat {W : SimplicialComplex ℝ E}
    (hW : W.IsCombinatorialManifoldWithBoundary 4) {X : Set E}
    (hX : IsFlatSimpleSubpolyhedron X W.space) : Disjoint X (W.boundary 4).space := by
  rw [Set.disjoint_left]
  intro x hx hxb
  obtain ⟨L, hL, hLX⟩ := hX.1.2.1
  have hXW : X ⊆ W.space := (isCompact_and_subset hX).2
  obtain ⟨K', hK', hK's, hxK'⟩ := exists_subdivision_vertex hW.1 (hXW hx)
  obtain ⟨K, hK, hsub, hfull, -⟩ := exists_subdivision_restrict hK' hL
    (hK's.symm ▸ hLX ▸ hXW)
  rw [hLX] at hfull
  have hKs : K.space = W.space := hsub.space_eq.trans hK's
  have hxK : {x} ∈ K.faces := singleton_mem_of_isSubdivision hsub hxK'
  have hKm : K.IsCombinatorialManifoldWithBoundary 4 :=
    isCombinatorialManifoldWithBoundary_of_bijOn (m := 3) hW hK (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _, hKs ▸ bijOn_id _⟩
  have hKb : (K.boundary 4).space = (W.boundary 4).space := by
    have := image_space_boundary (m := 3) hKm hW (g := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _, hKs ▸ bijOn_id _⟩
    rwa [image_id] at this
  have hres : (restrict K X).space = X := space_restrict.trans hfull
  obtain ⟨C, -, q, hq, -⟩ := exists_linkPair_flat hX hx hK (M := restrict K X) (fun s hs ↦ hs.1)
    ⟨hxK, by simpa using hx⟩ (.of_forall fun y ↦ by rw [hKs]) (.of_forall fun y ↦ by rw [hres])
  -- a free facet at `x` would give one in the link
  have hempty := space_boundary_eq_empty_of_sphere (m := 2) (finite_link hK {x}) hq
  obtain ⟨s, ⟨hs, h, hh, hsh, hhc, w, ⟨hw, hhw, hwc⟩, huniq⟩, hxs⟩ :=
    mem_space_iff.1 (hKb.symm ▸ hxb : x ∈ (K.boundary 4).space)
  have hxh : x ∈ h := hsh (Finset.singleton_subset_iff.1 (face_subset_of_mem hxK hs
    (openFace_singleton x ▸ mem_singleton x) hxs))
  have hlink : ∀ r ∈ K.faces, x ∈ r → (r.erase x).Nonempty → r.erase x ∈ (K.link {x}).faces :=
    fun r hr hxr hne ↦ ⟨K.down_closed hr (Finset.erase_subset x r) hne,
      Finset.disjoint_singleton_left.2 (Finset.notMem_erase x r),
      by rwa [← Finset.insert_eq, Finset.insert_erase hxr]⟩
  have hne : (h.erase x).Nonempty :=
    Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hxh]; omega)
  obtain ⟨y, hy⟩ := hne
  refine hempty.subset (?_ : y ∈ ((K.link {x}).boundary 3).space)
  refine mem_space_iff.2 ⟨h.erase x, ⟨hlink h hh hxh ⟨y, hy⟩, h.erase x,
    hlink h hh hxh ⟨y, hy⟩, subset_rfl, by rw [Finset.card_erase_of_mem hxh]; omega,
    w.erase x, ⟨hlink w hw (hhw hxh) ⟨y, Finset.erase_subset_erase x hhw hy⟩,
      Finset.erase_subset_erase x hhw, by rw [Finset.card_erase_of_mem (hhw hxh)]; omega⟩,
    fun v ⟨hv, hhv, hvc⟩ ↦ ?_⟩, subset_convexHull ℝ _ hy⟩
  have hxv : x ∉ v := Finset.disjoint_singleton_left.1 hv.2.1
  rw [← huniq (insert x v) ⟨by rw [Finset.insert_eq]; exact hv.2.2, fun z hz ↦ ?_,
    by rw [Finset.card_insert_of_notMem hxv]; omega⟩, Finset.erase_insert hxv]
  by_cases he : z = x
  · exact he ▸ Finset.mem_insert_self x v
  · exact Finset.mem_insert_of_mem (hhv (Finset.mem_erase.2 ⟨he, hz⟩))

end HandleCalculus

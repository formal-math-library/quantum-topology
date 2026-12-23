/-
The polyhedron in the blocks of corresponding shadows.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.TriangleBlocks
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.NhdGluing

/-!
# The polyhedron in corresponding blocks

An isomorphism of full subcomplexes that respects the centres carries the part of the polyhedron
in a block onto the part in the corresponding block, and the derived neighbourhood is a
neighbourhood of every point of the polyhedron.

## Main results

* `HandleCalculus.image_inter_dualCell`: the images.
* `HandleCalculus.derivedNhd_mem_nhdsWithin`: the neighbourhood.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Filter Topology
open Canon.GluingSpines (chainSet restrict fullSet IsVertexIso centre_mem_iff space_restrict)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F} {c c₁ : Finset E → E}
  {c' c₁' : Finset F → F} {hc : IsCentreMap K c} {hc' : IsCentreMap K' c'} {X : Set E} {X' : Set F}
  {f : E → F}

omit [FiniteDimensional ℝ E] in
/-- The polyhedron in a block, as a set of chains. -/
theorem inter_dualCell_eq_chainSet (hfull : fullSet K X = X)
    (hc₁ : IsCentreMap (derived K c hc) c₁) (p : E) :
    X ∩ dualCell (derived K c hc) c₁ {p} =
      chainSet (derived K c hc) c₁ {r | (r : Set E) ⊆ X ∧ p ∈ r} := by
  conv_lhs => rw [← hfull]
  rw [fullSet_eq_chainSet_derived hc hc₁, dualCell_eq_chainSet, chainSet_inter hc₁]
  refine chainSet_congr fun r hr ↦ ?_
  simp only [mem_inter_iff, mem_ofPred_eq, Finset.singleton_subset_iff]
  refine and_congr_left fun _ ↦ ⟨fun h z hz ↦ ?_, fun h q hq hqr ↦ ?_⟩
  · obtain ⟨q, hq, rfl⟩ := singleton_mem_derived.1 ((derived K c hc).down_closed hr
      (Finset.singleton_subset_iff.2 (Finset.mem_coe.1 hz)) (Finset.singleton_nonempty _))
    exact (centre_mem_iff hc hfull hq).2 (h q hq (Finset.mem_coe.1 hz))
  · exact (centre_mem_iff hc hfull hq).1 (h (Finset.mem_coe.2 hqr))

omit [FiniteDimensional ℝ E] in
/-- **The images of the polyhedron in the blocks.** -/
theorem image_inter_dualCell (hK : K.faces.Finite) (hfull : fullSet K X = X)
    (hfull' : fullSet K' X' = X') (hc₁ : IsCentreMap (derived K c hc) c₁)
    (hc₁' : IsCentreMap (derived K' c' hc') c₁') (hinj : InjOn f X) (hfX : MapsTo f X X')
    (hiso₁ : IsVertexIso f (restrict (derived K c hc) X) (restrict (derived K' c' hc') X'))
    (haff₁ : ∀ r ∈ (restrict (derived K c hc) X).faces,
      ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (r : Set E)))
    (hcent : ∀ r ∈ (restrict (derived K c hc) X).faces, c₁' (r.image f) = f (c₁ r))
    {p : E} (hp : p ∈ X) :
    f '' (X ∩ dualCell (derived K c hc) c₁ {p}) =
      X' ∩ dualCell (derived K' c' hc') c₁' {f p} := by
  classical
  have hconv : X' ∩ dualCell (derived K' c' hc') c₁' {f p} =
      chainSet (derived K' c' hc') c₁' {r | (r : Set F) ⊆ X' ∧ f p ∈ r} := by
    conv_lhs => rw [← hfull']
    rw [fullSet_eq_chainSet_derived hc' hc₁', dualCell_eq_chainSet, chainSet_inter hc₁']
    refine chainSet_congr fun r hr ↦ ?_
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.singleton_subset_iff]
    refine and_congr_left fun _ ↦ ⟨fun h z hz ↦ ?_, fun h q hq hqr ↦ ?_⟩
    · obtain ⟨q, hq, rfl⟩ := singleton_mem_derived.1 ((derived K' c' hc').down_closed hr
        (Finset.singleton_subset_iff.2 (Finset.mem_coe.1 hz)) (Finset.singleton_nonempty _))
      exact (centre_mem_iff hc' hfull' hq).2 (h q hq (Finset.mem_coe.1 hz))
    · exact (centre_mem_iff hc' hfull' hq).1 (h (Finset.mem_coe.2 hqr))
  rw [hconv, inter_dualCell_eq_chainSet hfull hc₁ p]
  refine image_chainSet_of_vertexIso (finite_derived hK) hc₁ hc₁' hiso₁ haff₁ hcent
    (fun r _ h ↦ h.1) (fun r _ h ↦ h.1) fun r hr ↦ ?_
  refine ⟨fun h ↦ ⟨hr.2, ?_⟩, fun h ↦ ⟨?_, Finset.mem_image_of_mem f h.2⟩⟩
  · obtain ⟨z, hz, hzp⟩ := Finset.mem_image.1 h.2
    exact hinj (hr.2 hz) hp hzp ▸ hz
  · rw [Finset.coe_image]
    exact (hfX.mono_left hr.2).image_subset

omit [FiniteDimensional ℝ E] in
/-- The derived neighbourhood is a neighbourhood of the points of the polyhedron. -/
theorem derivedNhd_mem_nhdsWithin {T : SimplicialComplex ℝ E} (hT : T.faces.Finite)
    {c : Finset E → E} (hc : IsCentreMap T c) (hfull : fullSet T X = X) {x : E} (hx : x ∈ X) :
    derivedNhd T c X ∈ 𝓝[T.space] x := by
  classical
  have hD : (derived T c hc).faces.Finite := finite_derived hT
  have := hD.to_subtype
  rw [← Canon.GluingSpines.fullSet_derived hc hfull] at hx
  obtain ⟨y, ⟨hy, hyX⟩, hxy⟩ := mem_iUnion₂.1 hx
  filter_upwards [nhdsWithin_le_nhds (eventually_mem_iff_of_finite
    (s := fun t : (derived T c hc).faces ↦ convexHull ℝ ((t : Finset E) : Set E))
    (fun t ↦ (t.1.finite_toSet.isClosed_convexHull (𝕜 := ℝ))) x), self_mem_nhdsWithin] with z hz hzT
  obtain ⟨t, ht, hzt⟩ := mem_space_iff.1 ((isSubdivision_derived hc).space_eq.symm ▸ hzT :
    z ∈ (derived T c hc).space)
  obtain ⟨q, hq, hqy⟩ : ∃ q ∈ t, q ∈ y := by
    have hxty := (derived T c hc).inter_subset_convexHull ht hy ⟨hz ⟨t, ht⟩ hzt, hxy⟩
    by_contra! hne
    have he : (t : Set E) ∩ (y : Set E) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun q hq ↦ hne q hq.1 hq.2
    rw [he, convexHull_empty] at hxty
    exact hxty
  obtain ⟨C, hC, hne, rfl⟩ := mem_derived.1 ht
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hq
  have hrX : (r : Set E) ⊆ X := (centre_mem_iff hc hfull (hC.1 r hr)).1 (hyX hqy)
  obtain ⟨m, hm, hmin⟩ := C.exists_min_image Finset.card hne
  have hle : ∀ s ∈ C, m ⊆ s := fun s hs ↦ (hC.2 m hm s hs).elim id fun h ↦
    (Finset.eq_of_subset_of_card_le h (hmin s hs)).ge
  obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces (hC.1 m hm)
  exact mem_derivedNhd.2 ⟨C, hC, hne, ⟨v, hrX (hle r hr hv), fun s hs ↦ hle s hs hv⟩, hzt⟩

end HandleCalculus

end

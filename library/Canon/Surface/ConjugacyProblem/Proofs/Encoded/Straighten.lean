/-
The arcs of the cell system made straight.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.BandDisc
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.EdgeArc
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.InnerMotion
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.PolygonPath

/-!
# The arcs of the cell system made straight

After the inner triangles are straight, the images of the arcs along them lie in their sides and
the images of the boundary arcs in the edges.  The images of the bands have disjoint open parts
that miss the straight triangles, and in each of them a motion takes the crosscut across the side
onto a polygon.

## Main results

* `NormalSurfaces.Conjugacy.exists_straightened`: an isotopic homeomorphism with all arcs
  polygonal.
-/

open Set Metric Homeomorph Canon

namespace NormalSurfaces.Conjugacy

variable {c : ℕ × List (List ℕ)}

/-- An open set around a point is carried by a homeomorphism of the space to the trace of an open
set. -/
theorem exists_isOpen_image {E : Type*} [TopologicalSpace E] {X : Set E} (k : X ≃ₜ X) {U : Set E}
    (hU : IsOpen U) : ∃ V, IsOpen V ∧ ∀ x : X, (k x : E) ∈ V ↔ (x : E) ∈ U := by
  obtain ⟨V, hV, he⟩ := isOpen_induced_iff.1
    (k.isOpenMap _ (hU.preimage (continuous_subtype_val : Continuous fun x : X => (x : E))))
  refine ⟨V, hV, fun x => ?_⟩
  rw [← mem_preimage (f := fun x : X => (x : E)), he, k.injective.mem_set_image]
  rfl

/-- The open part of a triangle filled by a disc misses its rim. -/
theorem notMem_openFace_of_range_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Geometry.SimplicialComplex ℝ E}
    {δ : C((closedBall (0 : ℂ) 1), K.space)} (hδ : Function.Injective δ) {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (h3 : s.card = 3)
    (hsub : openFace s ⊆ range fun z => (δ z : E)) {z : (closedBall (0 : ℂ) 1)}
    (hz : ‖(z : ℂ)‖ = 1) : (δ z : E) ∉ openFace s := by
  intro hzs
  obtain ⟨π, hπ, Ω, hΩ, hΩs⟩ := exists_openFace_param (m := 2) hs h3
  obtain ⟨w, hw, hwz⟩ := hΩs.superset hzs
  let L : ℂ ≃L[ℝ] (Fin 2 → ℝ) := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin 2) ℝ)
  refine notMem_rim_of_plane hδ (π := π ∘ L) (W := L ⁻¹' Ω) (hΩ.preimage L.continuous)
    (π.continuous.comp L.continuous).continuousOn (hπ.comp L.injective).injOn
    (fun v hv => hsub (hΩs.subset (mem_image_of_mem π hv)))
    (show L.symm w ∈ L ⁻¹' Ω by simpa using hw) ⟨z, hz, by simp [hwz]⟩

/-- The closed edges of a finite complex are covered by segments. -/
theorem inSegments_edgeUnion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    InSegments K (edgeUnion K) := by
  classical
  refine ⟨hK.toFinset.biUnion fun e => if e.card ≤ 2 then e ×ˢ e else ∅, fun p hp => ?_, ?_⟩
  · obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.1 hp
    split_ifs at hpe with h
    · obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hpe
      exact ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ h₁)
        (subset_convexHull ℝ _ h₂)).trans (K.convexHull_subset_space (hK.mem_toFinset.1 he))
    · simp at hpe
  · refine iUnion₂_subset fun e he x hx => ?_
    have hne := K.nonempty_of_mem_faces he.1
    obtain ⟨u, v, hu, hv, hsub⟩ : ∃ u v, u ∈ e ∧ v ∈ e ∧ e ⊆ {u, v} := by
      rcases (show e.card = 1 ∨ e.card = 2 by have := hne.card_pos; have := he.2; omega) with h | h
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 h
        exact ⟨u, u, by simp, by simp, by simp⟩
      · obtain ⟨u, v, -, rfl⟩ := Finset.card_eq_two.1 h
        exact ⟨u, v, by simp, by simp, subset_rfl⟩
    refine mem_biUnion (x := (u, v)) (Finset.mem_biUnion.2 ⟨e, hK.mem_toFinset.2 he.1,
      by rw [if_pos he.2]; exact Finset.mem_product.2 ⟨hu, hv⟩⟩) ?_
    rw [← convexHull_pair]
    exact convexHull_mono (by simpa using Finset.coe_subset.2 hsub) hx

/-- Outside its open face, a straight triangle is covered by segments. -/
theorem inSegments_diff_openFace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} {s : Finset E} (h3 : s.card = 3)
    (hsub : convexHull ℝ (s : Set E) ⊆ K.space) :
    InSegments K (convexHull ℝ (s : Set E) \ openFace s) := by
  classical
  refine ⟨s ×ˢ s, fun p hp => ?_, fun x hx => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
    exact ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ h₁)
      (subset_convexHull ℝ _ h₂)).trans hsub
  · obtain ⟨g, hgs, hg, hxg⟩ := exists_mem_openFace hx.1
    have hcard : g.card ≤ 2 := by
      by_contra h
      exact hx.2 (Finset.eq_of_subset_of_card_le hgs (by omega) ▸ hxg)
    obtain ⟨u, v, hu, hv, hsub⟩ : ∃ u v, u ∈ g ∧ v ∈ g ∧ g ⊆ {u, v} := by
      rcases (show g.card = 1 ∨ g.card = 2 by have := hg.card_pos; omega) with h | h
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 h
        exact ⟨u, u, by simp, by simp, by simp⟩
      · obtain ⟨u, v, -, rfl⟩ := Finset.card_eq_two.1 h
        exact ⟨u, v, by simp, by simp, subset_rfl⟩
    refine mem_biUnion (x := (u, v)) (Finset.mem_product.2 ⟨hgs hu, hgs hv⟩) ?_
    rw [← convexHull_pair]
    exact convexHull_mono (by simpa using Finset.coe_subset.2 hsub)
      (openFace_subset_convexHull g hxg)

variable (hM : TopManifold.IsTopologicalManifold 2 (listComplex c).space)
include hM

/-- A segment gives access to the image of a band at either end of its crosscut. -/
theorem exists_band_access {e : Finset (Fin (c.1 + 1))}
    {δ : C((closedBall (0 : ℂ) 1), (listComplex c).space)} (hδ : Function.Injective δ)
    {P : (closedBall (0 : ℂ) 1)} (hP : ‖(P : ℂ)‖ = 1)
    (hend : IsInnerEnd e δ P ∨ ∃ U, IsOpen U ∧ (δ P : Fin (c.1 + 1) → ℝ) ∈ U ∧
      (listComplex c).space ∩ U ⊆ range fun z => (δ z : Fin (c.1 + 1) → ℝ))
    (k : (listComplex c).space ≃ₜ (listComplex c).space)
    {Δ : Triangle c → Finset (Fin (c.1 + 1) → ℝ)}
    (hΔ : ∀ t : Triangle c, AffineIndependent ℝ ((↑) : Δ t → Fin (c.1 + 1) → ℝ) ∧
      (Δ t).card = 3 ∧ (∃ f ∈ topFaces (finite_faces_listComplex c) 2,
        convexHull ℝ (Δ t : Set (Fin (c.1 + 1) → ℝ)) ⊆ openFace f) ∧
      ∀ x : (listComplex c).space,
        (k x : Fin (c.1 + 1) → ℝ) ∈ convexHull ℝ (Δ t : Set (Fin (c.1 + 1) → ℝ)) ↔
          (x : Fin (c.1 + 1) → ℝ) ∈ innerTriangle c t.1) :
    ∃ q, q ≠ (k (δ P) : Fin (c.1 + 1) → ℝ) ∧
      segment ℝ (k (δ P) : Fin (c.1 + 1) → ℝ) q \ {(k (δ P) : Fin (c.1 + 1) → ℝ)} ⊆
      (fun z => (k (δ z) : Fin (c.1 + 1) → ℝ)) '' {z | ‖(z : ℂ)‖ < 1} := by
  classical
  have hK := finite_faces_listComplex c
  set p : Fin (c.1 + 1) → ℝ := (k (δ P) : Fin (c.1 + 1) → ℝ) with hp
  rcases hend with ⟨t, w, ht, -, -, hPB, hcl, U, hU, hPU, hUsub⟩ | ⟨U, hU, hPU, hUsub⟩ <;>
    obtain ⟨V, hV, hVU⟩ := exists_isOpen_image k hU
  · obtain ⟨hi, h3, ⟨f, hf, hfsub⟩, hiff⟩ := hΔ ⟨t, ht⟩
    obtain ⟨q, hq, hseg⟩ := exists_segment_outside hM hi h3 ((mem_topFaces hK).1 hf).1 hfsub
      ((hiff _).2 hPB) (U := V) (by
        have hsub : δ P ∈ closure {y : (listComplex c).space |
            (y : Fin (c.1 + 1) → ℝ) ∉ innerTriangle c t} := by
          rw [closure_subtype]
          convert hcl using 2
          ext y
          exact ⟨fun ⟨z, hz, he⟩ => he ▸ ⟨z.2, hz⟩, fun hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩⟩
        refine map_mem_closure (f := fun y => (k y : Fin (c.1 + 1) → ℝ)) (by fun_prop) hsub ?_
        exact fun y hy => ⟨(k y).2, fun h => hy ((hiff y).1 h)⟩) hV ((hVU _).2 hPU)
    refine ⟨q, hq, fun x hx => ?_⟩
    obtain ⟨⟨hxf, hxV⟩, hxΔ⟩ := hseg hx
    have hxK : x ∈ (listComplex c).space := openFace_subset_space ((mem_topFaces hK).1 hf).1 hxf
    have he : (k (k.symm ⟨x, hxK⟩) : Fin (c.1 + 1) → ℝ) = x := by rw [k.apply_symm_apply]
    obtain ⟨z, hz, hzy⟩ := hUsub ⟨⟨(k.symm ⟨x, hxK⟩).2, (hVU _).1 (by rwa [he])⟩,
      fun h => hxΔ (he ▸ (hiff _).2 h)⟩
    exact ⟨z, hz, by simp only [Subtype.ext hzy, he]⟩
  · let δ' : C((closedBall (0 : ℂ) 1), (listComplex c).space) := ⟨k ∘ δ, by fun_prop⟩
    have hfill : (listComplex c).space ∩ V ⊆ range fun z => (δ' z : Fin (c.1 + 1) → ℝ) := by
      rintro x ⟨hxK, hxV⟩
      have he : (k (k.symm ⟨x, hxK⟩) : Fin (c.1 + 1) → ℝ) = x := by rw [k.apply_symm_apply]
      obtain ⟨z, hz⟩ := hUsub ⟨(k.symm ⟨x, hxK⟩).2, (hVU _).1 (by rwa [he])⟩
      exact ⟨z, show (k (δ z) : Fin (c.1 + 1) → ℝ) = x by rw [Subtype.ext hz, he]⟩
    have hrim : ∀ z : (closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
        (δ' z : Fin (c.1 + 1) → ℝ) ∈ V → ∀ f ∈ topFaces hK 2,
        (δ' z : Fin (c.1 + 1) → ℝ) ∉ openFace f :=
      fun z hz hzV f hf => notMem_openFace_of_rim hK (k.injective.comp hδ) hV hfill hz hzV hf
    obtain ⟨g, hg, hpg⟩ := exists_face_mem_openFace (listComplex c) (k (δ P)).2
    obtain ⟨f, hf, hgf⟩ := exists_triangle_superset hK hM hg
    obtain ⟨q, hq, hseg⟩ := exists_segment_into_openFace
      (convexHull_mono (Finset.coe_subset.2 hgf) (openFace_subset_convexHull g hpg)) hV
      ((hVU _).2 hPU) (hrim P hP ((hVU _).2 hPU) f hf)
    refine ⟨q, hq, fun x hx => ?_⟩
    obtain ⟨hxf, hxV⟩ := hseg hx
    obtain ⟨z, hz⟩ := hfill ⟨openFace_subset_space ((mem_topFaces hK).1 hf).1 hxf, hxV⟩
    refine ⟨z, (mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h => ?_, hz⟩
    simp only at hz
    exact hrim z h (hz.symm ▸ hxV) f hf (hz.symm ▸ hxf)

/-- In the image of a band a motion takes the image of the crosscut onto a polygon. -/
theorem exists_band_motion {e : Finset (Fin (c.1 + 1))}
    {δ : C((closedBall (0 : ℂ) 1), (listComplex c).space)} (hδ : Function.Injective δ)
    {P Q : (closedBall (0 : ℂ) 1)} (hP : ‖(P : ℂ)‖ = 1) (hQ : ‖(Q : ℂ)‖ = 1)
    {A : Set (Fin (c.1 + 1) → ℝ)} (hA : Jordan.IsArc A (δ P) (δ Q))
    (hAsub : A ⊆ (fun z => (δ z : Fin (c.1 + 1) → ℝ)) '' {z | ‖(z : ℂ)‖ < 1} ∪
      {(δ P : Fin (c.1 + 1) → ℝ), (δ Q : Fin (c.1 + 1) → ℝ)})
    (hPend : IsInnerEnd e δ P)
    (hQend : IsInnerEnd e δ Q ∨ ∃ U, IsOpen U ∧ (δ Q : Fin (c.1 + 1) → ℝ) ∈ U ∧
      (listComplex c).space ∩ U ⊆ range fun z => (δ z : Fin (c.1 + 1) → ℝ))
    (k : (listComplex c).space ≃ₜ (listComplex c).space)
    {Δ : Triangle c → Finset (Fin (c.1 + 1) → ℝ)}
    (hΔ : ∀ t : Triangle c, AffineIndependent ℝ ((↑) : Δ t → Fin (c.1 + 1) → ℝ) ∧
      (Δ t).card = 3 ∧ (∃ f ∈ topFaces (finite_faces_listComplex c) 2,
        convexHull ℝ (Δ t : Set (Fin (c.1 + 1) → ℝ)) ⊆ openFace f) ∧
      ∀ x : (listComplex c).space,
        (k x : Fin (c.1 + 1) → ℝ) ∈ convexHull ℝ (Δ t : Set (Fin (c.1 + 1) → ℝ)) ↔
          (x : Fin (c.1 + 1) → ℝ) ∈ innerTriangle c t.1) :
    ∃ (q : (listComplex c).space ≃ₜ (listComplex c).space) (B : Set (Fin (c.1 + 1) → ℝ)),
      (∀ x, x ∉ (k ∘ δ) '' {z | ‖(z : ℂ)‖ < 1} → q x = x) ∧
      InSegments (listComplex c) B ∧
      ∀ x : (listComplex c).space, (x : Fin (c.1 + 1) → ℝ) ∈ A →
        (q (k x) : Fin (c.1 + 1) → ℝ) ∈ B := by
  classical
  have hK := finite_faces_listComplex c
  let δ' : C((closedBall (0 : ℂ) 1), (listComplex c).space) := ⟨k ∘ δ, by fun_prop⟩
  have hδ' : Function.Injective δ' := k.injective.comp hδ
  obtain ⟨q₁, hq₁, hs₁⟩ := exists_band_access hM hδ hP (Or.inl hPend) k hΔ
  obtain ⟨q₂, hq₂, hs₂⟩ := exists_band_access hM hδ hQ hQend k hΔ
  obtain ⟨O, hO, hOe⟩ := exists_isOpen_eq_image hM hδ'
  have hc : IsPreconnected ((listComplex c).space ∩ O) := by
    rw [hOe]
    refine IsPreconnected.image ?_ _ (continuous_subtype_val.comp
      (δ').continuous).continuousOn
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    convert (convex_ball (0 : ℂ) 1).isPreconnected using 1
    ext z
    simp only [mem_image, mem_ball_zero_iff]
    exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha,
      fun h => ⟨⟨z, mem_closedBall_zero_iff.2 h.le⟩, h, rfl⟩⟩
  have hpq : (δ' P : Fin (c.1 + 1) → ℝ) ≠ δ' Q := fun h => by
    obtain ⟨γ, -, hγi, -, h0, h1⟩ := hA
    have h01 : γ 0 = γ 1 := by
      rw [h0, h1, show δ P = δ Q from k.injective (Subtype.ext h)]
    exact zero_ne_one (hγi (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h01)
  have hpO : (δ' P : Fin (c.1 + 1) → ℝ) ∉ O := fun h => by
    obtain ⟨z, hz, hzP⟩ := hOe.subset ⟨(δ' P).2, h⟩
    exact absurd ((hδ' (Subtype.ext hzP)) ▸ hz : ‖(P : ℂ)‖ < 1) hP.not_lt
  obtain ⟨B, hB, hBarc, hBseg⟩ := exists_polygonal_arc hK hO hc hpq hpO (δ' P).2
    (δ' Q).2 (hs₁.trans hOe.superset) (hs₂.trans hOe.superset) hq₁ hq₂
  rw [hOe] at hB
  let f : (Fin (c.1 + 1) → ℝ) → (Fin (c.1 + 1) → ℝ) := fun y =>
    if hy : y ∈ (listComplex c).space then (k ⟨y, hy⟩ : Fin (c.1 + 1) → ℝ) else y
  have hf : ∀ x : (listComplex c).space, f x = k x := fun x => by simp [f, x.2]
  have hAK : A ⊆ (listComplex c).space := fun y hy => by
    rcases hAsub hy with ⟨z, -, rfl⟩ | rfl | rfl <;> exact (δ _).2
  have hAarc : Jordan.IsArc (f '' A) (δ' P) (δ' Q) := by
    have := hA.image (f := f) (ContinuousOn.mono (by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (continuous_subtype_val.comp k.continuous).congr fun x => (hf x).symm) hAK)
      fun a ha b hb hab => by
        rw [hf ⟨a, hAK ha⟩, hf ⟨b, hAK hb⟩] at hab
        exact congrArg Subtype.val (k.injective (Subtype.ext hab))
    rwa [hf, hf] at this
  have hA'sub : f '' A ⊆ (fun z => (δ' z : Fin (c.1 + 1) → ℝ)) '' {z | ‖(z : ℂ)‖ < 1} ∪
      {(δ' P : Fin (c.1 + 1) → ℝ), (δ' Q : Fin (c.1 + 1) → ℝ)} := by
    rintro _ ⟨y, hy, rfl⟩
    rcases hAsub hy with ⟨z, hz, rfl⟩ | rfl | rfl <;> rw [hf]
    exacts [Or.inl ⟨z, hz, rfl⟩, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  obtain ⟨q, -, hfix, himg⟩ :=
    exists_crosscut_motion hM hδ' hP hQ hAarc hA'sub hBarc hB
  exact ⟨q, B, hfix, hBseg, fun x hx => himg (k x) ⟨x, hx, hf x⟩⟩

/-- Every homeomorphism carries the arcs along the boundary into the edges. -/
theorem inSegments_image_boundaryArc (k : (listComplex c).space ≃ₜ (listComplex c).space)
    (p : {p : CornerTriple c // IsBoundarySide c p.1.1 p.1.2.2}) :
    InSegments (listComplex c) ((fun x : (listComplex c).space => (k x : Fin (c.1 + 1) → ℝ)) ''
      {x | (x : Fin (c.1 + 1) → ℝ) ∈ arcPoint (.inr (.inr p)) '' Icc 0 1}) := by
  classical
  refine (inSegments_edgeUnion (finite_faces_listComplex c)).mono ?_
  rintro _ ⟨x, ⟨s, -, hs⟩, rfl⟩
  obtain ⟨t, a, ht, ha, -, h⟩ :=
    (apply_mem_boundarySides_iff hM k).2 (hs ▸ arcPoint_mem_boundarySides p s)
  refine mem_biUnion (x := (t.erase a).map unitVertex) ⟨(listComplex c).down_closed ht.mem_faces
    (Finset.map_subset_map.2 (Finset.erase_subset _ _)) ?_, ?_⟩
    ((convexHull_map_unitVertex _).symm.subset ⟨mem_stdSimplex_of_mem (k x).2, h⟩)
  · rw [← Finset.card_pos, Finset.card_map, Finset.card_erase_of_mem ha, ht.1]
    norm_num
  · rw [Finset.card_map, Finset.card_erase_of_mem ha, ht.1]

/-- An embedded open disc is open in the surface. -/
theorem isOpen_image_openDisc {δ : C((closedBall (0 : ℂ) 1), (listComplex c).space)}
    (hδ : Function.Injective δ) : IsOpen (δ '' {z | ‖(z : ℂ)‖ < 1}) := by
  obtain ⟨O, hO, hOe⟩ := exists_isOpen_eq_image hM hδ
  convert hO.preimage continuous_subtype_val
  ext y
  exact ⟨fun ⟨w, hw, hwy⟩ => (hwy ▸ (hOe.superset ⟨w, hw, rfl⟩).2 : _),
    fun hy => let ⟨w, hw, hwy⟩ := hOe.subset ⟨y.2, hy⟩; ⟨w, hw, Subtype.ext hwy⟩⟩

/-- **The arcs made straight**: a homeomorphism isotopic to `h`, relative to the boundary, carries
every arc of the cell system into finitely many segments. -/
theorem exists_straightened (h : (listComplex c).space ≃ₜ (listComplex c).space)
    {G : Subgroup ((listComplex c).space ≃ₜ (listComplex c).space)}
    (hG : ∀ g : (listComplex c).space ≃ₜ (listComplex c).space,
      (∀ x : (listComplex c).space, (x : _ → ℝ) ∈ boundarySides c → g x = x) → g ∈ G) :
    ∃ k : (listComplex c).space ≃ₜ (listComplex c).space, IsotopicThrough G (k * h⁻¹) 1 ∧
      ∀ a : CutArc c, InSegments (listComplex c)
        ((fun x : (listComplex c).space => (k x : Fin (c.1 + 1) → ℝ)) ''
          {x | (x : Fin (c.1 + 1) → ℝ) ∈ arcPoint a '' Icc 0 1}) := by
  classical
  obtain ⟨k, Δ, hk, hΔ⟩ := exists_inner_motion hM h hG
  have hK := finite_faces_listComplex c
  let J := {e : Finset (Fin (c.1 + 1)) // ∃ t w, IsTriangle c t ∧ w ∈ t ∧ t.erase w = e}
  choose δ P Q A hδ hP hQ hreg hA hAsub hcross hPend hQend using
    fun e : J => exists_band hM e.2
  have hcard : ∀ e : J, e.1.card = 2 := fun e => by
    obtain ⟨t, w, ht, hw, he⟩ := e.2
    rw [← he, Finset.card_erase_of_mem hw, ht.1]
  let δ' : J → C((closedBall (0 : ℂ) 1), (listComplex c).space) := fun e =>
    ⟨k ∘ δ e, by fun_prop⟩
  have hδ' : ∀ e, Function.Injective (δ' e) := fun e => k.injective.comp (hδ e)
  let U : J → Set (listComplex c).space := fun e => δ' e '' {z | ‖(z : ℂ)‖ < 1}
  have hUreg : ∀ e x, k x ∈ U e → (x : Fin (c.1 + 1) → ℝ) ∈ bandRegion e.1 := by
    rintro e x ⟨z, hz, he⟩
    exact hreg e ⟨z, hz, congrArg Subtype.val (k.injective he)⟩
  -- the motions in the bands
  have hq : ∀ e : J, ∃ (q : (listComplex c).space ≃ₜ (listComplex c).space)
      (B : Set (Fin (c.1 + 1) → ℝ)), (∀ x, x ∉ U e → q x = x) ∧
      InSegments (listComplex c) B ∧
      ∀ x : (listComplex c).space, (x : Fin (c.1 + 1) → ℝ) ∈ A e →
        (q (k x) : Fin (c.1 + 1) → ℝ) ∈ B := fun e =>
    exists_band_motion hM (hδ e) (hP e) (hQ e) (hA e) (hAsub e) (hPend e) (hQend e) k hΔ
  choose q B hqfix hBseg hqA using hq
  obtain ⟨g, hg, hgq, hgfix⟩ := exists_combined_motion (U := U) (fun e e' hne =>
    Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨y, rfl⟩ := k.surjective x
      exact (disjoint_bandRegion fun h => hne (Subtype.ext h)).le_bot
        ⟨hUreg e y hx, hUreg e' y hx'⟩)
    (fun e => isotopicThrough_one_of_disc hM hG (hδ' e) (hqfix e)) hqfix
  -- inner triangles are fixed, bands are moved by their own motion
  have hginner : ∀ (t : Triangle c) (x : (listComplex c).space),
      (x : Fin (c.1 + 1) → ℝ) ∈ innerTriangle c t.1 → g (k x) = k x := fun t x hx =>
    hgfix _ fun e he => notMem_innerTriangle_of_mem_bandRegion t.2 (hcard e) (hUreg e x he) hx
  have hgband : ∀ e (x : (listComplex c).space), (x : Fin (c.1 + 1) → ℝ) ∈ A e →
      g (k x) = q e (k x) := by
    intro e x hx
    by_cases he : k x ∈ U e
    · exact hgq e _ he
    rw [hqfix e _ he]
    refine hgfix _ fun e' he' => ?_
    rcases eq_or_ne e' e with rfl | hne
    · exact he he'
    obtain ⟨z, hz⟩ : ∃ z, δ e z = x := by
      rcases hAsub e hx with ⟨z, -, hz⟩ | hz | hz
      exacts [⟨z, Subtype.ext hz⟩, ⟨P e, Subtype.ext hz.symm⟩, ⟨Q e, Subtype.ext hz.symm⟩]
    have hopen : IsOpen (U e') := isOpen_image_openDisc hM (hδ' e')
    obtain ⟨_, hy', ⟨w, hw, rfl⟩⟩ := mem_closure_iff.1
      (map_mem_closure (f := δ' e) (δ' e).continuous (closure_openDisc.superset (mem_univ z))
        (mapsTo_image _ _)) _ hopen
      (show δ' e z ∈ U e' by rw [show δ' e z = k x from congrArg k hz]; exact he')
    exact (disjoint_bandRegion fun h => hne (Subtype.ext h)).le_bot
      ⟨hUreg e' (δ e w) hy', hUreg e (δ e w) ⟨w, hw, rfl⟩⟩
  refine ⟨g * k, ?_, fun a => ?_⟩
  · rw [mul_assoc]
    exact hg.mul_one hk
  rcases a with ⟨⟨t, w⟩, ht, hw⟩ | ⟨⟨t, v, b⟩, ht, hv, hb, hvb⟩ |
    ⟨⟨⟨t, v, b⟩, ht, hv, hb, hvb⟩, hbd⟩
  · refine (hBseg ⟨t.erase w, t, w, ht, hw, rfl⟩).mono ?_
    rintro _ ⟨x, ⟨s, hs, hsx⟩, rfl⟩
    have hxA : (x : Fin (c.1 + 1) → ℝ) ∈ A ⟨t.erase w, t, w, ht, hw, rfl⟩ :=
      hsx ▸ hcross _ ⟨(t, w), ht, hw⟩ rfl s hs
    show (g (k x) : Fin (c.1 + 1) → ℝ) ∈ _
    rw [hgband _ x hxA]
    exact hqA _ x hxA
  · obtain ⟨hi, h3, ⟨f, hf, hfsub⟩, hiff⟩ := hΔ ⟨t, ht⟩
    refine (inSegments_diff_openFace h3
      (hfsub.trans (openFace_subset_space ((mem_topFaces hK).1 hf).1))).mono ?_
    rintro _ ⟨x, ⟨s, hs, hsx⟩, rfl⟩
    have hxB : (x : Fin (c.1 + 1) → ℝ) ∈ innerTriangle c t := hsx ▸ ⟨arcPoint_mem _ hs.1 hs.2,
      fun i hi => trianglePoint_off hi, fun i hi => by
        simp only [arcPoint, trianglePoint, hi, not_true_eq_false, if_false]
        split_ifs <;> linarith [hs.1, hs.2]⟩
    show (g (k x) : Fin (c.1 + 1) → ℝ) ∈ _
    rw [hginner ⟨t, ht⟩ x hxB]
    refine ⟨(hiff x).2 hxB, ?_⟩
    obtain ⟨η, hη, hηr, hηo⟩ := exists_inner_disc ht
    obtain ⟨z, rfl⟩ := (hηr x).2 hxB
    refine notMem_openFace_of_range_eq (δ := ⟨k ∘ η, by fun_prop⟩) (k.injective.comp hη) hi h3
      (fun y hy => ?_) ((mem_closedBall_zero_iff.1 z.2).eq_of_not_lt fun hlt => ?_)
    · have hyK := openFace_subset_space ((mem_topFaces hK).1 hf).1
        (hfsub (openFace_subset_convexHull _ hy))
      obtain ⟨z', hz'⟩ := (hηr (k.symm ⟨y, hyK⟩)).2 ((hiff _).1 (by
        rw [k.apply_symm_apply]
        exact openFace_subset_convexHull _ hy))
      exact ⟨z', show (k (η z') : Fin (c.1 + 1) → ℝ) = y by rw [hz', k.apply_symm_apply]⟩
    · have := (hηo z).1 hlt b hb
      rw [← hsx] at this
      simp only [arcPoint, trianglePoint_snd hb hvb] at this
      exact lt_irrefl _ this
  · exact inSegments_image_boundaryArc hM (g * k) _

end NormalSurfaces.Conjugacy

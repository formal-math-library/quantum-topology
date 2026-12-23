/-
Oriented polyhedra seen through a linear map that is invertible on them.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Sign
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Topology.PiecewiseLinear.Shadow.Embedding
import Canon.Lemmas.SimplicialComplex.LinearBijOn

/-!
# Transport along linear maps

Let continuous linear maps `J`, `J'` be inverse to each other on the spaces of complexes `W` and
`W'` whose faces correspond under `J`.  Embedded cubes, signed volumes, flat simple subpolyhedra
and their regions then correspond.  This is how an oriented complex in a normed space is
seen in the span of its vertices.

## Main results

* `HandleCalculus.isPositiveCube_image`, `HandleCalculus.hasSignedVolume_image_iff`.
* `HandleCalculus.discPoints_image`, `HandleCalculus.regionAt_image`.
* `HandleCalculus.isFlatSimpleSubpolyhedron_image`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation Topology

namespace HandleCalculus

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {J : E →L[ℝ] F} {J' : F →L[ℝ] E}
  {W : SimplicialComplex ℝ E} {W' : SimplicialComplex ℝ F}

section

variable [DecidableEq F]

/-- The space of the corresponding complex is the image. -/
theorem space_image (hW' : W'.faces = Finset.image J '' W.faces) : W'.space = J '' W.space := by
  ext y
  simp only [mem_space_iff, hW', mem_image]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hy⟩
    rw [Finset.coe_image, ← ContinuousLinearMap.coe_coe, ← LinearMap.image_convexHull] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, ⟨s, hs, hx⟩, rfl⟩
  · rintro ⟨x, ⟨s, hs, hx⟩, rfl⟩
    refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
    rw [Finset.coe_image, ← ContinuousLinearMap.coe_coe, ← LinearMap.image_convexHull]
    exact mem_image_of_mem _ hx

/-- The inverse map gives the inverse correspondence. -/
theorem transport_symm [DecidableEq E] (hW : W.faces.Finite)
    (hW' : W'.faces = Finset.image J '' W.faces) (hJ : LeftInvOn J' J W.space) :
    W'.faces.Finite ∧ W.faces = Finset.image J' '' W'.faces ∧ LeftInvOn J J' W'.space := by
  refine ⟨hW' ▸ hW.image _, ?_, ?_⟩
  · rw [hW', image_image]
    refine ((image_congr fun s hs ↦ ?_).trans (image_id' _)).symm
    rw [Finset.image_image]
    exact (Finset.image_congr fun x hx ↦
      hJ (W.convexHull_subset_space hs (subset_convexHull ℝ _ hx))).trans Finset.image_id
  · rw [space_image hW']
    rintro _ ⟨x, hx, rfl⟩
    rw [hJ hx]

variable [DecidableEq E] {n : ℕ} {ω : W.Orientation n} {ω' : W'.Orientation n}

/-- Listings of simplices go to listings. -/
theorem isOrderedFace_image (hW' : W'.faces = Finset.image J '' W.faces)
    (hJ : LeftInvOn J' J W.space) {u : Fin (n + 1) → E} (hu : W.IsOrderedFace u) :
    W'.IsOrderedFace (J ∘ u) := by
  have hmem : ∀ i, u i ∈ W.space := fun i ↦ W.convexHull_subset_space hu.2
    (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem u (Finset.mem_univ i))))
  refine ⟨fun i j h ↦ hu.1 ?_, ?_⟩
  · rw [← hJ (hmem i), ← hJ (hmem j)]
    exact congrArg J' h
  · rw [hW', ← Finset.image_image]
    exact ⟨_, hu.2, rfl⟩

/-- Orientations that agree on corresponding listings agree in both directions. -/
theorem toFun_image_symm (hW : W.faces.Finite) (hW' : W'.faces = Finset.image J '' W.faces)
    (hJ : LeftInvOn J' J W.space)
    (hω : ∀ u, W.IsOrderedFace u → ω'.toFun (J ∘ u) = ω.toFun u) {v : Fin (n + 1) → F}
    (hv : W'.IsOrderedFace v) : ω.toFun (J' ∘ v) = ω'.toFun v := by
  obtain ⟨-, hWf, hJ'⟩ := transport_symm hW hW' hJ
  rw [← hω _ (isOrderedFace_image hWf hJ' hv)]
  refine congrArg ω'.toFun (funext fun i ↦ hJ' ?_)
  exact W'.convexHull_subset_space hv.2
    (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem v (Finset.mem_univ i))))

/-- Signed volumes are kept. -/
theorem hasSignedVolume_image (hW' : W'.faces = Finset.image J '' W.faces)
    (hJ : LeftInvOn J' J W.space) (hω : ∀ u, W.IsOrderedFace u → ω'.toFun (J ∘ u) = ω.toFun u)
    {p : Fin (n + 1) → E} {c : ℝ} (h : ω.HasSignedVolume p c) :
    ω'.HasSignedVolume (J ∘ p) c := by
  obtain ⟨u, M, hu, h0, h1, hp, rfl⟩ := h
  refine ⟨J ∘ u, M, isOrderedFace_image hW' hJ hu, h0, h1, fun i ↦ ?_, by rw [hω u hu]⟩
  simp only [Function.comp_apply, hp i, map_sum, map_smul]

/-- The signed volume of points of `W` is that of their images. -/
theorem hasSignedVolume_image_iff (hW : W.faces.Finite)
    (hW' : W'.faces = Finset.image J '' W.faces) (hJ : LeftInvOn J' J W.space)
    (hω : ∀ u, W.IsOrderedFace u → ω'.toFun (J ∘ u) = ω.toFun u) {p : Fin (n + 1) → E}
    (hp : ∀ i, p i ∈ W.space) {c : ℝ} :
    ω'.HasSignedVolume (J ∘ p) c ↔ ω.HasSignedVolume p c := by
  refine ⟨fun h ↦ ?_, hasSignedVolume_image hW' hJ hω⟩
  obtain ⟨-, hWf, hJ'⟩ := transport_symm hW hW' hJ
  have := hasSignedVolume_image hWf hJ' (fun v hv ↦ toFun_image_symm hW hW' hJ hω hv) h
  rwa [show J' ∘ J ∘ p = p from funext fun i ↦ hJ (hp i)] at this

end

/-- A composite of a piecewise linear map with a linear one is piecewise linear. -/
theorem isPLMap_linear_comp {T : SimplicialComplex ℝ G} {f : T.space → E} (hf : T.IsPLMap f)
    (J : E →L[ℝ] F) : T.IsPLMap fun x ↦ J (f x) := by
  obtain ⟨hT, S, hS, hsp, haff⟩ := hf
  refine ⟨hT, S, hS, hsp, fun s hs ↦ ?_⟩
  obtain ⟨a, ha⟩ := haff s hs
  exact ⟨J.toLinearMap.toAffineMap.comp a, fun x hx ↦ congrArg J (ha x hx)⟩

/-- Embedded polyhedra of `W` go to embedded polyhedra. -/
theorem isPLEmbeddingOn_image {X : Set G} {f : G → E} (hf : IsPLEmbeddingOn X f)
    (hJ : LeftInvOn J' J W.space) (hfW : f '' X ⊆ W.space) :
    IsPLEmbeddingOn X fun x ↦ J (f x) := by
  obtain ⟨hinj, T, hT, hPL⟩ := hf
  exact ⟨fun x hx y hy e ↦ hinj hx hy
    (hJ.injOn (hfW (mem_image_of_mem f hx)) (hfW (mem_image_of_mem f hy)) e),
    T, hT, isPLMap_linear_comp hPL J⟩

/-- Neighbourhoods in a finite polyhedron go to neighbourhoods in its image. -/
theorem image_mem_nhdsWithin {K S : Set E} (hK : IsCompact K) (hJ : InjOn J K) {x : E}
    (hx : x ∈ K) (hS : S ∈ 𝓝[K] x) : J '' S ∈ 𝓝[J '' K] J x := by
  obtain ⟨U, hU, hxU, hUS⟩ := mem_nhdsWithin.1 hS
  refine mem_nhdsWithin.2 ⟨(J '' (K \ U))ᶜ,
    ((hK.diff hU).image J.continuous).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨y, ⟨hy, hyU⟩, he⟩
    exact hyU (hJ hy hx he ▸ hxU)
  · rintro _ ⟨hnot, y, hy, rfl⟩
    exact mem_image_of_mem J (hUS ⟨by_contra fun hyU ↦ hnot ⟨y, ⟨hy, hyU⟩, rfl⟩, hy⟩)

/-- Compact polyhedra in `W` go to compact polyhedra. -/
theorem isCompactPolyhedron_image {X : Set E} (hX : IsCompactPolyhedron X) (hXW : X ⊆ W.space)
    (hJ : LeftInvOn J' J W.space) : IsCompactPolyhedron (J '' X) := by
  classical
  obtain ⟨T, hT, rfl⟩ := hX
  exact ⟨T.imageOfInjOn J.toLinearMap (hJ.injOn.mono hXW), finite_faces_imageOfInjOn _ _ _ hT,
    space_imageOfInjOn _ _ _⟩

/-- Points of a given kind go to points of that kind. -/
theorem isPLPointOfKind_image {X : Set E} {m : Set (Fin 3 → ℝ)} {x : E}
    (h : IsPLPointOfKind X m x) (hX : IsCompact X) (hXW : X ⊆ W.space) (hx : x ∈ X)
    (hJ : LeftInvOn J' J W.space) : IsPLPointOfKind (J '' X) m (J x) := by
  obtain ⟨f, hf, h0, hsub, hnhds⟩ := h
  refine ⟨fun p ↦ J (f p), isPLEmbeddingOn_image hf hJ (hsub.trans hXW), congrArg J h0, ?_, ?_⟩
  · rw [show (fun p ↦ J (f p)) '' m = J '' (f '' m) from (image_image J f m).symm]
    exact image_mono hsub
  · rw [show (fun p ↦ J (f p)) '' m = J '' (f '' m) from (image_image J f m).symm]
    exact image_mem_nhdsWithin hX (hJ.injOn.mono hXW) hx hnhds

/-- A flat simple subpolyhedron is compact and lies in the manifold. -/
theorem isCompact_and_subset {X : Set E} {W : Set E} (hX : IsFlatSimpleSubpolyhedron X W) :
    IsCompact X ∧ X ⊆ W := by
  obtain ⟨T, hT, hTX⟩ := hX.1.2.1
  refine ⟨hTX ▸ isCompact_space_of_finite_faces hT, fun x hx ↦ ?_⟩
  obtain ⟨g, m, -, -, h0, hsub, -⟩ := hX.2 x hx
  exact h0 ▸ hsub (mem_image_of_mem g ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩)

variable [DecidableEq E] [DecidableEq F]

/-- The disc points correspond. -/
theorem discPoints_image (hW : W.faces.Finite) (hW' : W'.faces = Finset.image J '' W.faces)
    (hJ : LeftInvOn J' J W.space) {X : Set E} (hX : IsCompact X) (hXW : X ⊆ W.space) :
    discPoints (J '' X) = J '' discPoints X := by
  obtain ⟨-, -, hJ'⟩ := transport_symm hW hW' hJ
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, hx, rfl⟩, hk⟩
    have := isPLPointOfKind_image hk (hX.image J.continuous)
      (space_image hW' ▸ image_mono hXW) (mem_image_of_mem J hx) hJ'
    rw [image_image, (show EqOn (fun y ↦ J' (J y)) id X from fun y hy ↦ hJ (hXW hy)).image_eq,
      image_id, hJ (hXW hx)] at this
    exact mem_image_of_mem J ⟨hx, this⟩
  · rintro _ ⟨x, ⟨hx, hk⟩, rfl⟩
    exact ⟨mem_image_of_mem J hx, isPLPointOfKind_image hk hX hXW hx hJ⟩

omit [DecidableEq E] [DecidableEq F] in
/-- The inverse map takes back the image of a part of `W`. -/
theorem image_image_inverse (hJ : LeftInvOn J' J W.space) {S : Set E} (hS : S ⊆ W.space) :
    J' '' (J '' S) = S := by
  rw [image_image, (show EqOn (fun y ↦ J' (J y)) id S from fun y hy ↦ hJ (hS hy)).image_eq,
    image_id]

/-- The regions correspond. -/
theorem regionAt_image (hW : W.faces.Finite) (hW' : W'.faces = Finset.image J '' W.faces)
    (hJ : LeftInvOn J' J W.space) {X : Set E} (hX : IsCompact X) (hXW : X ⊆ W.space) {x : E}
    (hx : x ∈ X) : regionAt (J '' X) (J x) = J '' regionAt X x := by
  have hd := discPoints_image hW hW' hJ hX hXW
  have hsub : discPoints X ⊆ W.space := fun y hy ↦ hXW hy.1
  by_cases hx : x ∈ discPoints X
  swap
  · rw [regionAt, regionAt, connectedComponentIn_eq_empty hx, image_empty]
    refine connectedComponentIn_eq_empty fun h ↦ hx ?_
    obtain ⟨z, hz, he⟩ := hd ▸ h
    exact hJ.injOn (hsub hz) (hXW (by assumption)) he ▸ hz
  refine Subset.antisymm ?_ ?_
  · intro y hy
    have hyd : y ∈ discPoints (J '' X) := connectedComponentIn_subset _ _ hy
    obtain ⟨z, hz, rfl⟩ := hd ▸ hyd
    refine mem_image_of_mem J ?_
    have hpre : IsPreconnected (J' '' regionAt (J '' X) (J x)) :=
      isPreconnected_connectedComponentIn.image J' J'.continuous.continuousOn
    have hin : J' '' regionAt (J '' X) (J x) ⊆ discPoints X := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨w', hw', rfl⟩ := hd ▸ connectedComponentIn_subset _ _ hw
      rwa [hJ (hsub hw')]
    have hxmem : x ∈ J' '' regionAt (J '' X) (J x) :=
      ⟨J x, mem_connectedComponentIn (hd.symm ▸ mem_image_of_mem J hx), hJ (hsub hx)⟩
    rw [← hJ (hsub hz)]
    exact hpre.subset_connectedComponentIn hxmem hin ⟨_, hy, rfl⟩
  · exact (isPreconnected_connectedComponentIn.image J J.continuous.continuousOn)
      |>.subset_connectedComponentIn (mem_image_of_mem J (mem_connectedComponentIn hx))
      (hd ▸ image_mono (connectedComponentIn_subset _ _))

omit [DecidableEq E] in
/-- Flat simple subpolyhedra go to flat simple subpolyhedra. -/
theorem isFlatSimpleSubpolyhedron_image (hW : W.faces.Finite)
    (hW' : W'.faces = Finset.image J '' W.faces) (hJ : LeftInvOn J' J W.space) {X : Set E}
    (hX : IsFlatSimpleSubpolyhedron X W.space) :
    IsFlatSimpleSubpolyhedron (J '' X) W'.space := by
  have hXW : X ⊆ W.space := fun x hx ↦ by
    obtain ⟨g, m, -, -, h0, hsub, -⟩ := hX.2 x hx
    exact h0 ▸ hsub (mem_image_of_mem g ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩)
  have hXc : IsCompact X := by
    obtain ⟨T, hT, hTX⟩ := hX.1.2.1
    exact hTX ▸ isCompact_space_of_finite_faces hT
  refine ⟨⟨hX.1.1.image J, isCompactPolyhedron_image hX.1.2.1 hXW hJ, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases hX.1.2.2 x hx with h | h | h
    exacts [.inl (isPLPointOfKind_image h hXc hXW hx hJ),
      .inr (.inl (isPLPointOfKind_image h hXc hXW hx hJ)),
      .inr (.inr (isPLPointOfKind_image h hXc hXW hx hJ))]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, m, hm, hg, h0, hsub, hnhds, hiff⟩ := hX.2 x hx
    have himg : (fun p ↦ J (g p)) '' Icc (-1) 1 = J '' (g '' Icc (-1) 1) :=
      (image_image J g _).symm
    refine ⟨fun p ↦ J (g p), m, hm, isPLEmbeddingOn_image hg hJ hsub, congrArg J h0, ?_, ?_,
      fun p hp ↦ ?_⟩
    · rw [himg, space_image hW']
      exact image_mono hsub
    · rw [himg, space_image hW']
      exact image_mem_nhdsWithin (isCompact_space_of_finite_faces hW) hJ.injOn (hXW hx) hnhds
    · rw [← hiff p hp]
      exact ⟨fun ⟨y, hy, he⟩ ↦ hJ.injOn (hXW hy) (hsub (mem_image_of_mem g hp)) he ▸ hy,
        fun h ↦ mem_image_of_mem J h⟩

omit [DecidableEq E] [DecidableEq F] in
/-- A linear map that is invertible on a finite polyhedron embeds it. -/
theorem isPLEmbeddingOn_linear (hW : W.faces.Finite) (hJ : LeftInvOn J' J W.space) :
    IsPLEmbeddingOn W.space J :=
  ⟨hJ.injOn, W, rfl, isPLMap_of_linear hW J.toLinearMap fun _ ↦ rfl⟩

variable {n : ℕ} {ω : W.Orientation n} {ω' : W'.Orientation n}

/-- Positive cubes go to positive cubes. -/
theorem isPositiveCube_image (hW : W.faces.Finite) (hW' : W'.faces = Finset.image J '' W.faces)
    (hJ : LeftInvOn J' J W.space) (hω : ∀ u, W.IsOrderedFace u → ω'.toFun (J ∘ u) = ω.toFun u)
    {g : (Fin n → ℝ) → E} (hg : ω.IsPositiveCube g) :
    ω'.IsPositiveCube fun p ↦ J (g p) := by
  obtain ⟨hemb, ⟨S, hS, hcov⟩, hpos⟩ := hg
  have hsub : g '' Icc (-1) 1 ⊆ W.space := fun y hy ↦ by
    obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 (hcov hy)
    exact convexHull_subset_space' (hS u hu) hyu
  refine ⟨isPLEmbeddingOn_image hemb hJ hsub, ⟨S.image fun u ↦ J ∘ u, ?_, ?_⟩, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    exact isOrderedFace_image hW' hJ (hS u hu)
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨u, hu, hpu⟩ := mem_iUnion₂.1 (hcov (mem_image_of_mem g hp))
    refine mem_iUnion₂.2 ⟨J ∘ u, Finset.mem_image_of_mem _ hu, ?_⟩
    rw [range_comp, ← ContinuousLinearMap.coe_coe, ← LinearMap.image_convexHull]
    exact mem_image_of_mem _ hpu
  · intro p c hp haff hc
    have hmem : ∀ i, g (p i) ∈ W.space := fun i ↦ hsub (mem_image_of_mem g (hp i))
    have hc' : ω.HasSignedVolume (fun i ↦ g (p i)) c :=
      (hasSignedVolume_image_iff hW hW' hJ hω hmem).1 hc
    refine hpos p c hp (fun w hw ↦ hJ.injOn ?_ ?_ ?_) hc'
    · exact hsub (mem_image_of_mem g ((convex_Icc (-1 : Fin n → ℝ) 1).sum_mem
        (fun i _ ↦ hw.1 i) hw.2 fun i _ ↦ hp i))
    · obtain ⟨u, M, hu, h0, h1, hgp, -⟩ := hc'
      refine convexHull_subset_space' hu ((convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw.1 i) hw.2
        fun i _ ↦ ?_)
      rw [show g (p i) = ∑ j, M i j • u j from hgp i]
      exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ h0 i k) (h1 i)
        fun k _ ↦ subset_convexHull ℝ _ (mem_range_self k)
    · simp only [map_sum, map_smul]
      exact haff w hw

end HandleCalculus

/-
One cut-open surface for corresponding regions.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Transport
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Lemmas.HandleCalculus.LineField.Proofs.CutSurface
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SheetChart
import Canon.Lemmas.SimplicialComplex.PLEquivComposition
import Canon.Lemmas.Topology.PiecewiseLinear.DiscKind
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Frame.SpineComplex

/-!
# Cut-open surfaces of corresponding regions

A piecewise affine bijection of simple polyhedra carries disc points to disc points, regions to
regions and cut-open surfaces to cut-open surfaces, so that two corresponding regions have cut-open
surfaces on one complex.

## Main results

* `HandleCalculus.LineField.discPoints_map`, `HandleCalculus.LineField.regionAt_map`: disc
  points and regions correspond.
* `HandleCalculus.LineField.IsCutSurface.image`: cut-open surfaces correspond.
* `HandleCalculus.LineField.exists_cutSurface_pair`: one complex for both regions.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends Function

namespace HandleCalculus.LineField

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {X : Set E} {X' : Set F} {f : E → F}

/-- A piecewise affine bijection of compact polyhedra keeps the kinds of points. -/
theorem isPLPointOfKind_map [FiniteDimensional ℝ E] (hX : IsCompactPolyhedron X)
    (hf : IsPiecewiseAffineBijOn f X X') {m : Set (Fin 3 → ℝ)} {x : E} (hx : x ∈ X)
    (h : IsPLPointOfKind X m x) : IsPLPointOfKind X' m (f x) := by
  obtain ⟨e, he, h0, hsub, hn⟩ := h
  have hfc : ContinuousOn f X := hf.isPiecewiseAffineOn.1
  obtain ⟨L, hL, rfl⟩ := hX
  obtain ⟨g, hg, hgf⟩ := exists_symm_space hL hf
  refine ⟨f ∘ e, (GluingSpines.isPLEmbeddingOn_of_injOn ⟨L, hL, rfl⟩ hf.isPiecewiseAffineOn
    hf.bijOn.injOn).comp he (fun z hz => hsub (mem_image_of_mem e hz)), congrArg f h0, ?_, ?_⟩
  · rw [image_comp]
    exact (image_mono hsub).trans hf.bijOn.image_eq.subset
  · have ht : Tendsto g (𝓝[X'] f x) (𝓝[L.space] x) := tendsto_nhdsWithin_iff.2
      ⟨by simpa [hgf.1 hx] using (hg.isPiecewiseAffineOn.1 (f x) (hf.bijOn.mapsTo hx)).tendsto,
        eventually_nhdsWithin_of_forall hg.bijOn.mapsTo⟩
    rw [image_comp]
    filter_upwards [ht hn, self_mem_nhdsWithin] with z hz hzX
    exact ⟨g z, hz, hgf.2 hzX⟩

/-- The disc points correspond. -/
theorem discPoints_map [FiniteDimensional ℝ E] (hX : IsCompactPolyhedron X)
    (hX' : IsCompactPolyhedron X') (hf : IsPiecewiseAffineBijOn f X X') :
    discPoints X' = f '' discPoints X := by
  obtain ⟨L, hL, rfl⟩ := hX
  obtain ⟨g, hg, hgf⟩ := exists_symm_space hL hf
  refine Subset.antisymm (fun z hz => ⟨g z, ⟨hg.bijOn.mapsTo hz.1,
    isPLPointOfKind_map hX' hg hz.1 hz.2⟩, hgf.2 hz.1⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨hf.bijOn.mapsTo hy.1, isPLPointOfKind_map ⟨L, hL, rfl⟩ hf hy.1 hy.2⟩

/-- The regions correspond. -/
theorem regionAt_map [FiniteDimensional ℝ E] (hX : IsCompactPolyhedron X)
    (hX' : IsCompactPolyhedron X') (hf : IsPiecewiseAffineBijOn f X X') {x : E}
    (hx : x ∈ discPoints X) : regionAt X' (f x) = f '' regionAt X x := by
  have hd := discPoints_map hX hX' hf
  obtain ⟨L, hL, rfl⟩ := hX
  obtain ⟨g, hg, hgf⟩ := exists_symm_space hL hf
  have hsub : regionAt L.space x ⊆ L.space :=
    (connectedComponentIn_subset _ _).trans fun y hy => hy.1
  have hsub' : regionAt X' (f x) ⊆ X' :=
    (connectedComponentIn_subset _ _).trans fun y hy => hy.1
  have hfx : f x ∈ discPoints X' := hd ▸ mem_image_of_mem f hx
  refine Subset.antisymm (fun z hz => ⟨g z, ?_, hgf.2 (hsub' hz)⟩) ?_
  · refine IsPreconnected.subset_connectedComponentIn (s := g '' regionAt X' (f x)) ?_
      ⟨f x, mem_connectedComponentIn hfx, hgf.1 hx.1⟩ ?_ (mem_image_of_mem g hz)
    · exact isPreconnected_connectedComponentIn.image g (hg.isPiecewiseAffineOn.1.mono hsub')
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hd.subset (connectedComponentIn_subset _ _ hu)
      rwa [hgf.1 hy.1]
  · exact (isPreconnected_connectedComponentIn.image f
      (hf.isPiecewiseAffineOn.1.mono hsub)).subset_connectedComponentIn
      (mem_image_of_mem f (mem_connectedComponentIn hx))
      (hd.symm ▸ image_mono (connectedComponentIn_subset _ _))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V]
  {C : SimplicialComplex ℝ V} {fC : V → E} {D : Set E}

/-- The image of a cut-open surface under a piecewise affine bijection is a cut-open surface. -/
theorem IsCutSurface.image [FiniteDimensional ℝ E] (h : IsCutSurface X D C fC) (hD : D ⊆ X)
    (hCX : MapsTo fC C.space X) (hX : IsCompactPolyhedron X) (hX' : IsCompactPolyhedron X')
    (hf : IsPiecewiseAffineBijOn f X X') : IsCutSurface X' (f '' D) C (f ∘ fC) := by
  have hd := discPoints_map hX hX' hf
  obtain ⟨-, T, hT, hTf⟩ := GluingSpines.isPLEmbeddingOn_of_injOn hX hf.isPiecewiseAffineOn
    hf.bijOn.injOn
  refine ⟨h.manifold, IsPLMap.comp (L := T) hTf (f := fun y => ⟨fC y, hT.symm ▸ hCX y.2⟩) h.isPL,
    fun y hy => ?_, ((hf.bijOn.injOn.mono hD).bijOn_image).comp h.interior,
    fun y hy => ⟨hf.bijOn.mapsTo (h.boundary hy).1, fun hfy => ?_⟩⟩
  · obtain ⟨N, hN, hinj⟩ := h.immersive y hy
    exact ⟨N ∩ C.space, inter_mem hN self_mem_nhdsWithin, hf.bijOn.injOn.comp
      (hinj.mono inter_subset_left) fun z hz => hCX hz.2⟩
  · obtain ⟨z, hz, he⟩ := hd.subset hfy
    exact (h.boundary hy).2 (hf.bijOn.injOn hz.1 (h.boundary hy).1 he ▸ hz)

/-- **One complex for two regions.**  Corresponding regions of simple polyhedra have cut-open
surfaces on one complex, with corresponding maps. -/
theorem exists_cutSurface_pair [DecidableEq E] [FiniteDimensional ℝ E] {W : Set E} {W' : Set F}
    (hX : IsFlatSimpleSubpolyhedron X W) (hX' : IsFlatSimpleSubpolyhedron X' W')
    (hf : IsPiecewiseAffineBijOn f X X') {x : E} (hx : x ∈ discPoints X) :
    ∃ (k : ℕ) (C : SimplicialComplex ℝ (Fin k → ℝ)) (fC : (Fin k → ℝ) → E),
      IsCutSurface X (regionAt X x) C fC ∧ MapsTo fC C.space X ∧
        IsCutSurface X' (regionAt X' (f x)) C (f ∘ fC) ∧
        regionAt X' (f x) = f '' regionAt X x ∧ f x ∈ discPoints X' := by
  classical
  have hXp : IsCompactPolyhedron X := hX.1.2.1
  have hXp' : IsCompactPolyhedron X' := hX'.1.2.1
  have hreg := regionAt_map hXp hXp' hf hx
  obtain ⟨T, hT, rfl⟩ := hX.1.2.1
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx.1
  obtain ⟨t₀, ht₀, hst, h3⟩ :=
    (Canon.GluingSpines.isSpineComplex_of_isClosedPLSimplePolyhedron hT hX.1).exists_triangle s hs
  have hC := isCutSurface_sheetSurface hT hX.1 hx ht₀ h3
    (convexHull_mono (Finset.coe_subset.2 hst) hxs)
  have hCX : MapsTo _ _ T.space := fun y hy => map_mem_of_mem_space hC hy
  refine ⟨_, _, _, hC, hCX, ?_, hreg, ?_⟩
  · rw [hreg]
    exact hC.image (regionAt_subset.trans fun y hy => hy.1) hCX hXp hXp' hf
  · rw [discPoints_map hXp hXp' hf]
    exact mem_image_of_mem f hx

end HandleCalculus.LineField

end

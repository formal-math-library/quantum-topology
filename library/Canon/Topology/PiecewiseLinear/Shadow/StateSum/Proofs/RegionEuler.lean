/-
The Euler characteristic of a region, counted in the faces that it contains.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Descent
import Canon.Bridge.Proofs.ShadowStateSum.Value.RegionCount
import Canon.Lemmas.FurtherTheory.ShadowStateSum.Sphere
import Canon.Topology.PiecewiseLinear.Shadow.ModularStateSum

/-!
# The Euler characteristic of a region

The barycentre of a face lies in a region exactly when the open face does.  So the alternating
count of the faces whose barycentres lie in a region is the Euler characteristic of its cut-open
surface.

## Main results

* `FurtherTheory.eulerChar_surface_eq_regionEuler`
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
  HandleCalculus.LineField

namespace FurtherTheory

section Finite

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E}

omit [DecidableEq E] in
/-- The barycentre of a face lies in its open face. -/
theorem centroid_mem_openFace {s : Finset E} (hs : s.Nonempty) : s.centroid ℝ id ∈ openFace s := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  refine ⟨fun _ => (s.card : ℝ)⁻¹, fun _ _ => inv_pos.2 hc, by simp [hc.ne'], ?_⟩
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
  simp

variable [FiniteDimensional ℝ E]

/-- The barycentre of a face lies in a region exactly when the open face does. -/
theorem centroid_mem_region_iff (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space)
    (Y : Regions T.space) {s : Finset E} (hs : s ∈ T.faces) :
    s.centroid ℝ id ∈ Y.1 ↔ openFace s ⊆ Y.1 := by
  have hc := centroid_mem_openFace (T.nonempty_of_mem_faces hs)
  refine ⟨fun h => ?_, fun h => h hc⟩
  obtain ⟨region, hreg⟩ := exists_regionMap hT hX
  obtain ⟨t, ht, hst, h3⟩ := (isSpineComplex hT hX).exists_triangle s hs
  have hmem := fun {z} (hz : z ∈ openFace s) =>
    convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hz)
  obtain ⟨hns, hY⟩ := (Canon.ShadowRow.mem_region_iff_of_mem hT hX hreg ht h3 (hmem hc) Y).1 h
  refine (Canon.ShadowRow.openFace_subset_region_iff hT hX hreg hs Y).2
    ⟨fun z hz hz' => hns ?_, ⟨t, ht, h3⟩, hst, hY⟩
  rw [mem_singularSet_openFace_iff hT hs hc]
  exact (mem_singularSet_openFace_iff hT hs hz).1 hz'

/-- The cut-open surface of a region has the Euler characteristic of the region. -/
theorem eulerChar_surface_eq_of_finiteDimensional {W : SimplicialComplex ℝ E}
    {ω : W.Orientation 4} (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space)
    (Y : Regions T.space) (L : RegionLineField ω T.space Y.1) :
    L.surface.eulerChar = regionEuler T Y.1 := by
  classical
  let S : Finset (Finset E) := hT.toFinset.filter fun s => openFace s ⊆ Y.1
  have hS : ∀ s, s ∈ S ↔ s ∈ T.faces ∧ s.centroid ℝ id ∈ Y.1 := fun s => by
    simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact and_congr_right fun hs => (centroid_mem_region_iff hT hX Y hs).symm
  have hcard : ∀ s ∈ S, s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := fun s hs => by
    have hs := ((hS s).1 hs).1
    have := (T.nonempty_of_mem_faces hs).card_pos
    have := (isSpineComplex hT hX).card_le s hs
    omega
  have hn : ∀ n, {t : Finset E | t ∈ T.faces ∧ t.card = n ∧ openFace t ⊆ Y.1}.ncard =
      (S.filter fun s => s.card = n).card := fun n => by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext t
    simp only [S, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_filter, Set.Finite.mem_toFinset]
    tauto
  have h1 : {v : E | ({v} : Finset E) ∈ T.faces ∧ v ∈ Y.1}.ncard =
      (S.filter fun s => s.card = 1).card := by
    rw [← hn, ← Set.ncard_image_of_injective _ Finset.singleton_injective]
    congr 1
    ext t
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, ⟨hv, hY⟩, rfl⟩
      exact ⟨hv, Finset.card_singleton v, by rw [openFace_singleton]; simpa using hY⟩
    · rintro ⟨ht, h1, hY⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
      exact ⟨v, ⟨ht, by rw [openFace_singleton] at hY; simpa using hY⟩, rfl⟩
  rw [eulerChar_surface_eq_ncard hT hX Y L, hn, hn, h1, regionEuler,
    finsum_subtype_eq_finsum_cond (f := fun s : Finset E => (-1 : ℤ) ^ (s.card + 1))
      (fun s => s ∈ T.faces ∧ s.centroid ℝ id ∈ Y.1),
    finsum_cond_eq_sum_of_cond_iff (t := S) _ fun {s} _ => (hS s).symm]
  simp only [Finset.card_filter, Nat.cast_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain h | h | h := hcard s hs <;> simp [h]

end Finite

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- Regions carried by a linear map that is injective on the polyhedron keep their Euler
characteristic. -/
theorem regionEuler_image {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
    {T : SimplicialComplex ℝ E} {T₀ : SimplicialComplex ℝ F} {π : E →L[ℝ] F} {ι : F → E}
    (hT : T₀.faces = Finset.image π '' T.faces) (hι : LeftInvOn ι π T.space) {Y : Set E}
    (hY : Y ⊆ T.space) : regionEuler T₀ (π '' Y) = regionEuler T Y := by
  have hs : ∀ s ∈ T.faces, (s.image π).image ι = s := fun s hs => by
    rw [Finset.image_image]
    exact (Finset.image_congr fun x hx =>
      hι (T.convexHull_subset_space hs (subset_convexHull ℝ _ hx))).trans Finset.image_id
  have hcard : ∀ s ∈ T.faces, (s.image π).card = s.card := fun s h =>
    le_antisymm Finset.card_image_le (by
      conv_lhs => rw [← hs s h]
      exact Finset.card_image_le)
  have hc : ∀ s ∈ T.faces, (s.image π).centroid ℝ id = π (s.centroid ℝ id) := fun s h => by
    have hinj : Set.InjOn π s := hι.injOn.mono fun x hx =>
      T.convexHull_subset_space h (subset_convexHull ℝ _ hx)
    have key := fun {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (t : Finset V)
        (ht : t.Nonempty) => show t.centroid ℝ id = (t.card : ℝ)⁻¹ • ∑ y ∈ t, y by
      rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
        (t.sum_centroidWeights_eq_one_of_nonempty ℝ ht)]
      simp [Finset.smul_sum]
    have hne := T.nonempty_of_mem_faces h
    rw [key _ (hne.image _), key _ hne, hcard s h, Finset.sum_image hinj, map_smul, map_sum]
  have hmem : ∀ s ∈ T.faces, (s.image π).centroid ℝ id ∈ π '' Y ↔ s.centroid ℝ id ∈ Y :=
    fun s h => by
      rw [hc s h]
      exact ⟨fun ⟨y, hy, e⟩ => hι.injOn (hY hy) (centroid_mem_space h) e ▸ hy, mem_image_of_mem π⟩
  refine (finsum_eq_of_bijective
    (fun s : {s : Finset E // s ∈ T.faces ∧ s.centroid ℝ id ∈ Y} =>
      (⟨s.1.image π, hT ▸ mem_image_of_mem _ s.2.1, (hmem _ s.2.1).2 s.2.2⟩ :
        {s : Finset F // s ∈ T₀.faces ∧ s.centroid ℝ id ∈ π '' Y})) ⟨fun s t e => ?_, ?_⟩
    fun s => by rw [hcard _ s.2.1]).symm
  · have e := congrArg (Finset.image ι) (congrArg Subtype.val e)
    exact Subtype.ext ((hs _ s.2.1).symm.trans (e.trans (hs _ t.2.1)))
  · rintro ⟨s, hs₀, hsY⟩
    obtain ⟨s, h, rfl⟩ := hT.subset hs₀
    exact ⟨⟨s, h, (hmem s h).1 hsY⟩, rfl⟩

/-- **The Euler characteristic of a region**: that of any cut-open surface carrying a line field is
the alternating count of the faces in the region. -/
theorem eulerChar_surface_eq_regionEuler (W : SimplicialComplex ℝ E) (ω : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) {T : SimplicialComplex ℝ E}
    (hT : T.faces.Finite) (hX : IsFlatSimpleSubpolyhedron T.space W.space) (Y : Regions T.space)
    (L : RegionLineField ω T.space Y.1) : L.surface.eulerChar = regionEuler T Y.1 := by
  obtain ⟨V, _, _, π, W₀, ω₀, hfaces, hJ, -, hW₀, hω⟩ :=
    HandleCalculus.exists_finiteDimensional_model W ω hW
  obtain ⟨hXc, hXW⟩ := HandleCalculus.isCompact_and_subset hX
  have hJX : LeftInvOn V.subtypeL π T.space := fun x hx => hJ (hXW hx)
  let T₀ := T.imageOfInjOn π.toLinearMap hJX.injOn
  have hsp : T₀.space = π '' T.space := space_imageOfInjOn _ _ _
  obtain ⟨x, hx, hYx⟩ := Y.2
  have hsub : Y.1 ⊆ T.space := hYx ▸ fun y hy => (connectedComponentIn_subset _ _ hy).1
  obtain ⟨L₀, -, -, hsurf⟩ := HandleCalculus.exists_lineField_image hW.1 hfaces hJ hω hXc hXW hsub
    hsp.symm rfl L
  have hflat := HandleCalculus.isFlatSimpleSubpolyhedron_image hW.1 hfaces hJ hX
  have hY₀ : ∃ y ∈ discPoints T₀.space, π '' Y.1 = regionAt T₀.space y := by
    refine ⟨π x, ?_, ?_⟩
    · rw [hsp, HandleCalculus.discPoints_image hW.1 hfaces hJ hXc hXW]
      exact mem_image_of_mem π hx
    · rw [hsp, HandleCalculus.regionAt_image hW.1 hfaces hJ hXc hXW hx.1, hYx]
  rw [← congrArg (fun p : Σ d, SimplicialComplex ℝ (Fin d → ℝ) => p.2.eulerChar) hsurf]
  exact (eulerChar_surface_eq_of_finiteDimensional (finite_faces_imageOfInjOn _ _ _ hT)
    (hsp ▸ hflat.1) ⟨_, hY₀⟩ L₀).trans (regionEuler_image rfl hJX hsub)

end FurtherTheory

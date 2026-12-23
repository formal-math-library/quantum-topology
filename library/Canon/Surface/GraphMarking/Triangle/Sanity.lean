/-
Tests for triangles in the standard pair of pants.
-/
import Canon.Lemmas.FurtherTheory.PantsTriangle.Discs
import Canon.Lemmas.FurtherTheory.PantsTriangle.Segments
import Canon.Lemmas.FurtherTheory.PantsTriangle.Straight
import Canon.Lemmas.Surface.ContractibleCurveDisc
import Canon.Lemmas.Surface.EncirclingSeams
import Canon.Lemmas.Surface.PantsMarkingClasses
import Canon.Lemmas.Surface.PeripheralLoop
import Canon.FurtherNotions.SeamMoves.Witnesses.StraightSeams
import Canon.Surface.GraphMarking.Triangle

/-!
# Tests for triangles in the standard pair of pants

* Examples: the three segments between the marked points; a triangle with a hole inside, whose edges
  bound no disc and which is no image of the straight one under a map of the pair of pants that
  permutes the marked points.
* Non-examples: two sides of a triangle; the star with one leg to each boundary circle; the half
  twist of the straight triangle is not straight.
* Properties: the edges cut the open pair of pants into two open discs and lie on the frontier of
  both; in the open pair of pants all triangles are alike; the edges form a simple closed curve,
  which bounds a disc exactly when no hole lies inside; there are three, one between each two of the
  marked points, and none is distinguished; each is a simple arc and touches the boundary circles
  only in its ends; two of them meet in a marked point alone; the half twist carries triangles to
  triangles.
* Properties of the straight triangle: it is the only triangle with straight edges; the edges are
  the frontier of a convex set without holes; they bound a disc in the pair of pants; every triangle
  in the closed lower half becomes straight by an isotopy that fixes the boundary circles.
* The edges of triangles are the seams of a `Surface.Marking`.
-/

namespace FurtherTheory.TriangleSanity

open Metric Set Surface Surface.Planar

noncomputable section

variable {R : ℝ} {a : Finset ℂ} {G D : Set (Set ℂ)}

/-- The three marked points are different. -/
theorem points_ne : leftPoint ≠ rightPoint ∧ leftPoint ≠ outerPoint ∧ rightPoint ≠ outerPoint := by
  refine ⟨?_, ?_, ?_⟩ <;> intro e <;> have := congrArg Complex.re e <;>
    norm_num [leftPoint, rightPoint, outerPoint] at this

/-- An arc between marked points meets the boundary circles in its ends alone. -/
theorem arc_sdiff {A : Set ℂ} {p q : ℂ} (h : IsPantsArc A p q)
    (hp : p ∈ vertices 2 pantsHoles) (hq : q ∈ vertices 2 pantsHoles) :
    A \ openHoledDisc 2 pantsHoles = {p, q} := by
  have hv : ∀ {z}, z ∈ vertices 2 pantsHoles → z ∉ openHoledDisc 2 pantsHoles := fun hz h =>
    (PantsModel.vertices_subset hz).2 (PantsModel.inner_eq ▸ h)
  obtain ⟨γ, -, rfl, rfl, rfl, hi⟩ := h
  refine subset_antisymm ?_ (pair_subset ⟨mem_range_self 0, hv hp⟩ ⟨mem_range_self 1, hv hq⟩)
  rintro _ ⟨⟨t, rfl⟩, ht⟩
  by_contra h
  rw [mem_insert_iff, mem_singleton_iff, not_or] at h
  exact ht (hi t (fun e => h.1 (e ▸ rfl)) fun e => h.2 (e ▸ rfl))

/-- The marked points of the standard pair of pants. -/
theorem mem_vertices : leftPoint ∈ vertices 2 pantsHoles ∧ rightPoint ∈ vertices 2 pantsHoles ∧
    outerPoint ∈ vertices 2 pantsHoles := by
  simp [PantsModel.vertices_eq]

/-- Example. The three segments between the marked points form a triangle. -/
theorem isPantsTriangle_segments : IsPantsTriangle 2 pantsHoles {segment ℝ leftPoint rightPoint,
    segment ℝ leftPoint outerPoint, segment ℝ rightPoint outerPoint} ∅ :=
  ⟨rfl, rfl, rfl, isPantsSeams_standardSeams⟩

/-- Property. The straight triangle is the only triangle with straight edges. -/
theorem isStraightTriangle_iff_isPantsTriangle : IsStraightTriangle R a G D ↔
    IsPantsTriangle R a G D ∧ ∀ A ∈ G, ∃ p q : ℂ, A = segment ℝ p q :=
  FurtherTheory.isStraightTriangle_iff_isPantsTriangle

/-- Example. A hole may lie inside a triangle: some triangle is the image of the straight one under
no continuous map of the pair of pants into itself which permutes the marked points. -/
theorem exists_ne_image : ∃ G, IsPantsTriangle 2 pantsHoles G ∅ ∧ ∀ f : ℂ → ℂ,
    ContinuousOn f (holedDisc 2 pantsHoles) →
    MapsTo f (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles) →
    BijOn f (vertices 2 pantsHoles) (vertices 2 pantsHoles) →
      ∀ T, IsStraightTriangle 2 pantsHoles T ∅ → (fun A => f '' A) '' T ≠ G := by
  refine ⟨encirclingSeams, ⟨rfl, rfl, rfl, isPantsSeams_encirclingSeams⟩, ?_⟩
  intro f hf hm hv T hT h
  obtain ⟨-, -, -, rfl⟩ := hT
  have hK := PantsModel.carrier_eq
  refine PantsModel.image_standardSeams_ne_encirclingSeams (χ := PantsModel.lift ∘ f)
    ((PantsModel.continuousOn_lift.mono hK.ge).comp hf hm)
    (fun z hz w hw e => hv.injOn hz hw (PantsModel.injOn_lift
      (PantsModel.vertices_subset (hv.mapsTo hz)).1
        (PantsModel.vertices_subset (hv.mapsTo hw)).1 e))
    (fun z hz => ?_) ?_
  · show ((PantsModel.lift (f z) : PantsModel.Pants) : ℂ) ∈ vertices 2 pantsHoles
    rw [PantsModel.val_lift (PantsModel.vertices_subset (hv.mapsTo hz)).1]
    exact hv.mapsTo hz
  · rw [← h, image_image]
    exact image_congr fun A _ => image_comp _ f A

/-- Property. A triangle has three edges, and none is distinguished. -/
theorem ncard_edges (h : IsPantsTriangle R a G D) : G.ncard = 3 ∧ D = ∅ := by
  obtain ⟨-, -, rfl, A, B, C, hA, hB, hC, -, -, -, rfl⟩ := h
  obtain ⟨hl, hr, ho⟩ := mem_vertices
  obtain ⟨hlr, hlo, hro⟩ := points_ne
  have h1 := arc_sdiff hA hl hr
  have h2 := arc_sdiff hB hl ho
  have h3 := arc_sdiff hC hr ho
  refine ⟨ncard_eq_three.2 ⟨A, B, C, ?_, ?_, ?_, rfl⟩, rfl⟩ <;> rintro rfl
  · have : rightPoint ∈ ({leftPoint, outerPoint} : Set ℂ) := (h1.symm.trans h2) ▸ Or.inr rfl
    exact this.elim hlr.symm hro
  · have : leftPoint ∈ ({rightPoint, outerPoint} : Set ℂ) := (h1.symm.trans h3) ▸ Or.inl rfl
    exact this.elim hlr hlo
  · have : leftPoint ∈ ({rightPoint, outerPoint} : Set ℂ) := (h2.symm.trans h3) ▸ Or.inl rfl
    exact this.elim hlr hlo

/-- Property. The edges of a triangle lie in the pair of pants, and each two marked points are the
points on the boundary circles of exactly one edge. -/
theorem existsUnique_edge (h : IsPantsTriangle R a G D) : (∀ A ∈ G, A ⊆ holedDisc R a) ∧
    ∀ p ∈ vertices R a, ∀ q ∈ vertices R a, p ≠ q →
      ∃! A, A ∈ G ∧ A \ openHoledDisc R a = {p, q} := by
  have hT := h.2.2.2
  obtain ⟨rfl, rfl, -, A, B, C, hA, hB, hC, -, -, -, rfl⟩ := h
  refine ⟨fun A hA => PantsModel.carrier_eq ▸ (PantsModel.seams_subset hT hA).1, ?_⟩
  obtain ⟨hl, hr, ho⟩ := mem_vertices
  obtain ⟨hlr, hlo, hro⟩ := points_ne
  have h1 := arc_sdiff hA hl hr
  have h2 := arc_sdiff hB hl ho
  have h3 := arc_sdiff hC hr ho
  have n1 : ({leftPoint, rightPoint} : Set ℂ) ≠ {leftPoint, outerPoint} := fun e =>
    (e ▸ Or.inr rfl : rightPoint ∈ ({leftPoint, outerPoint} : Set ℂ)).elim hlr.symm hro
  have n2 : ({leftPoint, rightPoint} : Set ℂ) ≠ {rightPoint, outerPoint} := fun e =>
    (e ▸ Or.inl rfl : leftPoint ∈ ({rightPoint, outerPoint} : Set ℂ)).elim hlr hlo
  have n3 : ({leftPoint, outerPoint} : Set ℂ) ≠ {rightPoint, outerPoint} := fun e =>
    (e ▸ Or.inl rfl : leftPoint ∈ ({rightPoint, outerPoint} : Set ℂ)).elim hlr hlo
  have key : ∀ {p q : ℂ}, (∃! X, X ∈ ({A, B, C} : Set (Set ℂ)) ∧
      X \ openHoledDisc 2 pantsHoles = {p, q}) → ∃! X, X ∈ ({A, B, C} : Set (Set ℂ)) ∧
      X \ openHoledDisc 2 pantsHoles = {q, p} := fun {p q} h => by rwa [pair_comm q p]
  have e1 : ∃! X, X ∈ ({A, B, C} : Set (Set ℂ)) ∧
      X \ openHoledDisc 2 pantsHoles = {leftPoint, rightPoint} := by
    refine ⟨A, ⟨by simp, h1⟩, ?_⟩
    rintro X ⟨rfl | rfl | rfl, hX⟩
    exacts [rfl, absurd (hX.symm.trans h2) n1, absurd (hX.symm.trans h3) n2]
  have e2 : ∃! X, X ∈ ({A, B, C} : Set (Set ℂ)) ∧
      X \ openHoledDisc 2 pantsHoles = {leftPoint, outerPoint} := by
    refine ⟨B, ⟨by simp, h2⟩, ?_⟩
    rintro X ⟨rfl | rfl | rfl, hX⟩
    exacts [absurd (h1.symm.trans hX) n1, rfl, absurd (hX.symm.trans h3) n3]
  have e3 : ∃! X, X ∈ ({A, B, C} : Set (Set ℂ)) ∧
      X \ openHoledDisc 2 pantsHoles = {rightPoint, outerPoint} := by
    refine ⟨C, ⟨by simp, h3⟩, ?_⟩
    rintro X ⟨rfl | rfl | rfl, hX⟩
    exacts [absurd (h1.symm.trans hX) n2, absurd (h2.symm.trans hX) n3, rfl]
  rw [PantsModel.vertices_eq]
  rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) hne
  exacts [absurd rfl hne, key e2, key e3, e2, absurd rfl hne, e1, e3, key e1, absurd rfl hne]

/-- Property. The edges of a triangle are simple arcs. -/
theorem nonempty_homeomorph_edge (h : IsPantsTriangle R a G D) {A : Set ℂ} (hA : A ∈ G) :
    Nonempty (A ≃ₜ unitInterval) := by
  obtain ⟨-, -, -, X, Y, Z, ⟨γ, hγ, hX, -⟩, ⟨δ, hδ, hY, -⟩, ⟨ε, hε, hZ, -⟩, -, -, -, rfl⟩ := h
  rcases hA with rfl | rfl | rfl
  exacts [⟨(Homeomorph.setCongr hX.symm).trans hγ.toHomeomorph.symm⟩,
    ⟨(Homeomorph.setCongr hY.symm).trans hδ.toHomeomorph.symm⟩,
    ⟨(Homeomorph.setCongr hZ.symm).trans hε.toHomeomorph.symm⟩]

/-- Property. The edges of the straight triangle are the frontier of a convex set without holes. -/
theorem exists_convex (h : IsStraightTriangle R a G D) :
    ∃ K ⊆ holedDisc R a, Convex ℝ K ∧ IsCompact K ∧ frontier K = ⋃₀ G := by
  obtain ⟨rfl, rfl, -, rfl⟩ := h
  exact PantsTriangle.exists_convex

/-- The edges of a triangle are the seams of a pair of pants of a `Surface.Marking`. -/
theorem isPantsTriangle_iff_isPantsSeams : IsPantsTriangle 2 pantsHoles G ∅ ↔ IsPantsSeams G := by
  simp [IsPantsTriangle, IsPantsSeams]

/-- Property. Two edges of a triangle meet in one point, and this is a marked point. -/
theorem exists_inter_eq (h : IsPantsTriangle R a G D) {A B : Set ℂ} (hA : A ∈ G) (hB : B ∈ G)
    (hne : A ≠ B) : ∃ p ∈ vertices R a, A ∩ B = {p} := by
  obtain ⟨rfl, rfl, -, X, Y, Z, -, -, -, h1, h2, h3, rfl⟩ := h
  obtain ⟨hl, hr, ho⟩ := mem_vertices
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
  exacts [absurd rfl hne, ⟨_, hl, h1⟩, ⟨_, hr, h2⟩, ⟨_, hl, inter_comm _ _ ▸ h1⟩, absurd rfl hne,
    ⟨_, ho, h3⟩, ⟨_, hr, inter_comm _ _ ▸ h2⟩, ⟨_, ho, inter_comm _ _ ▸ h3⟩, absurd rfl hne]

/-- The union of three sets. -/
theorem sUnion_edges (A B C : Set ℂ) : ⋃₀ {A, B, C} = A ∪ B ∪ C := by
  simp [union_assoc]

/-- Property. The edges of a triangle form a simple closed curve. -/
theorem nonempty_homeomorph_circle (h : IsPantsTriangle R a G D) : Nonempty (⋃₀ G ≃ₜ Circle) := by
  obtain ⟨-, -, -, A, B, C, hA, hB, hC, hAB, hAC, hBC, rfl⟩ := h
  obtain ⟨γ, hγ, hi, hr⟩ := PantsTriangle.isJordanCurve hA hB hC hAB hAC hBC
  rw [← sUnion_edges] at hr
  exact ⟨(Homeomorph.setCongr hr.symm).trans
    (hγ.isClosedEmbedding hi).isEmbedding.toHomeomorph.symm⟩

/-- The edges of a triangle lie in the pair of pants. -/
theorem sUnion_subset_holedDisc (h : IsPantsTriangle R a G D) : ⋃₀ G ⊆ holedDisc R a :=
  sUnion_subset (existsUnique_edge h).1

/-- Property. The edges of a triangle bound a disc in the pair of pants exactly when no hole lies
inside them. -/
theorem boundsDisk_iff (h : IsPantsTriangle R a G D) :
    BoundsDisk ((↑) ⁻¹' ⋃₀ G : Set (holedDisc R a)) ↔ ∀ z ∈ a, z ∉ Jordan.inside (⋃₀ G) := by
  have hsub := sUnion_subset_holedDisc h
  have hval : (Subtype.val '' ((↑) ⁻¹' ⋃₀ G : Set (holedDisc R a))) = ⋃₀ G := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
  constructor
  · intro hb z hz hzi
    -- the disc, as a subset of the plane
    obtain ⟨f, hf, hfJ, hfW⟩ := boundsDisk_subtype_iff.1 hb
    rw [hval] at hfJ
    classical
    let γ : ℂ → ℂ := fun w => if h : w ∈ closedBall (0 : ℂ) 1 then f ⟨w, h⟩ else 0
    have hγ : ∀ w : closedBall (0 : ℂ) 1, γ w = f w := fun w => dif_pos w.2
    have hc : ContinuousOn γ (closedBall 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (funext hγ : (closedBall (0 : ℂ) 1).domRestrict γ = f) ▸ hf.continuous
    have hi : InjOn γ (closedBall 0 1) := fun v hv w hw e =>
      congrArg Subtype.val (hf.injective ((hγ ⟨v, hv⟩).symm.trans (e.trans (hγ ⟨w, hw⟩))))
    have himg : γ '' sphere 0 1 = ⋃₀ G := by
      rw [← hfJ]
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, sphere_subset_closedBall hv⟩, mem_sphere_zero_iff_norm.1 hv, (hγ _).symm⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, mem_sphere_zero_iff_norm.2 hv, hγ v⟩
    rw [← himg, Jordan.inside_image_sphere hc hi] at hzi
    obtain ⟨v, hv, rfl⟩ := hzi
    have := hfW (mem_range_self ⟨v, ball_subset_closedBall hv⟩)
    rw [← hγ] at this
    exact this.2 (mem_biUnion hz (mem_ball_self one_half_pos))
  · intro hz
    obtain ⟨γ, hγ, hi, hr⟩ : Jordan.IsJordanCurve (⋃₀ G) := by
      obtain ⟨-, -, -, A, B, C, hA, hB, hC, hAB, hAC, hBC, rfl⟩ := h
      exact sUnion_edges A B C ▸ PantsTriangle.isJordanCurve hA hB hC hAB hAC hBC
    have hm : ∀ x, γ x ∈ holedDisc R a := fun x => hsub (hr ▸ mem_range_self x)
    have hC : IsSimpleClosedCurve ((↑) ⁻¹' ⋃₀ G : Set (holedDisc R a)) :=
      ⟨_, (hγ.isClosedEmbedding hi).isEmbedding.codRestrict _ hm, by rw [range_codRestrict, hr]⟩
    refine hC.boundsDisk_of_cell_subset Topology.IsEmbedding.subtypeVal ?_
    rw [Subtype.range_coe, hval]
    rintro w (hw | hw)
    · refine ⟨?_, ?_⟩
      · by_contra hw'
        exact (Jordan.disjoint_inside_outside _).le_bot
          ⟨hw, Jordan.compl_closedBall_subset_outside (hsub.trans sdiff_subset) hw'⟩
      · simp only [mem_iUnion, not_exists]
        intro z hza hwz
        have hB : ball z (1 / 2) ⊆ (⋃₀ G)ᶜ := fun v hv hvG =>
          (hsub hvG).2 (mem_biUnion hza hv)
        exact hz z hza (Jordan.connectedComponentIn_subset_inside hw
          ((convex_ball z _).isPreconnected.subset_connectedComponentIn hwz hB
            (mem_ball_self one_half_pos)))
    · exact hsub hw

/-- Property. The edges of the straight triangle bound a disc in the pair of pants. -/
theorem boundsDisk_of_isStraightTriangle (h : IsStraightTriangle R a G D) :
    BoundsDisk ((↑) ⁻¹' ⋃₀ G : Set (holedDisc R a)) := by
  refine (boundsDisk_iff h.isPantsTriangle).2 fun z hz hi => ?_
  obtain ⟨rfl, rfl, -, rfl⟩ := h
  -- the points above the edges form a half plane
  have hl : ∀ w ∈ ({leftPoint, rightPoint, outerPoint} : Set ℂ), w.im ≤ -1 / 2 := by
    rintro w (rfl | rfl | rfl) <;> norm_num [leftPoint, rightPoint, outerPoint]
  have hsub : {w : ℂ | -1 / 2 < w.im} ⊆ (⋃₀ standardSeams)ᶜ := by
    rintro w hw ⟨_, rfl | rfl | rfl, hwA⟩ <;>
      exact (show -1 / 2 < w.im from hw).not_ge (show w.im ≤ -1 / 2 from
        (convex_halfSpace_im_le _).segment_subset (hl _ (by simp)) (hl _ (by simp)) hwA)
  have hz0 : -1 / 2 < z.im := by
    rcases (by simpa [pantsHoles] using hz : z = -1 ∨ z = 1) with rfl | rfl <;> norm_num
  obtain ⟨C, hC⟩ := (hi.2.subset ((convex_halfSpace_im_gt
    (-1 / 2 : ℝ)).isPreconnected.subset_connectedComponentIn hz0 hsub)).exists_norm_le
  have := hC (((|C| + 1 : ℝ) : ℂ) * Complex.I) (by
    simp only [mem_ofPred_eq, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    linarith [abs_nonneg C])
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at this
  linarith [le_abs_self C]

section Lower

open BordismPresentation.SeamOrientation FurtherNotions.LegoGraph

/-- Property. The straight triangle stands for the seams in the lower half, which are unique up to
isotopy: an isotopy which fixes the boundary circles makes every triangle whose edges lie in the
closed lower half plane straight. -/
theorem exists_isotopy_isStraightTriangle (h : IsPantsTriangle R a G D)
    (hl : ∀ A ∈ G, ∀ z ∈ A, z.im ≤ 0) : ∃ f : ℂ ≃ₜ ℂ,
      Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc R a)ᶜ) f 1 ∧
        IsStraightTriangle R a ((fun A => f '' A) '' G) D := by
  obtain ⟨rfl, rfl, rfl, A, B, C, hA, hB, hC, hAB, hAC, hBC, rfl⟩ := h
  obtain ⟨T, hT, hTl⟩ := FurtherNotions.SeamMoves.exists_lowering
  have hTf : ∀ z ∉ openHoledDisc 2 pantsHoles, T z = z := hT.mem_left
  have hTo : ∀ z ∈ openHoledDisc 2 pantsHoles, T z ∈ openHoledDisc 2 pantsHoles := fun z hz => by
    by_contra h
    exact h ((T.injective (hTf _ h)).symm ▸ hz)
  have hc : ∀ k, T (corner k) = corner k := fun k => hTf _ fun h => (PantsModel.vertices_subset
    (BordismPresentation.PantsParity.range_corner ▸ mem_range_self k)).2 (PantsModel.inner_eq ▸ h)
  -- the edges, pushed into the open lower half
  have key : ∀ {X : Set ℂ} {i j : Fin 3}, IsPantsArc X (corner i) (corner j) →
      (∀ z ∈ X, z.im ≤ 0) → Jordan.IsArc (T '' X) (corner i) (corner j) ∧
        T '' X ⊆ lowerPants ∪ {corner i, corner j} := fun {X i j} hX hXl => by
    have h := (PantsTriangle.isArc_of_isPantsArc hX).image T.continuous.continuousOn
      T.injective.injOn
    rw [hc, hc] at h
    refine ⟨h, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    by_cases hi : z = corner i
    · exact Or.inr (Or.inl (hi ▸ hc i))
    by_cases hj : z = corner j
    · exact Or.inr (Or.inr (hj ▸ hc j))
    have hz' := PantsTriangle.mem_of_isPantsArc hX hz hi hj
    exact Or.inl ⟨hTo _ hz', hTl _ hz' (hXl _ hz)⟩
  obtain ⟨a1, a2⟩ := key (i := 0) (j := 2) hA (hl A (by simp))
  obtain ⟨b1, b2⟩ := key (i := 0) (j := 1) hB (hl B (by simp))
  obtain ⟨c1, c2⟩ := key (i := 2) (j := 1) hC (hl C (by simp))
  have i1 : T '' A ∩ T '' B = {corner 0} := by
    rw [← image_inter T.injective, hAB, image_singleton]
    exact congrArg _ (hc 0)
  have i2 : T '' A ∩ T '' C = {corner 2} := by
    rw [← image_inter T.injective, hAC, image_singleton]
    exact congrArg _ (hc 2)
  have i3 : T '' B ∩ T '' C = {corner 1} := by
    rw [← image_inter T.injective, hBC, image_singleton]
    exact congrArg _ (hc 1)
  have htri : IsTriangle ![T '' C, T '' A, T '' B] := by
    refine ⟨fun {i j k} hij hjk hki => ?_, fun {i j k} hij hjk hki => ?_,
      fun {i j k} hij hjk hki => ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> first
        | exact absurd rfl hij
        | exact absurd rfl hjk
        | exact absurd rfl hki
        | exact a1
        | exact b1
        | exact c1
        | exact a1.symm
        | exact b1.symm
        | exact c1.symm
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> first
        | exact absurd rfl hij
        | exact absurd rfl hjk
        | exact absurd rfl hki
        | exact a2
        | exact b2
        | exact c2
        | exact pair_comm (corner _) (corner _) ▸ a2
        | exact pair_comm (corner _) (corner _) ▸ b2
        | exact pair_comm (corner _) (corner _) ▸ c2
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> first
        | exact absurd rfl hij
        | exact absurd rfl hjk
        | exact absurd rfl hki
        | exact i1
        | exact i2
        | exact i3
        | exact (inter_comm _ _).trans i1
        | exact (inter_comm _ _).trans i2
        | exact (inter_comm _ _).trans i3
  obtain ⟨u, hu, hu'⟩ := exists_homeomorph_triangle htri isTriangle_edge
  refine ⟨u * T, (isotopicThrough_of_forall_notMem hu).mul_one hT, rfl, rfl, rfl, ?_⟩
  have hA' : (u * T) '' A = segment ℝ leftPoint rightPoint := by
    rw [← (segment_symm ℝ rightPoint leftPoint)]
    exact (image_comp u T A).trans (hu' 1)
  have hB' : (u * T) '' B = segment ℝ leftPoint outerPoint := (image_comp u T B).trans (hu' 2)
  have hC' : (u * T) '' C = segment ℝ rightPoint outerPoint := by
    rw [← (segment_symm ℝ outerPoint rightPoint)]
    exact (image_comp u T C).trans (hu' 0)
  rw [image_insert_eq, image_insert_eq, image_singleton, hA', hB', hC']

end Lower

/-- The left hole lies inside the triangle with an edge around both holes. -/
theorem neg_one_mem_inside : (-1 : ℂ) ∈ Jordan.inside (⋃₀ encirclingSeams) := by
  have hsub : ⋃₀ encirclingSeams ⊆ holedDisc 2 pantsHoles := sUnion_subset fun A hA =>
    PantsModel.carrier_eq ▸ (PantsModel.seams_subset isPantsSeams_encirclingSeams hA).1
  have hK : IsCompact (⋃₀ encirclingSeams) := by
    refine ((finite_singleton _).insert _ |>.insert _).isCompact_sUnion ?_
    rintro _ (rfl | rfl | rfl)
    · exact segment_eq_image_lineMap ℝ leftPoint rightPoint ▸
        isCompact_Icc.image AffineMap.lineMap_continuous
    · exact segment_eq_image_lineMap ℝ leftPoint outerPoint ▸
        isCompact_Icc.image AffineMap.lineMap_continuous
    · exact isCompact_Icc.image continuous_encirclingPath
  have h1 : (-1 : ℂ) ∉ ⋃₀ encirclingSeams := fun h =>
    (hsub h).2 (mem_biUnion (by simp [pantsHoles]) (mem_ball_self one_half_pos))
  refine (Jordan.mem_inside_or_mem_outside h1).resolve_right fun ho => ?_
  -- a logarithm along the loop
  have h3 : (-3 : ℂ) ∈ connectedComponentIn (⋃₀ encirclingSeams)ᶜ (-1) := by
    rw [← Jordan.outside_eq_connectedComponentIn hK ho]
    refine Jordan.compl_closedBall_subset_outside (hsub.trans sdiff_subset) ?_
    norm_num
  have hpos : ∀ z ∈ ⋃₀ encirclingSeams, z - -3 ∈ Complex.slitPlane := fun z hz => Or.inl (by
    have := (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 (hsub hz).1)
    have := neg_le_of_abs_le this
    simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofNat]
    linarith)
  obtain ⟨φ, hφ, he⟩ : ContinuousLog.HasLogOn (fun z => z + 1) (⋃₀ encirclingSeams) :=
    ((Jordan.hasLogOn_div_of_mem_connectedComponentIn hK.isClosed h3).mul
      ⟨fun z => Complex.log (z - -3), (continuousOn_id.sub continuousOn_const).clog hpos,
        fun z hz => (Complex.exp_log (Complex.slitPlane_ne_zero (hpos z hz))).symm⟩).congr
      fun z hz => by
        rw [div_mul_cancel₀ _ (Complex.slitPlane_ne_zero (hpos z hz)), sub_neg_eq_add]
  -- it agrees with one branch on the two segments
  have him : ∀ z ∈ segment ℝ leftPoint rightPoint ∪ segment ℝ leftPoint outerPoint,
      z + 1 ∈ Complex.slitPlane := fun z hz => Or.inr (by
    have hl : leftPoint ∈ {z : ℂ | z.im ≤ -1 / 2} := by norm_num [leftPoint]
    have hc := convex_halfSpace_im_le (-1 / 2 : ℝ)
    have : z.im ≤ -1 / 2 := hz.elim
      (fun h => hc.segment_subset hl (by norm_num [rightPoint]) h)
      fun h => hc.segment_subset hl (by norm_num [outerPoint]) h
    simp only [Complex.add_im, Complex.one_im, add_zero]
    linarith)
  have hsub1 : segment ℝ leftPoint rightPoint ∪ segment ℝ leftPoint outerPoint ⊆
      ⋃₀ encirclingSeams := union_subset (subset_sUnion_of_mem (Or.inl rfl))
    (subset_sUnion_of_mem (Or.inr (Or.inl rfl)))
  obtain ⟨m, hm⟩ := ContinuousLog.exists_int_of_exp_eq
    ((convex_segment leftPoint rightPoint).isPreconnected.union leftPoint (left_mem_segment ℝ _ _)
      (left_mem_segment ℝ _ _) (convex_segment leftPoint outerPoint).isPreconnected)
    (hφ.mono hsub1) ((continuousOn_id.add continuousOn_const).clog him)
    (fun z hz => (he z (hsub1 hz)).symm.trans
      (Complex.exp_log (Complex.slitPlane_ne_zero (him z hz))).symm)
    (Or.inl (left_mem_segment ℝ _ _))
  -- and with another one on the arc
  have hc0 : (-1 - Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have hsub2 : encirclingArc ⊆ ⋃₀ encirclingSeams :=
    subset_sUnion_of_mem (by simp [encirclingSeams])
  obtain ⟨n, hn⟩ := ContinuousLog.exists_int_of_exp_eq
    (isPreconnected_Icc.image _ continuous_encirclingPath.continuousOn)
    (hφ.mono hsub2) (ψ := fun z => Complex.log ((-1 - Complex.I) * (z + 1)) -
      Complex.log (-1 - Complex.I))
    (((continuousOn_const.mul (continuousOn_id.add continuousOn_const)).clog
      fun z hz => mul_mem_slitPlane hz).sub continuousOn_const)
    (fun z hz => (he z (hsub2 hz)).symm.trans (by
      rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (mul_mem_slitPlane hz)),
        Complex.exp_log hc0, mul_div_cancel_left₀ _ hc0]))
    rightPoint_mem_encirclingArc
  have e1 := (hm _ (Or.inl (right_mem_segment ℝ _ _))).symm.trans
    (hn _ rightPoint_mem_encirclingArc)
  have e2 := (hm _ (Or.inr (right_mem_segment ℝ _ _))).symm.trans
    (hn _ outerPoint_mem_encirclingArc)
  have e3 := congrArg Complex.im (congrArg₂ (· - ·) e1 e2)
  have a1 : -(Real.pi / 2) ≤ (rightPoint + 1).arg :=
    Complex.neg_pi_div_two_le_arg_iff.2 (Or.inl (by simp [rightPoint]))
  have a2 : (outerPoint + 1).arg < 0 := Complex.arg_neg_iff.2 (by simp [outerPoint])
  have a3 : ((-1 - Complex.I) * (rightPoint + 1)).arg < -(Real.pi / 2) :=
    not_le.1 fun h => by
      have := Complex.neg_pi_div_two_le_arg_iff.1 h
      simp [rightPoint] at this
      norm_num at this
  have a4 : Real.pi / 2 < ((-1 - Complex.I) * (outerPoint + 1)).arg :=
    not_le.1 fun h => by
      have := Complex.arg_le_pi_div_two_iff.1 h
      simp [outerPoint] at this
      norm_num at this
  simp [Complex.log_im] at e3
  linarith [Real.pi_pos]

/-- Example. The edges of some triangle do not bound a disc in the pair of pants. -/
theorem exists_not_boundsDisk : ∃ G, IsPantsTriangle 2 pantsHoles G ∅ ∧
    ¬ BoundsDisk ((↑) ⁻¹' ⋃₀ G : Set (holedDisc 2 pantsHoles)) :=
  ⟨encirclingSeams, ⟨rfl, rfl, rfl, isPantsSeams_encirclingSeams⟩, fun h =>
    (boundsDisk_iff ⟨rfl, rfl, rfl, isPantsSeams_encirclingSeams⟩).1 h (-1) (by simp [pantsHoles])
      neg_one_mem_inside⟩

/-- Property. The edges of a triangle cut the open pair of pants into two open discs, and each edge
lies on the frontier of both. -/
theorem exists_discs (h : IsPantsTriangle R a G D) : ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧
    Disjoint U V ∧ U ∪ V = openHoledDisc R a \ ⋃₀ G ∧ Nonempty (U ≃ₜ ball (0 : ℂ) 1) ∧
      Nonempty (V ≃ₜ ball (0 : ℂ) 1) ∧ ∀ A ∈ G, A ⊆ frontier U ∩ frontier V := by
  obtain ⟨rfl, rfl, -, A, B, C, hA, hB, hC, hAB, hAC, hBC, rfl⟩ := h
  obtain ⟨U, V, hU, hV, hUV, h, hU', hV', hf⟩ :=
    PantsTriangle.exists_discs hA hB hC hAB hAC hBC
  rw [← sUnion_edges] at h hf
  exact ⟨U, V, hU, hV, hUV, h, hU', hV', fun A hA => (subset_sUnion_of_mem hA).trans hf⟩

/-- Property. In the open pair of pants there is one triangle up to homeomorphism. -/
theorem exists_homeomorph {G' D' : Set (Set ℂ)} (h : IsPantsTriangle R a G D)
    (h' : IsPantsTriangle R a G' D') : ∃ f : openHoledDisc R a ≃ₜ openHoledDisc R a,
      (fun A => f '' (Subtype.val ⁻¹' A)) '' G = (fun A => Subtype.val ⁻¹' A) '' G' := by
  obtain ⟨rfl, rfl, -, A, B, C, hA, hB, hC, hAB, hAC, hBC, rfl⟩ := h
  obtain ⟨-, -, -, A', B', C', hA', hB', hC', hAB', hAC', hBC', rfl⟩ := h'
  obtain ⟨f, h1, h2, h3⟩ := PantsTriangle.exists_homeomorph hA hB hC hAB hAC hBC hA' hB' hC' hAB'
    hAC' hBC'
  exact ⟨f, by simp only [image_insert_eq, image_singleton, h1, h2, h3]⟩

/-- Non-example. Two sides of a triangle are no triangle. -/
theorem not_isPantsTriangle_pair (A B : Set ℂ) : ¬ IsPantsTriangle R a {A, B} D := fun h => by
  have := (ncard_edges h).1 ▸ ncard_insert_le A {B}
  simp at this

/-- Non-example. The star with one leg from `-i` to each marked point is no triangle. -/
theorem not_isPantsTriangle_star :
    ¬ IsPantsTriangle R a (segment ℝ (-Complex.I) '' vertices R a) D := by
  intro h
  obtain ⟨rfl, rfl, -⟩ := id h
  obtain ⟨hl, hr, -⟩ := mem_vertices
  obtain ⟨_, ⟨⟨v, hv, rfl⟩, h⟩, -⟩ := (existsUnique_edge h).2 _ hl _ hr points_ne.1
  have key : ∀ {z}, z ∈ segment ℝ (-Complex.I) v → ∃ t : ℝ, 0 ≤ t ∧ z.re = t * v.re := by
    intro z hz
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, ⟨ht, -⟩, rfl⟩ := hz
    exact ⟨t, ht, by simp [AffineMap.lineMap_apply_module]⟩
  obtain ⟨s, hs, hs'⟩ := key (h.ge (Or.inl rfl)).1
  obtain ⟨t, ht, ht'⟩ := key (h.ge (Or.inr rfl)).1
  simp [leftPoint] at hs'
  simp [rightPoint] at ht'
  rcases le_total 0 v.re with h0 | h0
  · linarith [mul_nonneg hs h0]
  · linarith [mul_nonpos_of_nonneg_of_nonpos ht h0]

/-- Property. The half twist carries triangles to triangles. -/
theorem isPantsTriangle_halfTwist (h : IsPantsTriangle R a G D) :
    IsPantsTriangle R a ((fun A => halfTwist '' A) '' G) D :=
  ⟨h.1, h.2.1, h.2.2.1, IsPantsSeams.halfTwist h.2.2.2⟩

/-- Non-example. The half twist of the straight triangle is not straight. -/
theorem not_isStraightTriangle_halfTwist {D' : Set (Set ℂ)} (h : IsStraightTriangle R a G D) :
    ¬ IsStraightTriangle R a ((fun A => halfTwist '' A) '' G) D' := by
  obtain ⟨-, -, -, rfl⟩ := h
  rintro ⟨-, -, -, h⟩
  have := PantsModel.twistedSeams_ne_image (one_mem _)
  rw [standardSeams, h] at this
  exact this (by simp [Homeomorph.one_def])

end

end FurtherTheory.TriangleSanity

/-
Tests for boundary compression of a surface.
-/
import Canon.Lemmas.Links2.HalfCylinder
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Published2.BoundaryCompression
import Canon.Published2.ThreeManifold.BoundaryInjective

/-!
# Tests for boundary compression

* Example: the half cylinder `y₀² + y₁² = 1` of the half-space, an infinite strip; boundary
  compression turns it into two half cylinders, each closed by a half disc.
* Non-example: if the half cylinder is closed by a half disc on one side, then it is a disc, and its
  arcs are not essential.
* Links: a surface is boundary π₁-injective exactly when its essential arcs do not slide into the
  boundary of the 3-manifold; a surface with a boundary compression disc is not
  boundary-incompressible.
* Properties: boundary compression changes nothing outside the thickened half disc, and the new
  surface does not meet the half disc.
-/

namespace Published2.BoundaryCompressionSanity

open BoundaryCompression HalfCylinder Set Topology

/-! ### The half cylinder -/

/-- The half circle is an essential arc of the half cylinder: its ends lie on different boundary
lines. -/
theorem isEssentialArc_halfCircle :
    IsEssentialArc (Subtype.val ⁻¹' TopManifold.boundary 3 (EuclideanHalfSpace 3)) halfCircle := by
  refine ⟨(mem_boundary_halfSpace _).2 rfl, (mem_boundary_halfSpace _).2 rfl, ?_⟩
  rintro ⟨β, hβ, -⟩
  obtain ⟨t, ht⟩ : (0 : ℝ) ∈ range fun t => (β t : EuclideanHalfSpace 3).1 1 :=
    mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨1, by rw [β.target]; norm_num [point]⟩
      ⟨0, by rw [β.source]; norm_num [point]⟩
  have h0 := (mem_boundary_halfSpace _).1 (hβ t)
  have h1 : (β t : EuclideanHalfSpace 3).1 0 ^ 2 + (β t : EuclideanHalfSpace 3).1 1 ^ 2 = 1 :=
    (β t).2
  simp only at ht
  rw [h0, ht] at h1
  norm_num at h1

/-- Example. The half disc is a boundary compression disc for the half cylinder. -/
theorem isCompressionDisc_halfCylinder :
    IsCompressionDisc halfCylinder (OpenPartialHomeomorph.refl (EuclideanHalfSpace 3)) where
  prod_subset := subset_univ _
  mem_iff _ _ := Iff.rfl
  essential := by
    refine ⟨_, _, halfCircle, fun s t h => Subtype.ext ?_, ?_, isEssentialArc_halfCircle⟩
    · have h1 : 1 - 2 * (s : ℝ) = 1 - 2 * t := congrArg (fun x : halfCylinder => x.1.1 1) h
      linarith
    · ext y
      rw [show ((OpenPartialHomeomorph.refl (EuclideanHalfSpace 3)).symm : _ → _) = id from rfl,
        image_id]
      simp only [mem_image, mem_range, exists_exists_eq_and, mem_ofPred_eq]
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨(halfCircle t).2, rfl⟩
      · rintro ⟨h1, h2⟩
        have h0 := y.2
        have hy : (y.1 1) ^ 2 ≤ 1 := by nlinarith
        obtain ⟨h3, h4⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hy)
        have h5 : 1 - 2 * ((1 - y.1 1) / 2) = y.1 1 := by ring
        refine ⟨⟨(1 - y.1 1) / 2, by linarith, by linarith⟩, Subtype.ext ?_⟩
        ext i
        fin_cases i
        · change √(1 - (1 - 2 * ((1 - y.1 1) / 2)) ^ 2) = y.1 0
          rw [h5, ← h1, add_sub_cancel_right, Real.sqrt_sq h0]
        · exact h5
        · exact h2.symm

/-- Value. Cutting the half cylinder open removes the strip with `|y₂| < 1`. -/
theorem cut_halfCylinder :
    cut halfCylinder (OpenPartialHomeomorph.refl (EuclideanHalfSpace 3)) =
      {y | y.1 0 ^ 2 + y.1 1 ^ 2 = 1 ∧ 1 ≤ |y.1 2|} := by
  rw [cut, show ((OpenPartialHomeomorph.refl (EuclideanHalfSpace 3)).symm : _ → _) = id from rfl,
    image_id]
  ext y
  simp only [halfCylinder, mem_sdiff, mem_ofPred_eq, not_and, not_lt]
  tauto

/-- Value. Boundary compression turns the half cylinder into two half cylinders, each closed by a
half disc. -/
theorem surgery_halfCylinder :
    surgery halfCylinder (OpenPartialHomeomorph.refl (EuclideanHalfSpace 3)) =
      {y | y.1 0 ^ 2 + y.1 1 ^ 2 = 1 ∧ 1 ≤ |y.1 2|} ∪
        {y | y.1 0 ^ 2 + y.1 1 ^ 2 ≤ 1 ∧ |y.1 2| = 1} := by
  rw [surgery, cut_halfCylinder]
  simp

/-! ### A disc -/

/-- Non-example. The half disc is a thickened half disc for the capped cylinder, but this surface is
a disc, and the circular side is not essential. -/
theorem not_isCompressionDisc_cappedCylinder :
    IsThickenedHalfDisc cappedCylinder lowerChart ∧
      ¬ IsCompressionDisc cappedCylinder lowerChart := by
  have hsymm : (lowerChart.symm : EuclideanHalfSpace 3 → _) = id := rfl
  refine ⟨⟨?_, fun y hy => ?_⟩, fun h => ?_⟩
  · rintro y ⟨-, hy⟩
    exact ⟨mem_univ _, ((le_abs_self _).trans hy).trans_lt one_lt_two⟩
  · have hy2 : y.1 2 < 2 := hy.2
    exact ⟨fun h => h.elim (fun h => h.1) fun h => absurd h.2 hy2.ne, fun h => .inl ⟨h, hy2.le⟩⟩
  · obtain ⟨x, y, α, -, hα, hx, hy, hn⟩ := h.essential
    have := contractibleSpace_cappedCylinder
    have hmem : ∀ u : ℝ, point 0 (max (-1) (min 1 u)) (2 - max 0 (|u| - 1)) le_rfl ∈
        cappedCylinder := fun u => by
      rcases le_total |u| 1 with h | h
      · obtain ⟨h1, h2⟩ := abs_le.1 h
        refine .inr ⟨?_, ?_⟩
        · change (0 : ℝ) ^ 2 + (max (-1) (min 1 u)) ^ 2 ≤ 1
          rw [min_eq_right h2, max_eq_right h1]
          nlinarith
        · change 2 - max 0 (|u| - 1) = 2
          rw [max_eq_left (by linarith), sub_zero]
      · refine .inl ⟨?_, ?_⟩
        · change (0 : ℝ) ^ 2 + (max (-1) (min 1 u)) ^ 2 = 1
          rcases le_abs.1 h with h | h
          · rw [min_eq_left h]
            norm_num
          · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
            norm_num
        · exact sub_le_self _ (le_max_left _ _)
    let f : ℝ → cappedCylinder := fun u => ⟨_, hmem u⟩
    have hf : Continuous f := by
      unfold f point
      fun_prop
    have key : ∀ z ∈ range α, (z : EuclideanHalfSpace 3) ∈ TopManifold.boundary 3 _ →
        ∃ u, f u = z := fun z hz hb => by
      have hz' := hα.subset ⟨z, hz, rfl⟩
      rw [hsymm, image_id] at hz'
      have h0 := (mem_boundary_halfSpace _).1 hb
      have h1 : (z : EuclideanHalfSpace 3).1 1 ^ 2 = 1 := by
        have := hz'.1
        rw [h0] at this
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans (one_pow 2).symm) with h1 | h1
      · refine ⟨3, Subtype.ext (Subtype.ext ?_)⟩
        ext i
        fin_cases i
        · exact h0.symm
        · exact (by norm_num : max (-1) (min 1 (3 : ℝ)) = 1).trans h1.symm
        · exact (by norm_num : 2 - max 0 (|(3 : ℝ)| - 1) = 0).trans hz'.2.symm
      · refine ⟨-3, Subtype.ext (Subtype.ext ?_)⟩
        ext i
        fin_cases i
        · exact h0.symm
        · exact (by norm_num : max (-1) (min 1 (-3 : ℝ)) = -1).trans h1.symm
        · exact (by norm_num : 2 - max 0 (|(-3 : ℝ)| - 1) = 0).trans hz'.2.symm
    obtain ⟨u, rfl⟩ := key x ⟨0, α.source⟩ hx
    obtain ⟨v, rfl⟩ := key y ⟨1, α.target⟩ hy
    refine hn ⟨⟨⟨fun t => f ((1 - t) * u + t * v), by fun_prop⟩, by simp, by simp⟩, fun t => ?_,
      SimplyConnectedSpace.paths_homotopic _ _⟩
    exact (mem_boundary_halfSpace _).2 rfl

/-! ### Links -/

variable {M : Type*} [TopologicalSpace M] {S : Set M}
  {Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}

/-- A properly embedded surface is boundary π₁-injective exactly when its essential arcs do not
slide into the boundary of the 3-manifold. -/
theorem isBoundaryPi1Injective_iff (hS : TopManifold.IsProperSubmanifold 3 2 S) :
    ThreeManifold.IsBoundaryPi1Injective S ↔
      ∀ (x y : S) (α : Path x y), IsEssentialArc (TopManifold.boundary 2 S) α →
        IsEssentialArc (TopManifold.boundary 3 M) (α.map continuous_subtype_val) := by
  constructor
  · rintro h x y α ⟨hx, hy, hα⟩
    exact ⟨(hS.mem_boundary_subtype_iff x).1 hx, (hS.mem_boundary_subtype_iff y).1 hy,
      fun hβ => hα (h x y α hx hy hβ)⟩
  · intro h x y α hx hy hβ
    by_contra hα
    exact (h x y α ⟨hx, hy, hα⟩).2.2 hβ

/-- A properly embedded surface with a boundary compression disc is not boundary-incompressible: the
circular side of the half disc slides across the half disc into the boundary. -/
theorem not_isBoundaryIncompressible [T2Space M] (hS : TopManifold.IsProperSubmanifold 3 2 S)
    (h : IsCompressionDisc S Φ) : ¬ Manifold3.IsBoundaryIncompressible S := by
  obtain ⟨x, y, α, hinj, hα, hx, hy, hn⟩ := h.essential
  intro hi
  -- the arc in the chart
  have hmem : ∀ t, ∃ z ∈ Φ.target, z.1 0 ^ 2 + z.1 1 ^ 2 = 1 ∧ z.1 2 = 0 ∧ Φ.symm z = α t :=
    fun t => by
      obtain ⟨z, hz, hzt⟩ := hα.subset ⟨α t, ⟨t, rfl⟩, rfl⟩
      exact ⟨z, h.prod_subset ⟨hz.1.le, by simp [hz.2]⟩, hz.1, hz.2, hzt⟩
  have hsource : ∀ t, (α t : M) ∈ Φ.source := fun t => by
    obtain ⟨z, hz, -, -, hzt⟩ := hmem t
    exact hzt ▸ Φ.map_target hz
  let c : C(unitInterval, EuclideanHalfSpace 3) :=
    ⟨fun t => Φ (α t), Φ.continuousOn.comp_continuous (by fun_prop) hsource⟩
  have hcirc : ∀ t, (c t).1 0 ^ 2 + (c t).1 1 ^ 2 = 1 ∧ (c t).1 2 = 0 := fun t => by
    obtain ⟨z, hz, h1, h2, hzt⟩ := hmem t
    have h3 : c t = z := by
      change Φ (α t) = z
      rw [← hzt, Φ.right_inv hz]
    exact h3 ▸ ⟨h1, h2⟩
  -- the homotopy in the chart
  let H : unitInterval × unitInterval → EuclideanHalfSpace 3 := fun p =>
    point ((1 - p.1) * (c p.2).1 0) ((c p.2).1 1) 0
      (mul_nonneg (by linarith [p.1.2.2]) (c p.2).2)
  have hH : Continuous H := by
    unfold H point
    fun_prop
  have hHt : ∀ p, H p ∈ Φ.target := fun p => h.prod_subset ⟨by
    have h1 : (1 - (p.1 : ℝ)) ^ 2 ≤ 1 := by nlinarith [p.1.2.1, p.1.2.2]
    change ((1 - p.1) * (c p.2).1 0) ^ 2 + (c p.2).1 1 ^ 2 ≤ 1
    have h2 := (hcirc p.2).1
    nlinarith [mul_le_of_le_one_left (sq_nonneg ((c p.2).1 0)) h1], by simp [H, point]⟩
  have hΦH : Continuous fun p => Φ.symm (H p) := Φ.continuousOn_symm.comp_continuous hH hHt
  have h0 : ∀ t, Φ.symm (H (0, t)) = α t := fun t => by
    have h1 : H (0, t) = c t := by
      refine Subtype.ext ?_
      ext i
      fin_cases i
      · simp [H, point]
      · simp [H, point]
      · exact (hcirc t).2.symm
    rw [h1]
    exact Φ.left_inv (hsource t)
  have hend : ∀ t, (α t : M) ∈ TopManifold.boundary 3 M → ∀ s, Φ.symm (H (s, t)) = α t :=
    fun t ht s => by
      have h1 : (c t).1 0 = 0 := (TopManifold.mem_boundary_iff_of_mem_source Φ (hsource t)).1 ht
      have h2 : H (s, t) = H (0, t) := by simp [H, h1]
      rw [h2, h0]
  have hs0 : ∀ s, Φ.symm (H (s, 0)) = x := fun s => by
    rw [hend 0 (by rwa [α.source]) s, α.source]
  have hs1 : ∀ s, Φ.symm (H (s, 1)) = y := fun s => by
    rw [hend 1 (by rwa [α.target]) s, α.target]
  let β : Path (x : M) y := 
    ⟨⟨fun t => Φ.symm (H (1, t)), hΦH.comp (Continuous.prodMk_right 1)⟩, hs0 1, hs1 1⟩
  have hβ : (α.map continuous_subtype_val).Homotopic β := ⟨{
    toFun := fun p => Φ.symm (H p)
    continuous_toFun := hΦH
    map_zero_left := h0
    map_one_left := fun _ => rfl
    prop' := by
      rintro s t (rfl | rfl)
      · exact (hs0 s).trans (by simp)
      · exact (hs1 s).trans (by simp) }⟩
  have hb : range β ⊆ TopManifold.boundary 3 M := by
    rintro _ ⟨t, rfl⟩
    refine (TopManifold.mem_boundary_iff_of_mem_source Φ (Φ.map_target (hHt (1, t)))).2 ?_
    rw [Φ.right_inv (hHt _)]
    simp [H, point]
  obtain ⟨γ, hγ, hαγ⟩ := Manifold3.isBoundaryIncompressible_iff_forall_path.1 hi x y α
    (α.continuous.isClosedEmbedding hinj).isEmbedding ((hS.mem_boundary_subtype_iff x).2 hx)
    ((hS.mem_boundary_subtype_iff y).2 hy) ⟨β, hb, hβ⟩
  exact hn ⟨γ, fun t => (hS.mem_boundary_subtype_iff _).1 (hγ t), hαγ⟩

/-! ### Properties -/

/-- A surface is determined in the domain of the chart: in the half-space, with the identity as
chart, the half cylinder is the only surface with a thickened half disc. -/
theorem isThickenedHalfDisc_refl_iff {T : Set (EuclideanHalfSpace 3)} :
    IsThickenedHalfDisc T (OpenPartialHomeomorph.refl _) ↔ T = halfCylinder :=
  ⟨fun h => Set.ext fun x => h.mem_iff x (mem_univ x),
    fun h => ⟨subset_univ _, fun x _ => by rw [h]; rfl⟩⟩

/-- The chart reaches the centre of the half disc. -/
theorem zero_mem_target (h : IsThickenedHalfDisc S Φ) : point 0 0 0 le_rfl ∈ Φ.target :=
  h.prod_subset (by simp [point])

/-- Boundary compression changes nothing outside the thickened half disc. -/
theorem surgery_sdiff :
    surgery S Φ \ Φ.symm '' {y | y.1 0 ^ 2 + y.1 1 ^ 2 ≤ 1 ∧ |y.1 2| ≤ 1} =
      S \ Φ.symm '' {y | y.1 0 ^ 2 + y.1 1 ^ 2 ≤ 1 ∧ |y.1 2| ≤ 1} := by
  have h1 : Φ.symm '' {y | y.1 0 ^ 2 + y.1 1 ^ 2 = 1 ∧ |y.1 2| < 1} ⊆
      Φ.symm '' {y | y.1 0 ^ 2 + y.1 1 ^ 2 ≤ 1 ∧ |y.1 2| ≤ 1} :=
    image_mono fun y hy => ⟨hy.1.le, hy.2.le⟩
  have h2 : Φ.symm '' {y | y.1 0 ^ 2 + y.1 1 ^ 2 ≤ 1 ∧ |y.1 2| = 1} ⊆
      Φ.symm '' {y | y.1 0 ^ 2 + y.1 1 ^ 2 ≤ 1 ∧ |y.1 2| ≤ 1} :=
    image_mono fun y hy => ⟨hy.1, hy.2.le⟩
  ext x
  simp only [surgery, cut, mem_sdiff, mem_union]
  exact ⟨fun h => ⟨h.1.elim (fun h => h.1) fun h3 => absurd (h2 h3) h.2, h.2⟩,
    fun h => ⟨.inl ⟨h.1, fun h3 => h.2 (h1 h3)⟩, h.2⟩⟩

/-- The new surface does not meet the half disc. -/
theorem disjoint_surgery (h : IsThickenedHalfDisc S Φ) :
    Disjoint (surgery S Φ) (Φ.symm '' {y | y.1 0 ^ 2 + y.1 1 ^ 2 ≤ 1 ∧ y.1 2 = 0}) := by
  rw [disjoint_right]
  rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩ (⟨hS, hn⟩ | ⟨z, ⟨hz1, hz2⟩, hzy⟩)
  · have hy : y ∈ Φ.target := h.prod_subset ⟨hy1, by simp [hy2]⟩
    have h1 := (h.mem_iff _ (Φ.map_target hy)).1 hS
    rw [Φ.right_inv hy] at h1
    exact hn ⟨y, ⟨h1, by simp [hy2]⟩, rfl⟩
  · have h1 := Φ.symm.injOn (h.prod_subset ⟨hz1, hz2.le⟩) (h.prod_subset ⟨hy1, by simp [hy2]⟩) hzy
    rw [h1, hy2] at hz2
    simp at hz2

end Published2.BoundaryCompressionSanity

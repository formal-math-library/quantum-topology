/-
Tests and examples for boundary patterns.
-/
import Canon.MarkedSurface.CurveDiagram.Sanity
import Canon.Models.Published5.PatternArcs
import Canon.Models.Published5.SolidTorusPattern
import Canon.Models.Published5.SpherePattern
import Canon.Published5.BoundaryPattern

/-!
# Tests for boundary patterns

The first part describes the boundary patterns of a surface as its trivalent graphs.  The second
treats trivial sides, the third the useful patterns of the ball and of the solid torus.
-/

namespace Published5.BoundaryPatternSanity

open Metric Set Topology MarkedSurface OnePoint

variable {S T X Y : Type*} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace X]
  [TopologicalSpace Y] {P Q C E : Set S}

/-! ### Boundary patterns -/

/-- Property. On a surface the boundary patterns are the compact sets that have valence two or three
at each of their points: near the point the set consists of two or three arcs that leave the point
and have no other common point. -/
theorem isBoundaryPattern_iff_hasValence [T2Space S]
    (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source) :
    IsBoundaryPattern P ↔ IsCompact P ∧ ∀ x ∈ P, HasValence P x 2 ∨ HasValence P x 3 :=
  Published5.isBoundaryPattern_iff_hasValence hS

/-- Property. A boundary pattern consists of finitely many simple closed curves and of the finitely
many edges of a graph, whose vertices have valence three. -/
theorem exists_finite_edges_of_isBoundaryPattern [T2Space S] (h : IsBoundaryPattern P) :
    ∃ (V : Set S) (𝒞 : Set (Set S)), V.Finite ∧ 𝒞.Finite ∧ ⋃₀ 𝒞 = P ∧ (∀ x ∈ V, HasValence P x 3) ∧
      (∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → C ∩ C' ⊆ V) ∧
      ∀ C ∈ 𝒞, (C ∩ V = ∅ ∧ Surface.IsSimpleClosedCurve C) ∨
        ∃ γ : unitInterval → S, Continuous γ ∧ range γ = C ∧ γ 0 ∈ V ∧ γ 1 ∈ V ∧
          (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ V) ∧
          ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  obtain ⟨𝒞, hfin, hun, hd, h𝒞⟩ :=
    h.isCurveDiagram.exists_finite_simple_curves IsBoundaryPattern.not_isCrossing
  refine ⟨vertices P, 𝒞, h.finite_vertices, hfin, hun, fun x hx => ?_, hd, h𝒞⟩
  obtain ⟨dirs, hc, hn, hs⟩ := (h.2 x hx.1).resolve_left hx.2
  exact hc ▸ hasValence_of_planarAt_star hn hs

/-- Property. A homeomorphism preserves and reflects boundary patterns. -/
theorem isBoundaryPattern_image_homeomorph (h : S ≃ₜ T) :
    IsBoundaryPattern (h '' P) ↔ IsBoundaryPattern P :=
  isBoundaryPattern_image_iff h

/-- Property. Two disjoint boundary patterns form one. -/
theorem isBoundaryPattern_union [T2Space S] (hP : IsBoundaryPattern P) (hQ : IsBoundaryPattern Q)
    (hd : Disjoint P Q) : IsBoundaryPattern (P ∪ Q) := by
  have key : ∀ {P Q : Set S}, IsBoundaryPattern P → IsBoundaryPattern Q → Disjoint P Q →
      ∀ x ∈ P, PlanarAt (P ∪ Q) x {z | z.im = 0} ∨ ∃ dirs : Finset ℂ, dirs.card = 3 ∧
        (∀ u ∈ dirs, ‖u‖ = 1) ∧ PlanarAt (P ∪ Q) x (MarkedSurface.star dirs) := by
    intro P Q hP hQ hd x hx
    have hU : P ∩ Qᶜ = (P ∪ Q) ∩ Qᶜ := by
      rw [union_inter_distrib_right, inter_compl_self, union_empty]
    have hloc : ∀ A, PlanarAt P x A → PlanarAt (P ∪ Q) x A := fun A h =>
      h.of_inter_eq hQ.1.isClosed.isOpen_compl (disjoint_left.1 hd hx) hU
    exact (hP.2 x hx).imp (hloc _) fun ⟨dirs, hc, hn, h⟩ => ⟨dirs, hc, hn, hloc _ h⟩
  refine ⟨hP.1.union hQ.1, fun x hx => hx.elim (key hP hQ hd x) fun hx => ?_⟩
  rw [union_comm]
  exact key hQ hP hd.symm x hx

/-- Example. The empty set is a boundary pattern. -/
theorem isBoundaryPattern_empty : IsBoundaryPattern (∅ : Set S) :=
  ⟨isCompact_empty, by simp⟩

/-- Example. A simple closed curve on a surface is a boundary pattern. -/
theorem isBoundaryPattern_of_isSimpleClosedCurve [T2Space S]
    (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source)
    (hC : Surface.IsSimpleClosedCurve C) : IsBoundaryPattern C :=
  Published5.isBoundaryPattern_of_isSimpleClosedCurve hS hC

/-- Example and non-example. Consider `n ≠ 2` great half-circles from one pole of the sphere to the
other.  They form a boundary pattern if and only if `n = 3`; then they are a theta graph. -/
theorem isBoundaryPattern_halfCircles_iff {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1)
    (hne : D.Nonempty) (h2 : D.card ≠ 2) :
    IsBoundaryPattern ((↑) '' MarkedSurface.star D ∪ {∞} : Set (OnePoint ℂ)) ↔ D.card = 3 := by
  have h0 := planarAt_sphere_star_zero D
  constructor
  · rintro ⟨-, h⟩
    rcases h _ (coe_mem_image_coe_union_infty.2 (star_empty_and_zero_mem.2 D hne)) with
      h | ⟨dirs, hc, hn, h⟩
    · rw [← star_pair] at h
      exact absurd ((card_eq_of_planarAt_star hD (by simp) h0 h).trans
        (Finset.card_pair (by norm_num))) h2
    · exact (card_eq_of_planarAt_star hD hn h0 h).trans hc
  · intro h3
    have hu0 : ∀ u ∈ D, u ≠ 0 := fun u hu h => by simpa [h] using hD u hu
    refine ⟨isCompact_image_coe_union_infty (isClosed_star hu0), ?_⟩
    rintro _ (⟨_, ⟨u, hu, t, ht, rfl⟩, rfl⟩ | rfl)
    · rcases ht.eq_or_lt with rfl | ht
      · rw [Complex.ofReal_zero, zero_mul]
        exact Or.inr ⟨D, h3, hD, h0⟩
      · exact Or.inl (planarAt_sphere_star_of_pos hD hu ht)
    · refine Or.inr ⟨D.image (starRingEnd ℂ), ?_, ?_, planarAt_sphere_star_infty hD hne⟩
      · rw [Finset.card_image_of_injective _ (starRingEnd ℂ).injective, h3]
      · simpa using hD

/-- Non-example. A segment is not a boundary pattern: it has ends. -/
theorem not_isBoundaryPattern_segment : ¬ IsBoundaryPattern (segment ℝ (0 : ℂ) 1) := by
  rintro ⟨-, h⟩
  have h1 := planarAt_segment_left (zero_ne_one (α := ℂ))
  have hn : ∀ u ∈ ({1} : Finset ℂ), ‖u‖ = 1 := by simp
  rcases h 0 (left_mem_segment ℝ 0 1) with h | ⟨dirs, hc, hn', h⟩
  · rw [← star_pair] at h
    have := card_eq_of_planarAt_star hn (by simp) h1 h
    rw [Finset.card_pair (by norm_num)] at this
    exact absurd this (by decide)
  · have := card_eq_of_planarAt_star hn hn' h1 h
    rw [hc] at this
    exact absurd this (by decide)

/-- Non-example. A line in the plane is not a boundary pattern: it is not compact. -/
theorem not_isBoundaryPattern_line : ¬ IsBoundaryPattern {z : ℂ | z.im = 0} := by
  rintro ⟨h, -⟩
  obtain ⟨r, hr⟩ := h.isBounded.exists_norm_le
  have := hr ((|r| + 1 : ℝ) : ℂ) (Complex.ofReal_im _)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
  linarith [le_abs_self r]

/-! ### Trivial sides -/

/-- Property. Let a curve on a surface cross a boundary pattern in at most three points and bound a
disc.  The disc is a trivial side if and only if the pattern has no closed curve and at most one
vertex in it. -/
theorem isTrivialSide_iff [T2Space S] (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source)
    (hP : IsBoundaryPattern P) (hE : IsDisk E C) (hPC : Transverse ∅ P C)
    (hcard : (P ∩ C).encard ≤ 3) :
    IsTrivialSide P C E ↔ (∀ J ⊆ P ∩ E, ¬ Surface.IsSimpleClosedCurve J) ∧
      {x ∈ P ∩ E | ¬ HasValence P x 2}.Subsingleton := by
  have hEo := isOpen_diff_of_isDisk hS hE
  constructor
  · refine fun h => ⟨fun J hJ ⟨γ, hγ, hr⟩ => h.not_isJordanCurve hJ
      ⟨γ, hγ.continuous, hγ.injective, hr⟩, (h.subsingleton_vertices hEo).anti ?_⟩
    rintro x ⟨⟨hxP, hxE⟩, hx⟩
    have hxv : x ∈ vertices P := ⟨hxP, fun hl => hx ((hasValence_two_iff hS).2 hl)⟩
    exact ⟨hxv, hxE, fun hxC => notMem_vertices_of_transverse hPC hxC hxv⟩
  · rintro ⟨h1, h2⟩
    refine isTrivialSide_of_subsingleton_vertices hP hE hEo hPC hcard (fun J hJ ⟨γ, hγ, hi, hr⟩ =>
      h1 J hJ ⟨γ, (hγ.isClosedEmbedding hi).isEmbedding, hr⟩) (h2.anti ?_)
    exact fun x ⟨hxv, hxE⟩ => ⟨⟨hxv.1, hxE⟩, fun h => hxv.2 ((hasValence_two_iff hS).1 h)⟩

/-- Property. A boundary pattern of a surface crosses a curve with a trivial side in no, two or
three points. -/
theorem encard_inter_of_isTrivialSide [T2Space S]
    (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source) (hP : IsBoundaryPattern P)
    (h : IsTrivialSide P C E) :
    (P ∩ C).encard = 0 ∨ (P ∩ C).encard = 2 ∨ (P ∩ C).encard = 3 := by
  refine h.encard_inter hP (isOpen_diff_of_isDisk hS ?_)
  obtain ⟨e, -, he, hE, hC, -⟩ := h
  exact ⟨e, he, hE, hC⟩

/-- Property. A pattern that misses a curve misses its trivial sides. -/
theorem disjoint_of_isTrivialSide (h : IsTrivialSide P C E) (hd : Disjoint P C) : Disjoint P E :=
  h.disjoint hd

/-- Property. A pattern has a connected part in a trivial side. -/
theorem isPreconnected_inter_of_isTrivialSide (h : IsTrivialSide P C E) :
    IsPreconnected (P ∩ E) := by
  obtain ⟨e, dirs, he, rfl, -, hdirs, heP⟩ := h
  rw [← image_preimage_eq_inter_range, heP]
  refine IsPreconnected.image ?_ e he.continuous.continuousOn
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  refine isPreconnected_of_forall 0 ?_
  rintro _ ⟨w, ⟨u, hu, t, ht, hwt⟩, rfl⟩
  refine ⟨segment ℝ 0 (w : ℂ), ?_, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _,
    (convex_segment _ _).isPreconnected⟩
  rw [segment_eq_image']
  rintro _ ⟨s, hs, rfl⟩
  have hmem : s • (w : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_one₀ hs.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 w.2)
  refine ⟨⟨_, hmem⟩, ⟨u, hu, s * t, mul_nonneg hs.1 ht, ?_⟩, by simp⟩
  simp [hwt, mul_assoc]

/-- Property. A homeomorphism preserves and reflects trivial sides. -/
theorem isTrivialSide_image_homeomorph (h : S ≃ₜ T) :
    IsTrivialSide (h '' P) (h '' C) (h '' E) ↔ IsTrivialSide P C E :=
  isTrivialSide_image_iff h

/-- Example. Finitely many rays that leave the origin of the plane meet the unit disc in a cone. -/
theorem isTrivialSide_rays {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1) :
    IsTrivialSide (MarkedSurface.star D) (sphere (0 : ℂ) 1) (closedBall 0 1) := by
  refine ⟨Subtype.val, D, IsEmbedding.subtypeVal, Subtype.range_coe, ?_, hD, rfl⟩
  ext z
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact mem_sphere_zero_iff_norm.2 hz
  · exact fun hz => ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩

/-- Non-example. Two parallel lines do not meet the unit disc in a cone. -/
theorem not_isTrivialSide_parallels :
    ¬ IsTrivialSide {z : ℂ | |z.re| = 1 / 2} (sphere (0 : ℂ) 1) (closedBall 0 1) := by
  intro h
  have hc := (isPreconnected_inter_of_isTrivialSide h).image Complex.re
    Complex.continuous_re.continuousOn
  obtain ⟨z, hz, hz0⟩ := hc.Icc_subset (a := -(1 / 2)) (b := 1 / 2)
    ⟨((-(1 / 2) : ℝ) : ℂ), ⟨by norm_num [abs_of_pos], by simp; norm_num⟩, Complex.ofReal_re _⟩
    ⟨((1 / 2 : ℝ) : ℂ), ⟨by norm_num [abs_of_pos], by simp; norm_num⟩, Complex.ofReal_re _⟩
    (show (0 : ℝ) ∈ Icc (-(1 / 2)) (1 / 2) by norm_num)
  have := hz.1
  simp [hz0] at this

/-- Non-example. A circle inside the unit disc is not a cone. -/
theorem not_isTrivialSide_circle :
    ¬ IsTrivialSide (sphere (0 : ℂ) (1 / 2)) (sphere (0 : ℂ) 1) (closedBall 0 1) := by
  refine fun h => not_disjoint_iff.2 ⟨((1 / 2 : ℝ) : ℂ), ?_, ?_⟩ (disjoint_of_isTrivialSide h ?_)
  · simp
  · simp; norm_num
  · exact disjoint_left.2 fun z hz hz' => by
      rw [mem_sphere] at hz hz'
      norm_num [hz] at hz'

/-! ### Useful patterns -/

/-- Property. The empty pattern is useful if and only if the boundary of every properly embedded
disc bounds a disc in the boundary of the 3-manifold. -/
theorem isUseful_empty_iff :
    IsUseful (∅ : Set (TopManifold.boundary 3 X)) ↔ ∀ D : Set X, ¬ Manifold3.IsEssentialDisc D := by
  constructor
  · rintro ⟨-, h⟩ D ⟨hD, hb⟩
    obtain ⟨E, e, -, he, -, hC, -⟩ :=
      h D hD ⟨fun _ hx => hx.1.elim, fun _ hx => hx.1.elim⟩ (by simp)
    exact hb ⟨e, he, hC⟩
  · refine fun h => ⟨isBoundaryPattern_empty, fun D hD _ _ => ?_⟩
    obtain ⟨e, he, hC⟩ := not_not.1 fun hb => h D ⟨hD, hb⟩
    exact ⟨range e, e, ∅, he, rfl, hC, by simp, by simp [MarkedSurface.star]⟩

/-- Property. A homeomorphism of 3-manifolds preserves and reflects useful patterns. -/
theorem isUseful_image_homeomorph (e : X ≃ₜ Y) (P : Set (TopManifold.boundary 3 X)) :
    IsUseful {y : TopManifold.boundary 3 Y | ∃ x ∈ P, e x = y} ↔ IsUseful P :=
  isUseful_homeomorph_iff e

/-- Property. An essential disc crosses a useful pattern at least four times. -/
theorem four_le_encard_of_isEssentialDisc {P : Set (TopManifold.boundary 3 X)} (h : IsUseful P)
    {D : Set X} (hD : Manifold3.IsEssentialDisc D) (hPD : Transverse ∅ P (Subtype.val ⁻¹' D)) :
    4 ≤ (P ∩ Subtype.val ⁻¹' D).encard := by
  by_contra hlt
  obtain ⟨E, e, -, he, -, hC, -⟩ := h.2 D hD.1 hPD (Order.le_of_lt_add_one (not_le.1 hlt))
  exact hD.2 ⟨e, he, hC⟩

/-- Example and non-example. A pattern of longitudes `{a} × S¹` on the boundary of the solid torus
`D² × S¹` is useful if and only if there are at least four of them. -/
theorem isUseful_longitudes_iff (A : Finset Circle) :
    IsUseful {p : TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle) |
      ∃ a ∈ A, (p.1.1 : ℂ) = a} ↔ 4 ≤ A.card :=
  Published5.isUseful_longitudes_iff A

/-- Example. A simple closed curve on the boundary of the ball is a useful pattern. -/
theorem isUseful_ball_of_isSimpleClosedCurve
    {C : Set (TopManifold.boundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))}
    (hC : Surface.IsSimpleClosedCurve C) : IsUseful C :=
  isUseful_of_isSimpleClosedCurve ballBoundary hC

/-- Example. A theta graph, three half-circles from one pole of the sphere to the other, is a useful
pattern of every 3-manifold that the sphere bounds, such as the ball. -/
theorem isUseful_halfCircles (h : OnePoint ℂ ≃ₜ TopManifold.boundary 3 X) {D : Finset ℂ}
    (hD : ∀ u ∈ D, ‖u‖ = 1) (h3 : D.card = 3) :
    IsUseful (h '' ((↑) '' MarkedSurface.star D ∪ {∞})) := by
  have hne : D.Nonempty := Finset.card_pos.1 (by omega)
  set P : Set (OnePoint ℂ) := (↑) '' MarkedSurface.star D ∪ {∞}
  have hP : IsBoundaryPattern P := (isBoundaryPattern_halfCircles_iff hD hne (by omega)).2 h3
  obtain ⟨e, -⟩ := Jordan.exists_homeomorph_onePoint_sphere ⟨EuclideanSpace.single 0 1, by simp⟩
  have hv : ∀ x, e x ∈ vertices (e '' P) ↔ x ∈ vertices P := fun x =>
    and_congr e.injective.mem_set_image (not_congr (planarAt_image_iff e))
  -- the vertices are the poles
  have hv0 : vertices P ⊆ {((0 : ℂ) : OnePoint ℂ), ∞} := by
    rintro x ⟨⟨_, ⟨u, hu, t, ht, rfl⟩, rfl⟩ | rfl, hx⟩
    · rcases ht.eq_or_lt with rfl | ht
      · simp
      · exact absurd (planarAt_sphere_star_of_pos hD hu ht) hx
    · simp
  have hinf : ∞ ∈ vertices P := by
    refine ⟨Or.inr rfl, fun hl => ?_⟩
    rw [← star_pair] at hl
    have := card_eq_of_planarAt_star (by simpa using hD) (by simp)
      (planarAt_sphere_star_infty hD hne) hl
    rw [Finset.card_image_of_injective _ (starRingEnd ℂ).injective, h3,
      Finset.card_pair (by norm_num)] at this
    exact absurd this (by decide)
  have key := isUseful_of_forall_mem (e.symm.trans h) ((isBoundaryPattern_image_homeomorph e).2 hP)
    ((hv ∞).2 hinf) ?_ ?_
  · rw [image_image] at key
    simpa using key
  · refine (subsingleton_singleton (a := e (0 : ℂ))).anti ?_
    rintro x ⟨hx, hx'⟩
    obtain ⟨x, rfl⟩ := e.surjective x
    rcases hv0 ((hv x).1 hx) with rfl | rfl
    · rfl
    · exact absurd rfl hx'
  · -- a closed curve that misses a pole would lie in a star of rays
    rintro _ hJ ⟨γ, hγ, hγi, rfl⟩
    by_contra hinf'
    have hne' : ∀ z, e.symm (γ z) ≠ ∞ := fun z hz => hinf' ⟨z, by rw [← hz, e.apply_symm_apply]⟩
    choose g hg using fun z => ne_infty_iff_exists.1 (hne' z)
    have hgc : Continuous g := isOpenEmbedding_coe.isInducing.continuous_iff.2
      ((funext hg : (↑) ∘ g = e.symm ∘ γ) ▸ e.symm.continuous.comp hγ)
    refine not_forall_mem_star hD hgc (fun z w hzw => hγi (e.symm.injective ?_)) fun z => ?_
    · rw [← hg z, ← hg w, hzw]
    · obtain ⟨x, hx, hxz⟩ := hJ (mem_range_self z)
      have hxg : x = g z := e.injective (hxz.trans (by rw [hg z, e.apply_symm_apply]))
      rcases hx with ⟨w, hw, rfl⟩ | rfl
      · exact coe_injective hxg ▸ hw
      · exact absurd hxg (infty_ne_coe _)

/-- The two parallels `x₂ = 3 / 5` and `x₂ = -3 / 5` on the boundary of the ball. -/
def parallels : Set (TopManifold.boundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  {x | |(x.1 : EuclideanSpace ℝ (Fin 3)) 2| = 3 / 5}

/-- Example. Two parallels are a boundary pattern. -/
theorem isBoundaryPattern_parallels : IsBoundaryPattern parallels := by
  have h : ∀ s : ℝ, |s| = 3 / 5 → IsBoundaryPattern
      {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | (x : EuclideanSpace ℝ (Fin 3)) 2 = s} :=
    fun s hs => isBoundaryPattern_of_isSimpleClosedCurve exists_chart_sphere
      (isSimpleClosedCurve_parallel (r := 4 / 5) (by norm_num) (by rw [← sq_abs s, hs]; norm_num))
  have hP := (isBoundaryPattern_image_homeomorph ballBoundary).2 (isBoundaryPattern_union
    (h (3 / 5) (abs_of_pos (by norm_num)))
    (h (-(3 / 5)) ((abs_neg _).trans (abs_of_pos (by norm_num))))
    (disjoint_left.2 fun x hx hx' => by
      have : (3 / 5 : ℝ) = -(3 / 5) := (Eq.symm hx).trans hx'
      norm_num at this))
  convert hP using 1
  ext x
  obtain ⟨y, rfl⟩ := ballBoundary.surjective x
  rw [ballBoundary.injective.mem_set_image]
  exact abs_eq (by norm_num)

/-- Non-example. Two parallels are not a useful pattern of the ball: the equatorial disc separates
them. -/
theorem not_isUseful_parallels : ¬ IsUseful parallels := by
  have hn : ∀ s : ℝ, |s| = 3 / 5 → !₂[4 / 5, 0, s] ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro s hs
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    change √(‖(4 / 5 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖s‖ ^ 2) = 1
    rw [Real.norm_eq_abs s, hs]
    norm_num
  refine not_isUseful_of_separated (fun x hx h0 => ?_)
    ⟨ballBoundary ⟨!₂[4 / 5, 0, 3 / 5], hn _ (by norm_num [abs_of_pos])⟩, ?_, ?_⟩
    ⟨ballBoundary ⟨!₂[4 / 5, 0, -(3 / 5)], hn _ (by norm_num [abs_of_pos])⟩, ?_, ?_⟩
  · have : |(x.1 : EuclideanSpace ℝ (Fin 3)) 2| = 3 / 5 := hx
    norm_num [h0] at this
  · exact abs_of_pos (show (0 : ℝ) < 3 / 5 by norm_num)
  · exact show (0 : ℝ) < 3 / 5 by norm_num
  · exact (abs_neg (3 / 5 : ℝ)).trans (abs_of_pos (by norm_num))
  · exact show -(3 / 5 : ℝ) < 0 by norm_num

end Published5.BoundaryPatternSanity

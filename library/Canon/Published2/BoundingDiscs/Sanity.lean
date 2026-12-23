import Canon.Lemmas.Links2.ThreeManifold.HopfDiscs
import Canon.Lemmas.Surface.Curve
import Canon.Published2.BoundingDiscs

/-!
# Tests for curves that bound discs

For a closed piece of a three-manifold, the curves on its boundary that bound a disc in its interior
are the meridian curves.  The round circles of a solid cylinder bound discs inside, even pairwise
disjoint ones, and none outside.  The two curves of the Hopf link bound discs of space, but no
disjoint ones.
-/

namespace Published2.BoundingDiscsTests

open BoundingDiscs HopfDiscs Manifold3 Manifold3.WeakReducibilityTest
open Set Metric Function Topology
open scoped Manifold ContDiff

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : Type*} {U C D : Set M}

/-- The boundary circle of a smooth disc is a part of it. -/
theorem subset_disc (h : IsSmoothDisc D C) : C ⊆ D := by
  obtain ⟨f, -, -, -, rfl, rfl⟩ := h
  exact image_mono sphere_subset_closedBall

/-- The meridian curves of a closed piece `H`: a curve on the boundary of `H` bounds a disc in the
interior of `H` exactly when it bounds a disc of `H` that meets the boundary only in the curve. -/
theorem boundsDiscIn_interior_iff {H : Set M} (hH : IsClosed H) (hC : C ⊆ frontier H) :
    BoundsDiscIn (interior H) C ↔ ∃ D ⊆ H, IsSmoothDisc D C ∧ D ∩ frontier H = C := by
  constructor
  · rintro ⟨D, hD, hDC⟩
    refine ⟨D, fun x hx => ?_, hD, Subset.antisymm (fun x hx => ?_)
      fun x hx => ⟨subset_disc hD hx, hC hx⟩⟩
    · by_cases h : x ∈ C
      · exact hH.frontier_subset (hC h)
      · exact interior_subset (hDC ⟨hx, h⟩)
    · by_contra h
      exact hx.2.2 (hDC ⟨hx.1, h⟩)
  · rintro ⟨D, hDH, hD, h⟩
    refine ⟨D, hD, fun x hx => ?_⟩
    by_contra hi
    exact hx.2 (h ▸ ⟨hx.1, subset_closure (hDH hx.1), hi⟩)

/-- The boundary circle of an essential disc of a piece bounds a disc in the interior. -/
theorem boundsDiscIn_of_isEssentialDiscIn {H : Set M} (h : IsEssentialDiscIn H D) :
    BoundsDiscIn (interior H) (D ∩ frontier H) :=
  ⟨D, h.1, fun x hx => by
    by_contra hi
    exact hx.2 ⟨hx.1, subset_closure (h.2.1 hx.1), hi⟩⟩

/-- A curve that bounds a smooth disc in `U` bounds a disc of `U ∪ C` in the topological sense. -/
theorem boundsDisk [T2Space M] (h : BoundsDiscIn U C) :
    Surface.BoundsDisk (X := ↥(U ∪ C)) (Subtype.val ⁻¹' C) := by
  obtain ⟨D, hD, hDU⟩ := h
  obtain ⟨f, ⟨W, -, hBW, hf⟩, hinj, -, rfl, rfl⟩ := hD
  have hmem : ∀ z : closedBall (0 : ℂ) 1, f z ∈ U ∪ f '' sphere 0 1 := fun z =>
    (em (f z ∈ f '' sphere 0 1)).elim Or.inr fun h => Or.inl (hDU ⟨mem_image_of_mem f z.2, h⟩)
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hc : Continuous fun z : closedBall (0 : ℂ) 1 =>
      (⟨f z, hmem z⟩ : ↥(U ∪ f '' sphere 0 1)) :=
    ((hf.continuousOn.mono hBW).domRestrict).subtype_mk _
  refine ⟨_, (hc.isClosedEmbedding fun a b hab =>
    Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab))).isEmbedding, ?_⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
  · rintro ⟨z, hz, hzx⟩
    exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, Subtype.ext hzx⟩

/-- A curve that winds once around the zeros of a complex function bounds no disc off these
zeros. -/
theorem not_boundsDiscIn_of_winding [T2Space M] {g : M → ℂ} (hg : Continuous g)
    (h₀ : ∀ x ∈ U ∪ C, g x ≠ 0) {γ : Circle → M} (hγ : Continuous γ) (hγC : range γ = C)
    (r : Circle → ℝ) (hr : ∀ u, 0 < r u) (h : ∀ u, g (γ u) = r u * u) : ¬ BoundsDiscIn U C :=
    fun hb => by
  have hmem : ∀ u, γ u ∈ U ∪ C := fun u => Or.inr (hγC ▸ mem_range_self u)
  refine not_boundsDisk_of_retraction
    (⟨fun u => ⟨γ u, hmem u⟩, hγ.subtype_mk _⟩ : C(Circle, ↥(U ∪ C)))
    (Circle.ofNonzero.comp ⟨fun x => ⟨g x, h₀ x x.2⟩,
      (hg.comp continuous_subtype_val).subtype_mk _⟩) (fun u => Circle.ext ?_) ?_ (boundsDisk hb)
  · show g (γ u) / ‖g (γ u)‖ = u
    have : (r u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr u).ne'
    rw [h, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hr u).le,
      mul_div_cancel_left₀ _ this]
  · ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact hγC.subset (mem_range_self u)
    · intro hx
      obtain ⟨u, hu⟩ := hγC.superset hx
      exact ⟨u, Subtype.ext hu⟩

/-- Curves that bound disjoint discs are disjoint, and each of them bounds a disc. -/
theorem of_boundDisjointDiscsIn {C : ι → Set M} (h : BoundDisjointDiscsIn U C) :
    (∀ i, BoundsDiscIn U (C i)) ∧ Pairwise fun i j => Disjoint (C i) (C j) := by
  obtain ⟨D, hD, hdisj⟩ := h
  exact ⟨fun i => ⟨D i, hD i⟩, fun i j hij =>
    (hdisj hij).mono (subset_disc (hD i).1) (subset_disc (hD j).1)⟩

/-- For a single curve the two notions agree. -/
theorem boundDisjointDiscsIn_single_iff :
    BoundDisjointDiscsIn U (fun _ : Unit => C) ↔ BoundsDiscIn U C :=
  ⟨fun h => (of_boundDisjointDiscsIn h).1 (), fun ⟨D, hD⟩ => ⟨fun _ => D, fun _ => hD,
    fun i j hij => (hij (Subsingleton.elim i j)).elim⟩⟩

/-- Curves that bound discs lying in disjoint sets bound disjoint discs. -/
theorem boundDisjointDiscsIn_of_disjoint {C W : ι → Set M}
    (hW : Pairwise fun i j => Disjoint (W i) (W j))
    (h : ∀ i, C i ⊆ W i ∧ BoundsDiscIn (U ∩ W i) (C i)) : BoundDisjointDiscsIn U C := by
  choose D hD using fun i => (h i).2
  have hDW : ∀ i, D i ⊆ W i := fun i x hx => (em (x ∈ C i)).elim (fun h' => (h i).1 h')
    fun h' => ((hD i).2 ⟨hx, h'⟩).2
  exact ⟨D, fun i => ⟨(hD i).1, (hD i).2.trans inter_subset_left⟩,
    fun i j hij => (hW hij).mono (hDW i) (hDW j)⟩

end General

/-- The round circles of a solid cylinder, at all heights, bound disjoint discs in its interior. -/
theorem boundDisjointDiscsIn_cylinder (c : ℝ) :
    BoundDisjointDiscsIn (interior (cylinder c)) fun h : ℝ => flat c h '' sphere 0 1 := by
  refine ⟨fun h => flat c h '' closedBall 0 1, fun h => ⟨isSmoothDisc_flat c h, ?_⟩,
    fun h k hhk => disjoint_left.2 ?_⟩
  · obtain ⟨hsub, hfr, -⟩ := flat_cylinder c h
    rw [← self_sdiff_frontier]
    exact fun x hx => ⟨hsub hx.1, fun h => hx.2 (hfr.subset ⟨hx.1, h⟩)⟩
  · rintro _ ⟨z, -, rfl⟩ ⟨w, -, hw⟩
    exact hhk (by simpa [flat, param] using (congrArg (fun q : E3 => q 2) hw).symm)

/-- A round circle of a solid cylinder bounds a disc in the interior of the cylinder. -/
theorem boundsDiscIn_cylinder (c h : ℝ) :
    BoundsDiscIn (interior (cylinder c)) (flat c h '' sphere 0 1) :=
  (of_boundDisjointDiscsIn (boundDisjointDiscsIn_cylinder c)).1 h

/-- A round circle of a solid cylinder bounds no disc outside. -/
theorem not_boundsDiscIn_outside (h : ℝ) :
    ¬ BoundsDiscIn (cylinder 0)ᶜ (flat 0 h '' sphere 0 1) := by
  have hs : ∀ z, shadow 0 (flat 0 h z) = z := fun z => by
    simp [shadow, flat, param, Complex.re_add_im]
  refine not_boundsDiscIn_of_winding (continuous_shadow 0) ?_
    (γ := fun u => flat 0 h u) ((flat_spec 0 h).1.continuous.comp continuous_subtype_val) ?_
    (fun _ => 1) (fun _ => one_pos) fun u => by simp [hs]
  · rintro x (hx | ⟨z, hz, rfl⟩) h0
    · rw [(frontier_cylinder 0).1] at hx
      exact hx (by simp [h0])
    · rw [hs] at h0
      simp [h0] at hz
  · ext x
    exact ⟨fun ⟨u, hu⟩ => ⟨u, mem_sphere_zero_iff_norm.2 u.norm_coe, hu⟩,
      fun ⟨z, hz, hx⟩ => ⟨⟨z, hz⟩, hx⟩⟩

/-- Each of the two curves of the Hopf link bounds a disc of space. -/
theorem boundsDiscIn_hopfLink (i : Fin 2) :
    BoundsDiscIn univ (![upright '' sphere 0 1, flat 0 0 '' sphere 0 1] i) := by
  fin_cases i
  · exact ⟨_, isSmoothDisc_upright, subset_univ _⟩
  · exact ⟨_, isSmoothDisc_flat 0 0, subset_univ _⟩

/-- The two curves of the Hopf link bound no disjoint discs of space. -/
theorem not_boundDisjointDiscsIn_hopfLink :
    ¬ BoundDisjointDiscsIn univ ![upright '' sphere 0 1, flat 0 0 '' sphere 0 1] := by
  rintro ⟨D, hD, hdisj⟩
  have h01 : Disjoint (D 0) (D 1) := hdisj (by decide)
  refine not_boundsDiscIn_of_winding (U := (flat 0 0 '' sphere 0 1)ᶜ) continuous_linking
    (fun x hx h0 => ?_) continuous_angular range_angular _
    (fun u => div_pos (by norm_num) (denominator_pos u)) linking_angular
    ⟨D 0, (hD 0).1, fun x hx h => disjoint_left.1 h01 hx.1 (subset_disc (hD 1).1 h)⟩
  have h := (linking_eq_zero_iff x).1 h0
  exact hx.elim (fun h' => h' h) fun h' => disjoint_left.1 disjoint_circles h' h

end Published2.BoundingDiscsTests

import Canon.Lemmas.Manifold3.UnknotDiagram
import Canon.Manifold3.KnotDiagram
import Canon.Published2.TangleDiagram.Embedded
import Canon.Published3.Manifold3.BoundaryParallelArc

/-!
# Tests for `Published3.IsBoundaryParallelArc`

* Properties: a boundary-parallel arc is an embedded arc of the handlebody that meets the surface
  exactly in its two ends, and its ends are the ends of an embedded arc of the surface that misses
  the given set; the notion is invariant under homeomorphisms of the ambient space.
* Link: the part in a handlebody of a knot that is given by a Heegaard diagram consists of disjoint
  arcs that are parallel to arcs of the Heegaard surface off the circles of that handlebody.
* Example and non-example, for the splitting of the 3-sphere into two hemispheres: half of a great
  circle is parallel to an arc of the equatorial sphere on one side of the great circle, but not to
  an arc off a great circle of the equatorial sphere that separates its ends.
* Example, for a surface: a diameter of the unit disc.
* Link, for a surface: an arc that is parallel to the boundary in the complement of the other
  components of a tangle diagram is a trivial arc of the diagram.
-/

namespace Published3

namespace BoundaryParallelArcSanity

open Set Metric Topology Manifold3 Manifold3.UnknotDiagram
open scoped Manifold

section General

variable {M : Type*} [TopologicalSpace M] {H S C a : Set M}

/-- The point of the unit circle at the angle `σ π t`. -/
private noncomputable def angle (σ : ℝ) (t : unitInterval) : closedBall (0 : ℂ) 1 :=
  ⟨Circle.exp (σ * (Real.pi * t)), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩

private theorem angle_re (σ : ℝ) (t : unitInterval) :
    (angle σ t : ℂ).re = Real.cos (σ * (Real.pi * t)) := by
  rw [angle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

private theorem angle_im (σ : ℝ) (t : unitInterval) :
    (angle σ t : ℂ).im = Real.sin (σ * (Real.pi * t)) := by
  rw [angle, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

private theorem norm_angle (σ : ℝ) (t : unitInterval) : ‖(angle σ t : ℂ)‖ = 1 :=
  Circle.norm_coe _

private theorem mul_mem_Icc (t : unitInterval) : Real.pi * t ∈ Icc 0 Real.pi :=
  ⟨mul_nonneg Real.pi_pos.le t.2.1, mul_le_of_le_one_right Real.pi_pos.le t.2.2⟩

private theorem isEmbedding_angle {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : IsEmbedding (angle σ) := by
  have hc : Continuous (angle σ) := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  refine (hc.isClosedEmbedding fun s t h => ?_).isEmbedding
  have h1 : Real.cos (Real.pi * s) = Real.cos (Real.pi * t) := by
    have h2 := congrArg (fun x : closedBall (0 : ℂ) 1 => (x : ℂ).re) h
    simp only [angle_re] at h2
    rcases hσ with rfl | rfl <;> simpa using h2
  exact Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero
    (Real.injOn_cos (mul_mem_Icc s) (mul_mem_Icc t) h1))

private theorem range_angle {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    range (angle σ) = {x : closedBall (0 : ℂ) 1 | ‖(x : ℂ)‖ = 1 ∧ 0 ≤ σ * (x : ℂ).im} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨norm_angle σ t, ?_⟩
    rw [angle_im]
    have := Real.sin_nonneg_of_mem_Icc (mul_mem_Icc t)
    rcases hσ with rfl | rfl <;> simpa using this
  · rintro ⟨h1, h2⟩
    have h3 : (x : ℂ).re ^ 2 + (x : ℂ).im ^ 2 = 1 := by
      rw [re_sq_add_im_sq, h1, one_pow]
    have h4 : -1 ≤ (x : ℂ).re := by nlinarith [sq_nonneg (x : ℂ).im]
    have h5 : (x : ℂ).re ≤ 1 := by nlinarith [sq_nonneg (x : ℂ).im]
    have ht : Real.arccos (x : ℂ).re / Real.pi ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
        (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩
    have h6 : Real.pi * (Real.arccos (x : ℂ).re / Real.pi) = Real.arccos (x : ℂ).re :=
      mul_div_cancel₀ _ Real.pi_ne_zero
    have h7 : √(1 - (x : ℂ).re ^ 2) = σ * (x : ℂ).im := by
      have h8 : 1 - (x : ℂ).re ^ 2 = (σ * (x : ℂ).im) ^ 2 := by
        rcases hσ with rfl | rfl <;> linarith
      rw [h8, Real.sqrt_sq h2]
    refine ⟨⟨_, ht⟩, Subtype.ext (Complex.ext ?_ ?_)⟩
    · rw [angle_re]
      rcases hσ with rfl | rfl <;> simp [h6, Real.cos_arccos h4 h5]
    · rw [angle_im]
      rcases hσ with rfl | rfl <;> simp [h6, Real.sin_arccos, h7]

private theorem eq_zero_or_eq_one {t : unitInterval} (h : Real.sin (Real.pi * t) ≤ 0) :
    t = 0 ∨ t = 1 := by
  by_contra h1
  rw [not_or] at h1
  have h2 : (0 : ℝ) < t := unitInterval.pos_iff_ne_zero.2 h1.1
  have h3 : (t : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h1.2
  exact absurd h (not_le.2 (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h2)
    (mul_lt_of_lt_one_right Real.pi_pos h3)))

/-- Property. A boundary-parallel arc is an embedded arc of the handlebody that meets the surface
exactly in its two ends. -/
theorem exists_isEmbedding (h : IsBoundaryParallelArc H S C a) :
    a ⊆ H ∧ ∃ γ : unitInterval → M, IsEmbedding γ ∧ range γ = a ∧
      ∀ t, γ t ∈ S ↔ t = 0 ∨ t = 1 := by
  obtain ⟨D, hD, hH, hS, -, rfl⟩ := h
  refine ⟨(image_subset_range _ _).trans hH, D ∘ angle (-1),
    hD.comp (isEmbedding_angle (Or.inr rfl)), ?_, fun t => ?_⟩
  · rw [range_comp, range_angle (Or.inr rfl)]
    simp
  · rw [Function.comp_apply, hS, angle_im]
    constructor
    · rintro ⟨-, h1⟩
      rw [neg_one_mul, Real.sin_neg] at h1
      exact eq_zero_or_eq_one (by linarith)
    · rintro (rfl | rfl) <;> simp [norm_angle]

/-- Property. The two ends of a boundary-parallel arc are also the ends of an embedded arc of the
surface that misses the given set. -/
theorem exists_isEmbedding_surface (h : IsBoundaryParallelArc H S C a) :
    ∃ δ : unitInterval → M, IsEmbedding δ ∧ range δ ⊆ S \ C ∧ a ∩ S = {δ 0, δ 1} := by
  obtain ⟨D, hD, hH, hS, hC, rfl⟩ := h
  refine ⟨D ∘ angle 1, hD.comp (isEmbedding_angle (Or.inl rfl)), ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    have h1 : D (angle 1 t) ∈ S := by
      rw [hS, angle_im, one_mul]
      exact ⟨norm_angle 1 t, Real.sin_nonneg_of_mem_Icc (mul_mem_Icc t)⟩
    exact ⟨h1, fun h2 => disjoint_left.1 hC ⟨mem_range_self _, h1⟩ h2⟩
  · ext y
    constructor
    · rintro ⟨⟨x, ⟨h1, h2⟩, rfl⟩, h3⟩
      have h4 : x ∈ range (angle 1) := by
        rw [range_angle (Or.inl rfl), mem_ofPred_eq, one_mul]
        exact (hS x).1 h3
      obtain ⟨t, rfl⟩ := h4
      rw [angle_im, one_mul] at h2
      rcases eq_zero_or_eq_one h2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨mem_image_of_mem D (by simp [angle_im, norm_angle]),
          (hS _).2 (by simp [angle_im, norm_angle])⟩
      · exact ⟨mem_image_of_mem D (by simp [angle_im, norm_angle]),
          (hS _).2 (by simp [angle_im, norm_angle])⟩

/-- Property. A homeomorphism of the ambient space takes boundary-parallel arcs to
boundary-parallel arcs. -/
theorem isBoundaryParallelArc_image {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N)
    (h : IsBoundaryParallelArc H S C a) :
    IsBoundaryParallelArc (e '' H) (e '' S) (e '' C) (e '' a) := by
  obtain ⟨D, hD, hH, hS, hC, rfl⟩ := h
  refine ⟨e ∘ D, e.isEmbedding.comp hD, ?_, fun x => ?_, ?_, image_comp e D _⟩
  · rw [range_comp]
    exact image_mono hH
  · rw [Function.comp_apply, e.injective.mem_set_image]
    exact hS x
  · rw [range_comp, ← image_inter e.injective, disjoint_image_iff e.injective]
    exact hC

end General

/-- Link. If a knot is given by a Heegaard diagram with basepoints, then its part in the first
handlebody consists of disjoint arcs that are parallel to arcs of the Heegaard surface off the
circles of that handlebody. -/
theorem exists_arcs_of_isKnotDiagram {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ E B} {M : Type*} [TopologicalSpace M]
    [ChartedSpace B M] [T2Space M] {g k : ℕ} {H₁ H₂ : Set M}
    {α β : Fin (g + k - 1) → Circle → M} {w z : Fin k → M} {K : Knot.Link I M 1}
    (h : IsKnotDiagram g k H₁ H₂ α β w z K) :
    ∃ a : Fin k → Set M, (∀ i, IsBoundaryParallelArc H₁ (H₁ ∩ H₂) (circleSet α) (a i)) ∧
      (Pairwise fun i j => Disjoint (a i) (a j)) ∧ K.carrier ∩ H₁ = ⋃ i, a i := by
  obtain ⟨D, hD, hdis, hS, hK, hcov⟩ := h.lower_arcs
  refine ⟨fun i => D i '' {x | ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0}, fun i => ⟨D i, (hD i).1,
    (hD i).2.trans sdiff_subset, fun x => ?_, ?_, rfl⟩, fun i j hij => ?_, ?_⟩
  · rw [← hS i x]
    exact and_iff_right ((hD i).2 (mem_range_self x)).1
  · exact disjoint_left.2 fun y hy => ((hD i).2 hy.1).2
  · exact (hdis hij).mono (image_subset_range _ _) (image_subset_range _ _)
  · ext y
    constructor
    · intro hy
      obtain ⟨i, x, rfl⟩ := mem_iUnion.1 (hcov hy)
      exact mem_iUnion.2 ⟨i, mem_image_of_mem _ ((hK i x).1 hy.1)⟩
    · intro hy
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      exact ⟨(hK i x).2 hx, ((hD i).2 (mem_range_self x)).1⟩

/-- Example. The half of the great circle `(cos t, sin t, 0, 0)` of the 3-sphere in the hemisphere
`0 ≤ x₁` is parallel to an arc of the equatorial sphere `x₁ = 0` in the region `0 ≤ x₂`. -/
theorem isBoundaryParallelArc_unknot :
    IsBoundaryParallelArc lower (lower ∩ upper) {x | x.1 2 < 0} (unknot.carrier ∩ lower) := by
  refine ⟨disc 1 (one_pow 2), isEmbedding_disc _ _, range_subset_iff.2 disc_one_mem_lower,
    fun x => ?_, ?_, ?_⟩
  · rw [← disc_one_mem_upper_iff]
    exact and_iff_right (disc_one_mem_lower x)
  · refine disjoint_left.2 ?_
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    rw [mem_ofPred_eq, not_lt, coe_disc, discVec_two]
    have h1 := ((disc_one_mem_upper_iff x).1 hx.2).2
    exact div_nonneg (add_nonneg (rad_nonneg _) h1) (nrm_pos _).le
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(disc_mem_carrier_iff _ _ x).2 hx, disc_one_mem_lower x⟩
    · rintro ⟨hy, hl⟩
      obtain ⟨x, rfl⟩ := exists_disc_eq 1 (one_pow 2) hy
        (by rw [one_mul]; exact (mem_lower_iff y).1 hl)
      exact mem_image_of_mem _ ((disc_mem_carrier_iff _ _ x).1 hy)

/-- Non-example. The same half circle is not parallel to an arc of the equatorial sphere off the
great circle `x₀ = x₁ = 0`, which separates its ends on that sphere. -/
theorem not_isBoundaryParallelArc_unknot :
    ¬ IsBoundaryParallelArc lower (lower ∩ upper) {x | x.1 0 = 0 ∧ x.1 1 = 0}
      (unknot.carrier ∩ lower) := by
  intro h
  obtain ⟨δ, hδ, h1, h2⟩ := exists_isEmbedding_surface h
  have h3 : ∀ {p}, p ∈ unknot.carrier ∩ (lower ∩ upper) → ∃ t, δ t = p := by
    intro p hp
    have h4 : p ∈ ({δ 0, δ 1} : Set _) := h2 ▸ ⟨⟨hp.1, hp.2.1⟩, hp.2⟩
    rcases h4 with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  rw [carrier_inter] at h3
  obtain ⟨s, hs⟩ := h3 (Or.inl rfl)
  obtain ⟨t, ht⟩ := h3 (Or.inr rfl)
  have hc : Continuous fun u => (δ u : EuclideanSpace ℝ (Fin 4)) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp
      (continuous_subtype_val.comp hδ.continuous)
  obtain ⟨u, hu⟩ : (0 : ℝ) ∈ range fun u => (δ u : EuclideanSpace ℝ (Fin 4)) 0 := by
    refine mem_range_of_exists_le_of_exists_ge hc ⟨s, ?_⟩ ⟨t, ?_⟩
    · rw [hs, wPt, coe_unknot]
      simp
    · rw [ht, zPt, coe_unknot]
      simp
  obtain ⟨h4, h5⟩ := h1 (mem_range_self u)
  exact h5 ⟨hu, le_antisymm ((mem_upper_iff _).1 h4.2) ((mem_lower_iff _).1 h4.1)⟩

/-- Example. For a surface and its boundary circles the notion says that the arc cuts off a disc:
the diameter of the unit disc is parallel to an arc of the unit circle. -/
theorem isBoundaryParallelArc_diameter :
    IsBoundaryParallelArc (closedBall (0 : ℂ) 1) (sphere 0 1) ∅ {z | ‖z‖ ≤ 1 ∧ z.im = 0} := by
  have hx : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ).im ^ 2 ≤ 1 - (x : ℂ).re ^ 2 := fun x => by
    have h1 := mem_closedBall_zero_iff.1 x.2
    have h2 := Complex.sq_norm_sub_sq_re (x : ℂ)
    nlinarith [norm_nonneg (x : ℂ)]
  have hs : ∀ x : closedBall (0 : ℂ) 1, √(1 - (x : ℂ).re ^ 2) ^ 2 = 1 - (x : ℂ).re ^ 2 :=
    fun x => Real.sq_sqrt ((sq_nonneg _).trans (hx x))
  have ha : ∀ x : closedBall (0 : ℂ) 1, |(x : ℂ).im| ≤ √(1 - (x : ℂ).re ^ 2) := fun x =>
    Real.abs_le_sqrt (hx x)
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    linarith [Complex.sq_norm_sub_sq_re z]
  have h1 : ∀ z : ℂ, ‖z‖ ^ 2 = 1 ↔ ‖z‖ = 1 := fun z =>
    pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero
  let D : closedBall (0 : ℂ) 1 → ℂ := fun x =>
    ⟨(x : ℂ).re, ((x : ℂ).im + √(1 - (x : ℂ).re ^ 2)) / 2⟩
  have hc : Continuous D := by
    refine Complex.equivRealProdCLM.symm.continuous.comp (f := fun x : closedBall (0 : ℂ) 1 =>
      ((x : ℂ).re, ((x : ℂ).im + √(1 - (x : ℂ).re ^ 2)) / 2)) ?_
    fun_prop
  refine ⟨D, (hc.isClosedEmbedding fun x y (h : D x = D y) => ?_).isEmbedding, ?_, fun x => ?_,
    disjoint_empty _, ?_⟩
  · have h2 : (D x).re = (D y).re := by rw [h]
    change (x : ℂ).re = (y : ℂ).re at h2
    have h3 : (D x).im = (D y).im := by rw [h]
    change ((x : ℂ).im + √(1 - (x : ℂ).re ^ 2)) / 2 =
      ((y : ℂ).im + √(1 - (y : ℂ).re ^ 2)) / 2 at h3
    rw [h2] at h3
    exact Subtype.ext (Complex.ext h2 (by linarith))
  · rintro _ ⟨x, rfl⟩
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), hn]
    have h2 := abs_le.1 (ha x)
    change (x : ℂ).re ^ 2 + (((x : ℂ).im + √(1 - (x : ℂ).re ^ 2)) / 2) ^ 2 ≤ 1
    nlinarith [hs x]
  · rw [mem_sphere_zero_iff_norm, ← h1, ← h1, hn, hn]
    change (x : ℂ).re ^ 2 + (((x : ℂ).im + √(1 - (x : ℂ).re ^ 2)) / 2) ^ 2 = 1 ↔ _
    have h2 := abs_le.1 (ha x)
    have h3 := hs x
    constructor
    · intro h
      have h4 : (x : ℂ).im = √(1 - (x : ℂ).re ^ 2) := by
        nlinarith [Real.sqrt_nonneg (1 - (x : ℂ).re ^ 2)]
      rw [h4, h3]
      exact ⟨by ring, Real.sqrt_nonneg _⟩
    · rintro ⟨h, h0⟩
      have h4 : √(1 - (x : ℂ).re ^ 2) = (x : ℂ).im := by
        rw [← Real.sqrt_sq h0]
        congr 1
        linarith
      rw [h4]
      linarith [show (((x : ℂ).im + (x : ℂ).im) / 2) = (x : ℂ).im by ring,
        show (((x : ℂ).im + (x : ℂ).im) / 2) ^ 2 = (x : ℂ).im ^ 2 by ring]
  · ext z
    constructor
    · rintro ⟨x, ⟨h, h0⟩, rfl⟩
      have h4 : √(1 - (x : ℂ).re ^ 2) = -(x : ℂ).im := by
        rw [← Real.sqrt_sq (neg_nonneg.2 h0)]
        congr 1
        have := (h1 x).2 h
        rw [hn] at this
        linarith
      have h5 : (D x).im = 0 := by
        change ((x : ℂ).im + √(1 - (x : ℂ).re ^ 2)) / 2 = 0
        rw [h4]
        ring
      refine ⟨?_, h5⟩
      rw [← sq_le_one_iff₀ (norm_nonneg _), hn, h5]
      change (x : ℂ).re ^ 2 + 0 ^ 2 ≤ 1
      nlinarith [hx x, sq_nonneg (x : ℂ).im]
    · rintro ⟨hz, h0⟩
      rw [← sq_le_one_iff₀ (norm_nonneg _), hn, h0] at hz
      have h2 : 0 ≤ 1 - z.re ^ 2 := by linarith
      have h3 : ‖(⟨z.re, -√(1 - z.re ^ 2)⟩ : ℂ)‖ = 1 := by
        rw [← h1, hn]
        change z.re ^ 2 + (-√(1 - z.re ^ 2)) ^ 2 = 1
        rw [neg_sq, Real.sq_sqrt h2]
        ring
      refine ⟨⟨⟨z.re, -√(1 - z.re ^ 2)⟩, mem_closedBall_zero_iff.2 h3.le⟩, ⟨h3, ?_⟩, ?_⟩
      · exact neg_nonpos.2 (Real.sqrt_nonneg _)
      · refine Complex.ext rfl ?_
        change (-√(1 - z.re ^ 2) + √(1 - z.re ^ 2)) / 2 = z.im
        rw [h0]
        ring

/-- Link. If an arc of a surface is parallel to the boundary in the complement of the set `R`, which
the other components of a tangle diagram cover, then it is a trivial arc of the diagram. -/
theorem isTrivialArc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Type*}
    [TopologicalSpace B] {I : ModelWithCorners ℝ E B} {F : Type*} [TopologicalSpace F]
    [ChartedSpace B F] {R : Set F} {γ : unitInterval → F} (hγ : Continuous γ)
    (h0 : γ 0 ∈ I.boundary F) (h1 : γ 1 ∈ I.boundary F)
    (h : IsBoundaryParallelArc Rᶜ (I.boundary F) ∅ (range γ)) :
    Published2.TangleDiagram.IsTrivialArc I R γ := by
  obtain ⟨D, hD, hR, hb, -, ha⟩ := h
  choose g hg hgγ using fun t => ha.superset (mem_range_self t)
  have hgc : Continuous g := hD.continuous_iff.2 (by simpa [Function.comp_def, hgγ] using hγ)
  have hup : ∀ t, γ t ∈ I.boundary F → ∃ s, angle 1 s = g t := fun t ht => by
    have h2 : g t ∈ range (angle 1) := by
      rw [range_angle (Or.inl rfl), mem_ofPred_eq, one_mul]
      exact (hb _).1 (hgγ t ▸ ht)
    exact h2
  obtain ⟨s₀, hs₀⟩ := hup 0 h0
  obtain ⟨s₁, hs₁⟩ := hup 1 h1
  have hF : Continuous fun z => (⟨D z, hR (mem_range_self z)⟩ : ↥Rᶜ) :=
    hD.continuous.subtype_mk _
  have : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  let δ := PathConnectedSpace.somePath s₀ s₁
  let P : Path (g 0) (g 1) := ⟨⟨g, hgc⟩, rfl, rfl⟩
  let Q : Path (g 0) (g 1) :=
    (δ.map (isEmbedding_angle (Or.inl rfl)).continuous).cast hs₀.symm hs₁.symm
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have hmem : ∀ s, D (angle 1 s) ∈ I.boundary F := fun s => by
    rw [hb, angle_im, one_mul]
    exact ⟨norm_angle 1 s, Real.sin_nonneg_of_mem_Icc (mul_mem_Icc s)⟩
  refine ⟨_, _, P.map hF, Q.map hF, hgγ, (SimplyConnectedSpace.paths_homotopic P Q).map ⟨_, hF⟩,
    D (angle 1 0), fun t => ?_⟩
  exact (isPreconnected_range (hD.continuous.comp
    (isEmbedding_angle (Or.inl rfl)).continuous)).subset_connectedComponentIn ⟨0, rfl⟩
      (range_subset_iff.2 hmem) ⟨δ t, rfl⟩

end BoundaryParallelArcSanity

end Published3

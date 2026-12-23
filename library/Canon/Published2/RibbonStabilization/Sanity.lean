import Canon.Lemmas.RibbonGraph.EvalLaws.ChordCurve
import Canon.Lemmas.RibbonGraph.EvalLaws.ErasureDiamond
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCouponExists
import Canon.Published2.RibbonStabilization
import Canon.Published2.RibbonValue.Sanity
import Mathlib.Analysis.Calculus.Darboux

/-!
# Tests of the stabilization of coloured ribbon graphs

* `isStabilization_iff`: a stabilization is undone by erasing the new coupon, and the insertion of a
  coupon that can be erased is a stabilization.
* `exists_isStabilization`: near every interior point of a ribbon a coupon can be inserted.
* `isValue_iff`: a stabilization has the same value in a ribbon category.
* `coupons_eq`: a stabilization has one more coupon; so a ribbon graph is not a stabilization of
  itself.
* `exists_eq_id`: a coupon that is not one of the given ribbon graph is coloured by an identity.
-/

namespace Published2.RibbonStabilizationSanity

open CategoryTheory RibbonGraphB RibbonGraphB.Diagram Set RibbonStabilization
open scoped Topology ContDiff

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
  {D D' : Diagram A B}

/-- A chord of the unit square is a straight line. -/
private theorem chord_image (x₀ x₁ : ℝ) : chord x₀ x₁ '' Icc 0 1 = segment ℝ (x₀, 0) (x₁, 1) := by
  rw [segment_eq_image_lineMap]
  congr 1
  ext v <;> simp [chord, AffineMap.lineMap_apply, add_comm]

/-- The inner points of a chord of the unit square. -/
private theorem chord_image_Ioo (x₀ x₁ : ℝ) :
    chord x₀ x₁ '' Ioo 0 1 = openSegment ℝ (x₀, 0) (x₁, 1) := by
  rw [openSegment_eq_image_lineMap]
  congr 1
  ext v <;> simp [chord, AffineMap.lineMap_apply, add_comm]

/-- The elements of the figure of a ribbon graph at a point of a ribbon. -/
private theorem eq_of_fst_eq {r : Fin D.graph.ribbons} {s : ℝ}
    (hs : D.graph.annular r = false → s ∈ Icc (0 : ℝ) 1)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.strandFigure)
    (h : z.1 = D.strand r s) :
    z.2.2.2 = D.colouring.ribbon r ∧
      ∃ α > 0, z.2.1 = (α * outward (D.graph.dir r)) • deriv (D.strand r) s := by
  obtain ⟨r', s', hs', α, hα, β, hβ, c, rfl⟩ := hz
  obtain ⟨rfl, h0, h1⟩ := D.eq_of_strand_eq_strand (fun _ => hs') hs h
  obtain ⟨n, hn, rfl⟩ : ∃ n : ℤ, (D.graph.annular r' = false → n = 0) ∧ s = s' + n := by
    cases hr : D.graph.annular r'
    · exact ⟨0, fun _ => rfl, by simp [h0 hr]⟩
    · obtain ⟨n, hn⟩ := h1 hr
      exact ⟨n, by simp, hn⟩
  obtain ⟨-, e2, e3⟩ := D.strand_add_intCast' hn s'
  rw [e2]
  exact ⟨rfl, α, hα, rfl⟩

/-- An arc of space without double points that lies on the ribbons of a ribbon graph runs along one
ribbon. -/
private theorem exists_lift {η : ℝ → ℝ × ℝ × ℝ} (hηs : ContDiff ℝ ∞ η) (hηi : InjOn η (Icc 0 1))
    (hη : ∀ v ∈ Icc (0 : ℝ) 1, ∃ z ∈ D.strandFigure, z.1 = η v) :
    ∃ (r : Fin D.graph.ribbons) (t : ℝ → ℝ), ContDiff ℝ ∞ t ∧ ∀ v ∈ Icc (0 : ℝ) 1,
      (D.graph.annular r = false → t v ∈ Icc (0 : ℝ) 1) ∧ η v = D.strand r (t v) := by
  obtain ⟨r, hr⟩ := exists_range_subset_of_pairwise_disjoint (X := Icc (0 : ℝ) 1)
    D.isClosed_image_strand (fun _ _ => D.disjoint_image_strand) (γ := fun v => η v)
    (hηs.continuous.comp continuous_subtype_val) (by
      rintro _ ⟨v, rfl⟩
      obtain ⟨_, ⟨r, s, hs, α, -, β, -, γ, rfl⟩, e⟩ := hη v v.2
      exact mem_iUnion.2 ⟨r, s, hs, e⟩)
  have hr' : ∀ v ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, η v = D.strand r s := fun v hv => by
    obtain ⟨s, hs, e⟩ := hr (mem_range_self ⟨v, hv⟩)
    exact ⟨s, hs, e.symm⟩
  cases har : D.graph.annular r
  · choose! u₀ hu₀ using hr'
    obtain ⟨u, hu, huu₀⟩ := exists_contDiff_eqOn_of_comp_eq (D.strand_contDiff r) hηs
      (D.injOn_strand har) (fun v hv => D.deriv_strand_ne_zero r hv) one_pos hu₀
    refine ⟨r, u, hu, fun v hv => ?_⟩
    rw [huu₀ hv]
    exact ⟨fun _ => (hu₀ v hv).1, (hu₀ v hv).2⟩
  · -- a parameter of the annulus off the arc
    have hγ := (D.strand_contDiff r).continuous
    obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := not_subset.1 (not_range_subset_image_Icc
      hηs.continuous.continuousOn hηi hγ (D.annular_periodic r har).1
      fun _ _ => D.exists_int_of_strand_eq har)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hγ.continuousAt.preimage_mem_nhds
      ((isCompact_Icc.image hηs.continuous).isClosed.isOpen_compl.mem_nhds ht₀))
    set δ := min ε (1 / 2) with hδ
    have hδ0 : 0 < δ := lt_min hε (by norm_num)
    have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
    have hoff {s : ℝ} (h : |s| < δ) : D.strand r (t₀ + s) ∉ η '' Icc 0 1 :=
      hball (by simpa [Real.dist_eq] using h.trans_le (min_le_left _ _))
    have hr'' : ∀ v ∈ Icc (0 : ℝ) 1, ∃ θ ∈ Icc (0 : ℝ) 1,
        η v = D.strand r (t₀ + δ / 2 + θ * (1 - δ)) := by
      intro v hv
      obtain ⟨s, -, e⟩ := hr' v hv
      obtain ⟨n, hn⟩ := exists_fract_eq (s - t₀)
      have e' : D.strand r (t₀ + (s - t₀ + n)) = η v := by
        rw [e, ← D.strand_add_intCast har s n]
        congr 1
        ring
      have h1 : δ ≤ s - t₀ + n := by
        by_contra h
        exact hoff (abs_lt.2 ⟨by linarith [hn.1], not_le.1 h⟩) (e' ▸ mem_image_of_mem _ hv)
      have h2 : s - t₀ + n ≤ 1 - δ := by
        by_contra h
        refine hoff (s := s - t₀ + n - 1) (abs_lt.2 ⟨by linarith, by linarith [hn.2]⟩) ?_
        have e1 := D.strand_add_intCast har (t₀ + (s - t₀ + n - 1)) 1
        rw [← e1, show t₀ + (s - t₀ + n - 1) + ((1 : ℤ) : ℝ) = t₀ + (s - t₀ + n) by push_cast; ring,
          e']
        exact mem_image_of_mem _ hv
      have h3 : 0 < 1 - δ := by linarith
      refine ⟨(s - t₀ + n - δ / 2) / (1 - δ), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith) h3.le
      · rw [div_le_one h3]
        linarith
      · rw [← e', div_mul_cancel₀ _ h3.ne']
        congr 1
        ring
    choose! u₀ hu₀ using hr''
    have hδ2 : 0 < 1 - δ := by linarith
    have hcs : ContDiff ℝ ∞ fun θ => D.strand r (t₀ + δ / 2 + θ * (1 - δ)) :=
      (D.strand_contDiff r).comp (contDiff_const.add (contDiff_id.mul contDiff_const))
    have hcd (θ : ℝ) : HasDerivAt (fun θ => D.strand r (t₀ + δ / 2 + θ * (1 - δ)))
        ((1 - δ) • deriv (D.strand r) (t₀ + δ / 2 + θ * (1 - δ))) θ := by
      refine ((D.strand_contDiff r).differentiable (by simp) _).hasDerivAt.scomp θ ?_
      simpa using ((hasDerivAt_id θ).mul_const (1 - δ)).const_add (t₀ + δ / 2)
    obtain ⟨u, hu, huu₀⟩ := exists_contDiff_eqOn_of_comp_eq hcs hηs (fun θ hθ θ' hθ' e => by
        obtain ⟨n, hn⟩ := D.exists_int_of_strand_eq har e
        have h1 : (n : ℝ) = (θ' - θ) * (1 - δ) := by linarith
        have h2 : |(n : ℝ)| < 1 := by
          rw [h1, abs_lt]
          constructor <;> nlinarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
        have h3 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
        rw [h3, Int.cast_zero, eq_comm, mul_eq_zero, or_iff_left hδ2.ne', sub_eq_zero] at h1
        exact h1.symm) (fun θ _ e => by
        rw [(hcd θ).deriv, smul_eq_zero, or_iff_right hδ2.ne'] at e
        exact (D.framing_independent' (s := t₀ + δ / 2 + θ * (1 - δ))
          fun h => by simp [har] at h).ne_zero 0 e) one_pos hu₀
    refine ⟨r, fun v => t₀ + δ / 2 + u v * (1 - δ),
      contDiff_const.add (hu.mul contDiff_const), fun v hv => ⟨fun h => by simp [har] at h, ?_⟩⟩
    simp only [huu₀ hv]
    exact (hu₀ v hv).2

/-- A stabilization is undone by erasing the new coupon. -/
private theorem exists_isErasure (h : IsStabilization D D') :
    ∃ c x₀ x₁, D'.IsErasure c x₀ x₁ D := by
  obtain ⟨c, X, x₀, x₁, hseg, hfront, hS, hC⟩ := h
  have hmem {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : chord x₀ x₁ v ∈ unitSquare ∧
      ∃ z ∈ D.strandFigure, z.1 = D'.plaque c (chord x₀ x₁ v) :=
    (hseg.symm ▸ chord_image x₀ x₁ ▸ mem_image_of_mem _ hv :)
  have hinj : InjOn (D'.plaque c) unitSquare := fun q hq q' hq' e =>
    (D'.plaque_injective c c q q' hq hq' e).2
  have hopen : D'.plaque c '' openSegment ℝ (x₀, 0) (x₁, 1) =
      (fun v => D'.plaque c (chord x₀ x₁ v)) '' Ioo 0 1 := by
    rw [← chord_image_Ioo, image_image]
  have hsub {z} (hz : z ∈ D'.strandFigure) : z ∈ D.strandFigure ∧
      z.1 ∉ D'.plaque c '' openSegment ℝ (x₀, 0) (x₁, 1) := by rwa [hS] at hz
  -- the two feet
  have hfoot (top : Bool) : ∃ z ∈ D'.figure.1, z.1 = D'.plaque c (chord x₀ x₁ (level top)) := by
    obtain ⟨hq, z, hz, e⟩ := hmem (level_mem top)
    refine ⟨z, (hS.symm ▸ ⟨hz, ?_⟩ : z ∈ D'.strandFigure), e⟩
    rw [hopen]
    rintro ⟨v, hv, e'⟩
    have h1 := chord_injective x₀ x₁ (hinj (hmem (Ioo_subset_Icc_self hv)).1 hq (e'.trans e))
    subst h1
    cases top
    · exact hv.1.ne rfl
    · exact hv.2.ne rfl
  have hx (top : Bool) : (if top then x₁ else x₀) ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨_, ⟨r', s', hs', _, -, _, -, _, rfl⟩, e⟩ := hfoot top
    obtain ⟨i, top', hl, rfl, ht⟩ := D'.strand_plaque r' c s' _ hs' (hmem (level_mem top)).1 e
    obtain ⟨x', hx', hleg⟩ := D'.exists_isLegAt hl
    have h1 := hinj (hmem (level_mem top)).1 (mem_unitSquare_level hx' top')
      (e.symm.trans hleg.1)
    rw [chord_level] at h1
    have h2 : (if top then x₁ else x₀) = x' := congrArg Prod.fst h1
    rwa [h2]
  -- the ribbon on the chord
  have hηs : ContDiff ℝ ∞ fun v => D'.plaque c (chord x₀ x₁ v) :=
    (D'.plaque_contDiff c).comp (contDiff_chord _ _)
  obtain ⟨r, t, hts, ht⟩ := exists_lift hηs (fun v hv v' hv' e =>
    chord_injective x₀ x₁ (hinj (hmem hv).1 (hmem hv').1 e)) fun v hv => (hmem hv).2
  have htd : Differentiable ℝ t := hts.differentiable (by simp)
  have hd : ∀ v ∈ Icc (0 : ℝ) 1, (x₁ - x₀) • fderiv ℝ (D'.plaque c) (chord x₀ x₁ v) (1, 0) +
      fderiv ℝ (D'.plaque c) (chord x₀ x₁ v) (0, 1) = deriv t v • deriv (D.strand r) (t v) := by
    intro v hv
    have h1 : HasDerivWithinAt (fun v => D'.plaque c (chord x₀ x₁ v))
        (fderiv ℝ (D'.plaque c) (chord x₀ x₁ v) (x₁ - x₀, 1)) (Icc 0 1) v :=
      (((D'.plaque_contDiff c).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt v
        (hasDerivAt_chord _ _ v)).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun v => D'.plaque c (chord x₀ x₁ v))
        (deriv t v • deriv (D.strand r) (t v)) (Icc 0 1) v :=
      (((D.strand_contDiff r).differentiable (by simp) _).hasDerivAt.scomp v
        (htd v).hasDerivAt).hasDerivWithinAt.congr (fun w hw => (ht w hw).2) (ht v hv).2
    rw [← (uniqueDiffOn_Icc one_pos v hv).eq_deriv _ h1 h2,
      fderiv_apply_eq_add (κ := D'.plaque c) _ (x₁ - x₀, 1), one_smul]
  have hne : ∀ v ∈ Icc (0 : ℝ) 1, deriv t v ≠ 0 := fun v hv e => by
    have h1 := hd v hv
    rw [e, zero_smul, ← one_smul ℝ (fderiv ℝ (D'.plaque c) (chord x₀ x₁ v) (0, 1)),
      ← fderiv_apply_eq_add (κ := D'.plaque c) _ (x₁ - x₀, 1)] at h1
    have h2 := D'.plaque_immersion c _ (hmem hv).1 (h1.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.snd h2)
  -- the direction in which the ribbon crosses the square
  obtain ⟨up, hup⟩ : ∃ up, ∀ v ∈ Icc (0 : ℝ) 1,
      0 < outward (D.graph.dir r) * outward up * deriv t v := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc 0 1)
      (fun v _ => (htd v).hasDerivAt.hasDerivWithinAt) hne with h | h
    · refine ⟨!D.graph.dir r, fun v hv => ?_⟩
      have := h v hv
      cases D.graph.dir r <;> simpa [outward] using this
    · refine ⟨D.graph.dir r, fun v hv => ?_⟩
      have := h v hv
      cases D.graph.dir r <;> simpa [outward] using this
  have hfig : ∀ z ∈ D.strandFigure, ∀ v ∈ Icc (0 : ℝ) 1, z.1 = D'.plaque c (chord x₀ x₁ v) →
      z.2.2.2 = D.colouring.ribbon r ∧
      ∃ a : ℝ, ∃ b > 0, z.2.1 = a • fderiv ℝ (D'.plaque c) (chord x₀ x₁ v) (1, 0) +
        (b * outward up) • fderiv ℝ (D'.plaque c) (chord x₀ x₁ v) (0, 1) := by
    intro z hz v hv e
    obtain ⟨h1, α, hα, h2⟩ := eq_of_fst_eq (ht v hv).1 hz (e.trans (ht v hv).2)
    have h3 : deriv (D.strand r) (t v) = (deriv t v)⁻¹ •
        ((x₁ - x₀) • fderiv ℝ (D'.plaque c) (chord x₀ x₁ v) (1, 0) +
          fderiv ℝ (D'.plaque c) (chord x₀ x₁ v) (0, 1)) := by
      rw [hd v hv, smul_smul, inv_mul_cancel₀ (hne v hv), one_smul]
    refine ⟨h1, α * outward (D.graph.dir r) * (deriv t v)⁻¹ * (x₁ - x₀),
      α * outward (D.graph.dir r) * outward up * (deriv t v)⁻¹, ?_, ?_⟩
    · have h4 := mul_pos (mul_pos hα (hup v hv)) (sq_pos_of_ne_zero (inv_ne_zero (hne v hv)))
      refine h4.trans_eq ?_
      linear_combination (α * outward (D.graph.dir r) * outward up * (deriv t v)⁻¹) *
        mul_inv_cancel₀ (hne v hv)
    · rw [h2, h3, smul_smul, smul_add, smul_smul]
      congr 2
      cases up <;> simp [outward]
  -- the colour of the coupon
  have hnew (f : Arrow C) : (unitSquare.domRestrict (D'.plaque c), f) ∉ D.couponFigure := by
    rintro ⟨d, hd⟩
    have hv : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    obtain ⟨hq, _, ⟨r', s', hs', _, -, _, -, _, rfl⟩, e⟩ := hmem hv
    have h1 : D.plaque d (chord x₀ x₁ (1 / 2)) = D'.plaque c (chord x₀ x₁ (1 / 2)) :=
      congrFun (congrArg Prod.fst hd) ⟨_, hq⟩
    obtain ⟨-, top, -, -, h2⟩ := D.strand_plaque r' d s' _ hs' hq (e.trans h1.symm)
    cases top <;> norm_num [chord, level] at h2
  have hcol : Arrow.mk (D'.colouring.coupon c) = Arrow.mk (𝟙 X) := by
    have h1 : (unitSquare.domRestrict (D'.plaque c), Arrow.mk (D'.colouring.coupon c)) ∈
        D'.couponFigure := mem_range_self c
    rw [hC] at h1
    exact congrArg Prod.snd (h1.resolve_right (hnew _))
  refine ⟨c, x₀, x₁, isMark_of_figure (hx false) (hx true) ?_ ?_ ?_ (X := D.colouring.ribbon r)
    (up := up) ?_ ⟨X, hcol⟩, ?_, ?_, ?_, ?_⟩
  · intro z hz q hq e
    obtain ⟨h1, h2⟩ := hsub hz
    have h3 : q ∈ segment ℝ (x₀, (0 : ℝ)) (x₁, 1) := hseg ▸ ⟨hq, z, h1, e⟩
    rw [← insert_endpoints_openSegment] at h3
    rcases h3 with h3 | h3 | h3
    · exact Or.inl h3
    · exact Or.inr h3
    · exact absurd ⟨q, h3, e.symm⟩ h2
  · simpa [chord, level] using hfoot false
  · simpa [chord, level] using hfoot true
  · intro z hz top e
    rw [← chord_level] at e ⊢
    exact hfig z (hsub hz).1 _ (level_mem top) e
  · show D.couponFigure = D'.couponFigure \ _
    rw [hcol, hC, insert_sdiff_of_mem _ (mem_singleton _), sdiff_singleton_eq_self (hnew _)]
  · rw [← hopen]
    exact hS
  · exact fun v hv => (hmem (Ioo_subset_Icc_self hv)).2
  · exact fun z hz v hv e => hfront z hz _ (hmem hv).1 e

/-- **Stabilization and erasure.** The stabilizations of a ribbon graph are the ribbon graphs from
which it is obtained by erasing a coupon that is coloured by an identity. -/
theorem isStabilization_iff : IsStabilization D D' ↔ ∃ c x₀ x₁, D'.IsErasure c x₀ x₁ D := by
  refine ⟨exists_isErasure, ?_⟩
  rintro ⟨c, x₀, x₁, h⟩
  obtain ⟨X, up, hch, harr⟩ := h.hasChord
  have hmeets := hch.meets
  rw [chord_image] at hmeets
  refine ⟨c, if up then X else Xᘁ, x₀, x₁, Subset.antisymm ?_ ?_, fun z hz q hq e => ?_, ?_, ?_⟩
  · rintro q ⟨hq, z, hz, e⟩
    exact hmeets z hz q hq e
  · rw [← chord_image]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hch.chord_mem_unitSquare hv, hch.chord_mem v hv⟩
  · obtain ⟨v, hv, rfl⟩ := hch.meets z hz q hq e
    exact hch.front z hz v hv e
  · rw [← chord_image_Ioo, image_image]
    exact h.ribbons
  · rw [← harr, show D.couponFigure = D'.couponFigure \ _ from h.coupons, insert_sdiff_singleton]
    exact (insert_eq_of_mem (mem_range_self c)).symm

/-- **Stabilizations exist.** Every neighbourhood of an interior point of a ribbon contains the
square of a coupon that can be inserted at this point. -/
theorem exists_isStabilization (D : Diagram A B) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) {U : Set (ℝ × ℝ × ℝ)} (hU : U ∈ 𝓝 (D.strand r s)) :
    ∃ D', IsStabilization D D' ∧
      ∃ c, D.strand r s ∈ D'.plaque c '' unitSquare ∧ D'.plaque c '' unitSquare ⊆ U := by
  obtain ⟨D', c, x₀, x₁, h, hcU, v, hv, e⟩ := D.exists_isErasure_of_mem_nhds r hs hU
  exact ⟨D', isStabilization_iff.2 ⟨c, x₀, x₁, h⟩, c, ⟨_, Cut.chord_mem_unitSquare h.mark.mem₀
    h.mark.mem₁ (Ioo_subset_Icc_self hv), e⟩, hcU⟩

/-- A stabilization has one more coupon. -/
theorem coupons_eq (h : IsStabilization D D') : D'.graph.coupons = D.graph.coupons + 1 := by
  have hinj {A B : Boundary C} (D : Diagram A B) : Function.Injective fun c =>
      (unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)) := fun c c' h =>
    (D.plaque_injective c c' (0, 0) (0, 0) (by simp [unitSquare]) (by simp [unitSquare])
      (congrFun (congrArg Prod.fst h) ⟨(0, 0), by simp [unitSquare]⟩)).1
  have hcard {A B : Boundary C} (D : Diagram A B) : D.couponFigure.ncard = D.graph.coupons := by
    rw [Diagram.couponFigure, ncard_range_of_injective (hinj D), Nat.card_fin]
  obtain ⟨c, x₀, x₁, hc⟩ := isStabilization_iff.1 h
  have h1 : D.couponFigure = D'.couponFigure \ _ := hc.coupons
  rw [← hcard, ← hcard, h1]
  exact (ncard_sdiff_singleton_add_one (mem_range_self c) (finite_range _)).symm

/-- A ribbon graph is not a stabilization of itself. -/
theorem not_isStabilization_self (D : Diagram A B) : ¬ IsStabilization D D := fun h => by
  have := coupons_eq h
  lia

/-- A coupon of a stabilization that is not one of the given ribbon graph is coloured by an
identity. -/
theorem exists_eq_id (h : IsStabilization D D') (c : Fin D'.graph.coupons)
    (hc : (unitSquare.domRestrict (D'.plaque c), Arrow.mk (D'.colouring.coupon c)) ∉
      D.couponFigure) : ∃ X : C, Arrow.mk (D'.colouring.coupon c) = Arrow.mk (𝟙 X) := by
  obtain ⟨c', X, x₀, x₁, -, -, -, h⟩ := h
  have hmem : (unitSquare.domRestrict (D'.plaque c), Arrow.mk (D'.colouring.coupon c)) ∈
      D'.couponFigure := mem_range_self c
  rw [h] at hmem
  exact ⟨X, congrArg Prod.snd (hmem.resolve_right hc)⟩

/-- **The value does not change.** A stabilization of a ribbon graph has the same value in a ribbon
category. -/
theorem isValue_iff {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C]
    {r : TensorCat.RibbonStructure C} {X Y : FreeMonoidalCategory (C × Bool)}
    {D D' : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)}
    (h : IsStabilization D D') (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) :
    RibbonValue.IsValue r D' f ↔ RibbonValue.IsValue r D f := by
  obtain ⟨c, x₀, x₁, hc⟩ := isStabilization_iff.1 h
  rw [RibbonValueSanity.isValue_iff, RibbonValueSanity.isValue_iff, hc.presentedVal_eq]

end Published2.RibbonStabilizationSanity

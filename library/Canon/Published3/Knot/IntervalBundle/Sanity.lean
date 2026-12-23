/-
Tests for interval bundles over a surface and for the signs of crossings in them.
-/
import Canon.Diagram.CrossingSign
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Links3.Knot.IntervalBundle
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Skein.SignedHeight.Exists
import Canon.Published3.Knot.IntervalBundle

/-!
# Tests for `Published3.IntervalBundle` and `Published3.IsPositiveCrossing`

* Examples: space over the plane, in an atlas which contains coordinates with opposite heights, and
  every oriented three-manifold which is an `I`-bundle over a closed surface with a zero section.
* Non-examples: a constant map, a map with interior points over the boundary of the surface, a slab
  whose bottom is moved, and the coordinates of space with the opposite orientation.
* Properties: product coordinates may be turned over; on a fibre, two heights agree or differ by the
  sign; every fibre has a middle.
* The sign of a crossing in space is the sign of the crossing of the plane diagram.
-/

namespace Published3.IntervalBundleSanity

open Diagram Set SpaceCharts
open scoped Manifold ContDiff Topology

noncomputable section

/-! ### Space over the plane -/

/-- Example. Space is an interval bundle over the plane, with the vertical projection: one system of
product coordinates is `(x, y, 2 / π * arctan z)`. -/
theorem isProductChart_slab : IsProductChart (Manifold.Orientation.euclidean 3)
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) vertProj slab (OpenPartialHomeomorph.refl _) where
  contMDiffOn := contDiff_slab.contMDiff.contMDiffOn
  preservesAt q _ := preserves_slab q
  base := ⟨contMDiffOn_id, contMDiffOn_id⟩
  domain := slab_domain
  vertProj_eq _ _ := rfl

/-! ### Turning the coordinates over -/

section

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {o : Manifold.Orientation I N} {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {p : N → F}
  {φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-- Property. Up and down may be exchanged in product coordinates, if the two coordinates of the
surface are exchanged too. -/
theorem isProductChart_turnOver (h : IsProductChart o J p φ e) : IsProductChart o J p
    (φ.transHomeomorph turnOver.toHomeomorph) (e.transHomeomorph planeSwap.toHomeomorph) where
  contMDiffOn := turnOver.contDiff.contMDiff.comp_contMDiffOn h.contMDiffOn
  preservesAt x hx := (preserves_turnOver (φ x)).comp (h.preservesAt x hx)
    turnOver.differentiableAt.mdifferentiableAt
    ((h.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
  base := ⟨planeSwap.contDiff.contMDiff.comp_contMDiffOn h.base.1,
    h.base.2.comp planeSwap.symm.contDiff.contMDiff.contMDiffOn fun _ hq => hq⟩
  domain := by
    refine ⟨h.source_eq, ?_⟩
    ext q
    change turnOver.symm q ∈ φ.target ↔ planeSwap.symm (vertProj q) ∈ e.target ∧ q 2 ∈ Ioo (-1) 1
    have h1 : vertProj (turnOver.symm q) = planeSwap.symm (vertProj q) := by
      ext i; fin_cases i <;> rfl
    have h2 : turnOver.symm q 2 = -q 2 := rfl
    rw [h.target_eq, mem_ofPred_eq, h1, h2, mem_Ioo, mem_Ioo, neg_lt_neg_iff, neg_lt,
      and_comm (a := q 2 < 1)]
  vertProj_eq x hx := by
    change _ = planeSwap (e (p x))
    rw [← h.vertProj_eq x hx]
    ext i
    fin_cases i <;> rfl

/-- Property. On the fibre over a point, the heights in two systems of product coordinates agree, or
they differ by the sign. -/
theorem height_eq_or_eq_neg (B : IntervalBundle o J p)
    {c c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)) ×
      OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (hc : c ∈ B.charts) (hc' : c' ∈ B.charts)
    {y : F} (hy : y ∈ c.2.source) (hy' : y ∈ c'.2.source) :
    (∀ x ∈ c.1.source, p x = y → c'.1 x 2 = c.1 x 2) ∨
      ∀ x ∈ c.1.source, p x = y → c'.1 x 2 = -c.1 x 2 := by
  have h := B.isProductChart' c hc
  have h' := B.isProductChart' c' hc'
  have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  have hm := h.fibrePoint_mem_source hy h0
  have hpm := h.proj_fibrePoint hy h0
  have hsrc : ∀ x ∈ c.1.source, p x = y → x ∈ c'.1.source := fun x hx hxy => by
    rw [h.source_eq] at hx
    rw [h'.source_eq]
    exact ⟨hx.1, by rw [hxy]; exact hy'⟩
  have hmz : c.1 (IsProductChart.fibrePoint c.1 c.2 y 0) 2 = 0 := by
    rw [IsProductChart.fibrePoint, c.1.right_inv (h.mem_target hy h0)]
    rfl
  have hmz' : c'.1 (IsProductChart.fibrePoint c.1 c.2 y 0) 2 = 0 := by
    rw [← abs_eq_zero, B.abs_height_eq' c hc c' hc' _ ⟨hm, hsrc _ hm hpm⟩, hmz, abs_zero]
  obtain ⟨δ, key⟩ : ∃ δ : ℝ, ∀ x ∈ c.1.source, p x = y → ∀ a : ℝ,
      0 < δ * a * c'.1 x 2 ↔ 0 < a * c.1 x 2 := by
    refine ⟨planeDet (fderiv ℝ (c'.2 ∘ c.2.symm) (c.2 y) !₂[1, 0])
      (fderiv ℝ (c'.2 ∘ c.2.symm) (c.2 y) !₂[0, 1]), fun x hx hxy a => ?_⟩
    have h1 := h.mul_height_sub_pos_iff h' hx hm (hsrc x hx hxy) (hxy.trans hpm.symm) a
    rwa [hmz, hmz', sub_zero, sub_zero, hxy] at h1
  have habs : ∀ x ∈ c.1.source, p x = y → c'.1 x 2 = c.1 x 2 ∨ c'.1 x 2 = -c.1 x 2 :=
    fun x hx hxy => abs_eq_abs.1 (B.abs_height_eq' c hc c' hc' x ⟨hx, hsrc x hx hxy⟩)
  rcases le_total 0 δ with hδ | hδ
  · left
    intro x hx hxy
    rcases habs x hx hxy with h1 | h1
    · exact h1
    · have h2 := key x hx hxy 1
      have h3 := key x hx hxy (-1)
      rw [h1] at h2 h3 ⊢
      rcases lt_trichotomy (c.1 x 2) 0 with h4 | h4 | h4
      · nlinarith [h3.2 (by linarith)]
      · rw [h4, neg_zero]
      · nlinarith [h2.2 (by linarith)]
  · right
    intro x hx hxy
    rcases habs x hx hxy with h1 | h1
    · have h2 := key x hx hxy 1
      have h3 := key x hx hxy (-1)
      rw [h1] at h2 h3 ⊢
      rcases lt_trichotomy (c.1 x 2) 0 with h4 | h4 | h4
      · nlinarith [h3.2 (by linarith)]
      · rw [h4, neg_zero]
      · nlinarith [h2.2 (by linarith)]
    · exact h1

/-- Property. The fibres have a middle: over every interior point of the surface there is exactly
one point whose height is zero in all product coordinates. -/
theorem existsUnique_middle (B : IntervalBundle o J p) {y : F} (hy : J.IsInteriorPoint y) :
    ∃! x, I.IsInteriorPoint x ∧ p x = y ∧ ∀ c ∈ B.charts, x ∈ c.1.source → c.1 x 2 = 0 := by
  obtain ⟨c, hc, hcy⟩ := B.exists_mem_source' y hy
  have h := B.isProductChart' c hc
  have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  have hm := h.fibrePoint_mem_source hcy h0
  have hmz : c.1 (IsProductChart.fibrePoint c.1 c.2 y 0) 2 = 0 := by
    rw [IsProductChart.fibrePoint, c.1.right_inv (h.mem_target hcy h0)]
    rfl
  refine ⟨IsProductChart.fibrePoint c.1 c.2 y 0, ⟨?_, h.proj_fibrePoint hcy h0, ?_⟩, ?_⟩
  · rw [h.source_eq] at hm
    exact hm.1
  · intro c' hc' hm'
    rw [← abs_eq_zero, B.abs_height_eq' c hc c' hc' _ ⟨hm, hm'⟩, hmz, abs_zero]
  · rintro x ⟨hx, rfl, hz⟩
    have hxs : x ∈ c.1.source := by
      rw [h.source_eq]
      exact ⟨hx, hcy⟩
    rw [← hz c hc hxs, h.fibrePoint_eq hxs]

end

/-- Example. Space is an interval bundle over the plane.  Its atlas may contain coordinates with
opposite heights. -/
theorem exists_intervalBundle_space : ∃ B : IntervalBundle (Manifold.Orientation.euclidean 3)
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) vertProj, (slab, OpenPartialHomeomorph.refl _) ∈ B.charts ∧
      (slab.transHomeomorph turnOver.toHomeomorph,
        (OpenPartialHomeomorph.refl _).transHomeomorph planeSwap.toHomeomorph) ∈ B.charts := by
  refine ⟨⟨.inl isSmoothFiberBundle_vertProj, {(slab, OpenPartialHomeomorph.refl _),
    (slab.transHomeomorph turnOver.toHomeomorph,
      (OpenPartialHomeomorph.refl _).transHomeomorph planeSwap.toHomeomorph)}, ?_, ?_, ?_⟩,
    .inl rfl, .inr rfl⟩
  · rintro _ (rfl | rfl)
    exacts [isProductChart_slab, isProductChart_turnOver isProductChart_slab]
  · exact fun y _ => ⟨_, .inl rfl, mem_univ _⟩
  · have h : ∀ x, (slab.transHomeomorph turnOver.toHomeomorph) x 2 = -slab x 2 := fun _ => rfl
    rintro _ (rfl | rfl) _ (rfl | rfl) x - <;> simp only [h, abs_neg]

/-- Non-example. The product coordinates of space are not positively oriented for the opposite
orientation. -/
theorem not_isProductChart_slab_neg : ¬ IsProductChart (-Manifold.Orientation.euclidean 3)
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) vertProj slab (OpenPartialHomeomorph.refl _) := fun h =>
  (isProductChart_slab.preservesAt 0 (mem_univ _)).not_neg
    (h.preservesAt 0 (mem_univ _)).of_neg_left

/-- Non-example. Product coordinates are defined on whole fibres: the coordinates of space,
restricted to the points above the plane, are none. -/
theorem not_isProductChart_slab_restr : ¬ IsProductChart (Manifold.Orientation.euclidean 3)
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) vertProj (slab.restr {q | 0 < q 2})
      (OpenPartialHomeomorph.refl _) := by
  intro h
  have h1 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (slab.restr {q | 0 < q 2}).source := by
    rw [h.source_eq]
    exact ⟨BoundarylessManifold.isInteriorPoint, mem_univ _⟩
  rw [OpenPartialHomeomorph.restr_source] at h1
  have h2 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ {q : EuclideanSpace ℝ (Fin 3) | 0 < q 2} :=
    interior_subset h1.2
  exact lt_irrefl (0 : ℝ) h2

/-- Non-example. A constant map is not the projection of an interval bundle over the plane. -/
theorem isEmpty_intervalBundle_const : IsEmpty (IntervalBundle (Manifold.Orientation.euclidean 3)
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) fun _ => (0 : EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨fun B => ?_⟩
  obtain ⟨x, ⟨-, h, -⟩, -⟩ := existsUnique_middle B (y := !₂[1, 0])
    BoundarylessManifold.isInteriorPoint
  exact absurd (congrFun (congrArg WithLp.ofLp h) 0) (by simp)

/-- Non-example. Interior points of the manifold do not lie over the boundary of the surface: space
is no interval bundle over the half plane, if the points beyond the boundary are moved to it. -/
theorem isEmpty_intervalBundle_fold : IsEmpty (IntervalBundle (Manifold.Orientation.euclidean 3)
    (𝓡∂ 2) ((𝓡∂ 2).symm ∘ vertProj)) := by
  refine ⟨fun B => ?_⟩
  have h := B.isBundleOfIntervals.isInteriorPoint_proj 0 BoundarylessManifold.isInteriorPoint
  rw [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace] at h
  have h' : (0 : ℝ) < max 0 0 := h
  exact lt_irrefl _ (max_self (0 : ℝ) ▸ h')

/-- Non-example. The boundary of the manifold matters too: a closed slab over the plane is no
interval bundle if the points of the bottom are moved to one point of the plane. -/
theorem isEmpty_intervalBundle_movedBottom
    (o : Manifold.Orientation (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1))
      (EuclideanSpace ℝ (Fin 2) × unitInterval)) :
    IsEmpty (IntervalBundle o 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      fun x => if x.2 = 0 then 0 else x.1) := by
  refine ⟨fun B => ?_⟩
  let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hv : (0 : EuclideanSpace ℝ (Fin 2)) ≠ v := fun h => by
    simpa [v] using congrFun (congrArg WithLp.ofLp h) 0
  have h1 : IsClosed {t : unitInterval | (if t = 0 then 0 else v) = v} :=
    isClosed_eq (B.isBundleOfIntervals.contMDiff.continuous.comp (Continuous.prodMk_right v))
      continuous_const
  have h2 : {t : unitInterval | (if t = 0 then 0 else v) = v} = {0}ᶜ := by
    ext t
    by_cases ht : t = 0 <;> simp [ht, hv]
  rw [h2, isClosed_compl_iff] at h1
  rcases isClopen_iff.1 ⟨isClosed_singleton, h1⟩ with h3 | h3
  · exact singleton_ne_empty _ h3
  · exact one_ne_zero (h3.ge (mem_univ 1) : (1 : unitInterval) = 0)

/-! ### `I`-bundles with a zero section -/

section

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {o : Manifold.Orientation I N} {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {p : N → F}

/-- The chart of a manifold that belongs to an open embedding `ψ` of space, with the heights made
smaller than `1`. -/
def chartOfEmbedding {ψ : EuclideanSpace ℝ (Fin 3) → N} (hψ : Topology.IsOpenEmbedding ψ) :
    OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)) :=
  (hψ.toOpenPartialHomeomorph ψ).symm ≫ₕ slab

theorem chartOfEmbedding_source {ψ : EuclideanSpace ℝ (Fin 3) → N}
    (hψ : Topology.IsOpenEmbedding ψ) : (chartOfEmbedding hψ).source = range ψ := by
  rw [chartOfEmbedding, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    hψ.toOpenPartialHomeomorph_target]
  exact inter_eq_left.2 fun _ _ => mem_univ _

theorem chartOfEmbedding_apply {ψ : EuclideanSpace ℝ (Fin 3) → N}
    (hψ : Topology.IsOpenEmbedding ψ) (q : EuclideanSpace ℝ (Fin 3)) :
    chartOfEmbedding hψ (ψ q) = slab q :=
  congrArg slab hψ.toOpenPartialHomeomorph_left_inv

theorem isOpenEmbedding_of_isFibreChart {ψ : EuclideanSpace ℝ (Fin 3) → N}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (h : Skein.Fibred.IsFibreChart o p e ψ) : Topology.IsOpenEmbedding ψ :=
  .of_continuous_injective_isOpenMap h.contMDiff.continuous h.injective
    h.isLocalDiffeomorph.isOpenMap

theorem isProductChart_chartOfEmbedding {ψ : EuclideanSpace ℝ (Fin 3) → N}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (h : Skein.Fibred.IsFibreChart o p e ψ)
    (he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm e.target) :
    IsProductChart o J p (chartOfEmbedding (isOpenEmbedding_of_isFibreChart h)) e := by
  have hψ := isOpenEmbedding_of_isFibreChart h
  have hsm : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (chartOfEmbedding hψ) (range ψ) := by
    have h1 : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (slab ∘ Skein.Fibred.fibreInv ψ)
        (range ψ) := fun x hx =>
      (contDiff_slab.contMDiff.contMDiffAt.comp x (h.contMDiffAt_fibreInv hx)).contMDiffWithinAt
    refine h1.congr ?_
    rintro _ ⟨q, rfl⟩
    rw [chartOfEmbedding_apply, Function.comp_apply, h.fibreInv_apply]
  refine ⟨?_, ?_, ⟨he, he'⟩, ⟨?_, ?_⟩, ?_⟩
  · rwa [chartOfEmbedding_source]
  · rw [chartOfEmbedding_source]
    rintro _ ⟨q, rfl⟩
    have h1 : chartOfEmbedding hψ ∘ ψ = slab := funext fun q => chartOfEmbedding_apply hψ q
    refine (h.preserves q).of_comp_right ?_
      ((hsm.contMDiffAt (h.isOpen_range.mem_nhds ⟨q, rfl⟩)).mdifferentiableAt (by simp))
      ((h.contMDiff q).mdifferentiableAt (by simp))
    rw [h1]
    exact isProductChart_slab.preservesAt q (mem_univ _)
  · rw [chartOfEmbedding_source]
    ext x
    exact ⟨fun hx => ⟨by obtain ⟨q, rfl⟩ := hx; exact h.isInteriorPoint q, by
      obtain ⟨q, rfl⟩ := hx; exact h.proj_mem_source q⟩, fun hx => h.mem_range x hx.1 hx.2⟩
  · rw [h.target_eq, chartOfEmbedding, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.symm_target, hψ.toOpenPartialHomeomorph_source, preimage_univ,
      inter_univ]
    ext q
    exact ⟨fun hq => ⟨mem_univ _, hq⟩, fun hq => hq.2⟩
  · rw [chartOfEmbedding_source]
    rintro _ ⟨q, rfl⟩
    rw [chartOfEmbedding_apply, h.chart_proj]
    ext i
    fin_cases i
    exacts [(Reidemeister.shadowL_apply_zero q).symm, (Reidemeister.shadowL_apply_one q).symm]

/-- Property. An oriented three-manifold which is an `I`-bundle over a closed surface, with a zero
section, is an interval bundle. -/
theorem nonempty_intervalBundle_of_isIBundleWithZeroSection [T2Space F] [CompactSpace F]
    [IsManifold J ∞ F] [BoundarylessManifold J F] (hE : Module.finrank ℝ E = 3)
    (hE' : Module.finrank ℝ E' = 2) (o : Manifold.Orientation I N) {s : F → N}
    (h : Manifold.IsIBundleWithZeroSection I J p s) : Nonempty (IntervalBundle o J p) := by
  obtain ⟨W, Q, hW, hQ, -⟩ := Skein.SignedHeight.exists_isSqHeight hE hE' o h isCompact_univ
    fun _ _ => BoundarylessManifold.isInteriorPoint
  refine ⟨⟨.inr ⟨s, h⟩, {c | ∃ e ψ, ∃ h : Skein.SignedHeight.IsFlatChart J o p Q e ψ,
    c = (chartOfEmbedding (isOpenEmbedding_of_isFibreChart h.isFibreChart), e)}, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨e, ψ, h, rfl⟩
    exact isProductChart_chartOfEmbedding h.isFibreChart h.contMDiffOn h.contMDiff_symm.contMDiffOn
  · intro y _
    obtain ⟨e, ψ, h, hy, -⟩ := hQ.exists_chart_at y (hW (mem_univ y))
    exact ⟨_, ⟨e, ψ, h, rfl⟩, hy⟩
  · have hpos : ∀ z : ℝ, 0 ≤ z → 0 ≤ 2 / Real.pi * Real.arctan z := fun z hz =>
      mul_nonneg (by positivity) (Real.arctan_zero ▸ Real.arctan_strictMono.monotone hz)
    have key : ∀ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
        (ψ : EuclideanSpace ℝ (Fin 3) → N) (h : Skein.SignedHeight.IsFlatChart J o p Q e ψ),
        ∀ x ∈ range ψ, |chartOfEmbedding (isOpenEmbedding_of_isFibreChart h.isFibreChart) x 2| =
          2 / Real.pi * Real.arctan (√(Q x)) := by
      rintro e ψ h _ ⟨q, rfl⟩
      rw [chartOfEmbedding_apply, h.sq, Real.sqrt_sq_eq_abs]
      change |2 / Real.pi * Real.arctan (q 2)| = _
      rcases le_total 0 (q 2) with hq | hq
      · rw [abs_of_nonneg hq, abs_of_nonneg (hpos _ hq)]
      · rw [abs_of_nonpos hq, ← abs_neg, ← mul_neg, ← Real.arctan_neg,
          abs_of_nonneg (hpos _ (neg_nonneg.2 hq))]
    rintro _ ⟨e, ψ, h, rfl⟩ _ ⟨e', ψ', h', rfl⟩ x ⟨hx, hx'⟩
    rw [chartOfEmbedding_source] at hx hx'
    rw [key _ _ h _ hx, key _ _ h' _ hx']

end

/-! ### Crossings -/

/-- Value. A branch along the first axis at the height `a` and a branch along the second axis at the
height `b` form a positive crossing exactly when the first one is the higher one. -/
theorem isPositiveCrossing_axes_iff (a b : ℝ) :
    IsPositiveCrossing (Manifold.Orientation.euclidean 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) vertProj
      (fun u => !₂[u, 0, a]) (fun u => !₂[0, u, b]) 0 0 ↔ b < a := by
  have hc : DifferentiableAt ℝ (fun u : ℝ => (!₂[u, 0, a] : EuclideanSpace ℝ (Fin 3))) 0 := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    exacts [differentiableAt_id, differentiableAt_const _, differentiableAt_const _]
  have hd : DifferentiableAt ℝ (fun u : ℝ => (!₂[0, u, b] : EuclideanSpace ℝ (Fin 3))) 0 := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    exacts [differentiableAt_const _, differentiableAt_id, differentiableAt_const _]
  rw [isPositiveCrossing_iff isProductChart_slab hc.mdifferentiableAt hd.mdifferentiableAt rfl
    (mem_univ _) (mem_univ _), planeDet_axes, one_mul, sub_pos]
  change 2 / Real.pi * Real.arctan b < 2 / Real.pi * Real.arctan a ↔ b < a
  rw [mul_lt_mul_iff_right₀ (by positivity), Real.arctan_strictMono.lt_iff_lt]

/-- Value. For a link in space, a crossing of its projection to the plane is positive exactly when
it has the sign `1` as a crossing of the diagram. -/
theorem isPositiveCrossing_iff_crossingSign {n : ℕ} {D : PlaneDiagram n}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf K) {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    (hne : ¬ SameParam i j s t) :
    IsPositiveCrossing (Manifold.Orientation.euclidean 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) vertProj
      (K i) (K j) s t ↔ D.crossingSign ⟨D i s, D.mem_crossings h hne⟩ = 1 := by
  have key : ∀ {i j : Fin n} {s t : ℝ} (h : D i s = D j t) (hne : ¬ SameParam i j s t),
      D.IsOver i s → (IsPositiveCrossing (Manifold.Orientation.euclidean 3)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) vertProj (K i) (K j) s t ↔
          D.crossingSign ⟨D i s, D.mem_crossings h hne⟩ = 1) := by
    intro i j s t h hne ho
    have hd : ∀ i s, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (K i) s := fun i s =>
      (K.contMDiff i s).mdifferentiableAt (by simp)
    have hD' : ∀ i, OpenPartialHomeomorph.refl _ ∘ vertProj ∘ K i = D i := fun i =>
      funext fun s => (hD.1 i s).symm
    have hz := (hD.2 i j s t h hne).1 ho
    have hz' : 0 < slab (K i s) 2 - slab (K j t) 2 :=
      sub_pos.2 (mul_lt_mul_of_pos_left (Real.arctan_strictMono hz) (by positivity))
    rw [isPositiveCrossing_iff isProductChart_slab (hd i s) (hd j t)
      (by rw [← hD.1, ← hD.1, h]) (mem_univ _) (mem_univ _), hD', hD', mul_pos_iff_of_pos_right hz']
    unfold PlaneDiagram.crossingSign
    split_ifs with hc
    · obtain ⟨i', j', s', t', h1, h2, ho', hu', hpos'⟩ := hc
      rw [D.planeDet_eq_of_over h hne ho h1 h2 ho' hu'] at hpos'
      exact iff_of_true hpos' rfl
    · refine iff_of_false (fun hpos => hc ?_) (by decide)
      exact ⟨i, j, s, t, rfl, h.symm, ho, (D.isOver_xor h hne).1 ho, hpos⟩
  by_cases ho : D.IsOver i s
  · exact key h hne ho
  · have hne' : ¬ SameParam j i t s := fun ⟨h1, k, hk⟩ =>
      hne ⟨h1.symm, -k, by push_cast; linarith⟩
    have ho' : D.IsOver j t := by
      by_contra h'
      exact ho ((D.isOver_xor h hne).2 h')
    rw [isPositiveCrossing_comm, key h.symm hne' ho']
    have h1 : (⟨D j t, D.mem_crossings h.symm hne'⟩ : D.crossings) =
        ⟨D i s, D.mem_crossings h hne⟩ := Subtype.ext h.symm
    rw [h1]

end

end Published3.IntervalBundleSanity

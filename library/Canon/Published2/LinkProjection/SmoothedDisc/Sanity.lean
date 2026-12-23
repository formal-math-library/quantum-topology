/-
Tests for the resolutions of a crossing.
-/
import Canon.Lemmas.Links2.LinkProjection.SmoothingArcs
import Canon.MarkedSurface.CurveDiagram
import Canon.Published2.LinkProjection.CrossingChart.Sanity
import Canon.Published2.LinkProjection.SmoothedDisc

/-!
# Tests for the resolutions of a crossing

* A resolution has the same crossing points as the link, without the one that is resolved.
* The two resolutions of a crossing are different.
* Every crossing has both resolutions; on the surface they are the two resolutions of a crossing of
  a curve diagram.
* The cores of the standard crossing and of its two smoothings, which define the skein relation of
  the Kauffman bracket, are a crossing with its `0`-resolution and its `1`-resolution.
-/

namespace Published2.LinkProjection.SmoothedDiscSanity

open Metric Set Skein SmoothingArcs
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {b b' : Bool} {K K₁ K' : Set M}

/-- The projection of a point in vertical coordinates. -/
theorem proj_apply (h : Export.IsVerticalChart o p e ψ) (v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    p (ψ !₂[v 0, v 1, t]) = e.symm v := by
  rw [h.2.2.2.2.2.1]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- The base chart of vertical coordinates is onto, so its inverse is injective. -/
theorem symm_injective (h : Export.IsVerticalChart o p e ψ) : Function.Injective e.symm :=
  fun v w hvw => e.symm.injOn (by simp [h.1]) (by simp [h.1]) hvw

/-- **One crossing less.** The crossing points of a resolution are those of the link, without the
crossing that is resolved. -/
theorem crossings_eq (h : IsSmoothedOver o p e ψ b K K') :
    crossings p K' = crossings p K \ {e.symm 0} := by
  obtain ⟨⟨L, hL, hKL⟩, hout, α, β, g, -, -, -, -, -, hK⟩ := h
  have hinj := symm_injective hL.1
  ext y
  by_cases hy : y ∈ e.symm '' closedBall 0 1
  · refine iff_of_false ?_ ?_
    · rintro ⟨a, ha, c, hc, hne, rfl, hac⟩
      obtain ⟨v, -, rfl⟩ := hK.subset ⟨ha, hy⟩
      obtain ⟨w, -, rfl⟩ := hK.subset ⟨hc, by rwa [mem_preimage, hac]⟩
      rw [proj_apply hL.1, proj_apply hL.1] at hac
      exact hne (by rw [hinj hac])
    · rintro ⟨⟨a, ha, c, hc, hne, rfl, hac⟩, h0⟩
      refine h0 ((CrossingChartSanity.crossings_inter_source hL).subset
        ⟨⟨a, (hKL.subset ⟨ha, hy⟩).1, c, (hKL.subset ⟨hc, ?_⟩).1, hne, rfl, hac⟩, ?_⟩)
      · rwa [mem_preimage, hac]
      · obtain ⟨v, -, hv⟩ := hy
        exact hv ▸ e.map_target (by simp [hL.1.1])
  · have key : ∀ x, p x = y → (x ∈ K' ↔ x ∈ K) := fun x hx => by
      have hx' : x ∉ p ⁻¹' (e.symm '' closedBall 0 1) := by rwa [mem_preimage, hx]
      exact ⟨fun h => (hout.subset ⟨h, hx'⟩).1, fun h => (hout.symm.subset ⟨h, hx'⟩).1⟩
    have h0 : y ≠ e.symm 0 := fun h => hy ⟨0, by simp, h.symm⟩
    constructor
    · rintro ⟨a, ha, c, hc, hne, h1, h2⟩
      exact ⟨⟨a, (key a h1).1 ha, c, (key c h2).1 hc, hne, h1, h2⟩, h0⟩
    · rintro ⟨⟨a, ha, c, hc, hne, h1, h2⟩, -⟩
      exact ⟨a, (key a h1).2 ha, c, (key c h2).2 hc, hne, h1, h2⟩

/-- A link is no resolution of itself. -/
theorem not_isSmoothedOver_self : ¬IsSmoothedOver o p e ψ b K K := fun h => by
  have h0 : e.symm 0 ∈ crossings p K := by
    obtain ⟨L, hL, hKL⟩ := h.1
    obtain ⟨⟨a, ha, c, hc, hne, h1, h2⟩, -⟩ :=
      (CrossingChartSanity.crossings_inter_source hL).symm.subset rfl
    have hD : e.symm 0 ∈ e.symm '' closedBall 0 1 := ⟨0, by simp, rfl⟩
    exact ⟨a, (hKL.symm.subset ⟨ha, by rwa [mem_preimage, h1]⟩).1, c,
      (hKL.symm.subset ⟨hc, by rwa [mem_preimage, h2]⟩).1, hne, h1, h2⟩
  rw [crossings_eq h] at h0
  exact h0.2 rfl

/-- **The two resolutions differ.** A link cannot be the `0`-resolution and the `1`-resolution over
the same disc. -/
theorem eq_of_isSmoothedOver (h : IsSmoothedOver o p e ψ b K K')
    (h' : IsSmoothedOver o p e ψ b' K₁ K') : b = b' := by
  obtain ⟨⟨L, hL, -⟩, -, α, β, g, -, -, hd, -, -, hK⟩ := h
  obtain ⟨-, -, α', β', g', -, -, -, -, -, hK'⟩ := h'
  have himg : ∀ (S : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      p '' ((fun v => ψ !₂[v 0, v 1, f v]) '' S) = e.symm '' S := fun S f => by
    rw [image_image]
    exact image_congr fun v _ => proj_apply hL.1 v _
  have hS : range α' ∪ range β' = range α ∪ range β := (symm_injective hL.1).image_injective <| by
    rw [← himg _ g', ← himg _ g, ← hK', ← hK]
  have hsub : range α' ⊆ range α := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range α'.continuous)
      _ _ (isCompact_range α.continuous).isClosed (isCompact_range β.continuous).isClosed
      (subset_union_left.trans hS.subset) ?_).resolve_right fun h => ?_
    · rw [disjoint_iff_inter_eq_empty.1 hd, inter_empty]
    · exact disjoint_left.1 hd ⟨0, α.source⟩ (h ⟨0, α'.source⟩)
  by_contra hne
  refine disjoint_left.1 hd (hsub ⟨1, α'.target⟩) ⟨1, β.target.trans ?_⟩
  cases b <;> cases b' <;> first | exact absurd rfl hne | simp

/-- Both resolutions exist, with two sides of the square between the four ends as arcs. -/
theorem exists_isSmoothedOver (h : IsCrossingChart o p K e ψ) (b : Bool) :
    ∃ K', IsSmoothedOver o p e ψ b K K' ∧ p '' K' \ e.source = p '' K \ e.source ∧
      p '' K' ∩ e.source = e.symm '' {v | (1 ≤ |v 0| + |v 1| ∧ (v 0 = 0 ∨ v 1 = 0)) ∨
        (|v 0| + |v 1| = 1 ∧ 0 ≤ (if b then 1 else -1) * (v 0 * v 1))} := by
  obtain ⟨hψ, f, g, hf, hg, hfg, hK⟩ := id h
  obtain ⟨c, hc, hcb⟩ : ∃ c : ℝ, c * c = 1 ∧ c = if b then 1 else -1 :=
    ⟨_, by cases b <;> simp, rfl⟩
  obtain ⟨α, hα, hαr, hαb⟩ := exists_chord hc (one_mul 1)
  obtain ⟨β, hβ, hβr, hβb⟩ := exists_chord (s := -1) hc (by norm_num)
  have h1c : !₂[0, 1 * c] = (!₂[0, if b then 1 else -1] : EuclideanSpace ℝ (Fin 2)) := by
    rw [one_mul, hcb]
  have h2c : !₂[0, -1 * c] = (!₂[0, -if b then 1 else -1] : EuclideanSpace ℝ (Fin 2)) := by
    rw [neg_one_mul, hcb]
  set D := p ⁻¹' (e.symm '' closedBall 0 1) with hD
  -- heights that fit to the ends of the strands of `K`
  let k : EuclideanSpace ℝ (Fin 2) → ℝ := fun v => v 0 ^ 2 * f (v 0) + v 1 ^ 2 * g (v 1)
  have hk : Continuous k := by
    have := hf.continuous
    have := hg.continuous
    fun_prop
  set A := (fun v => ψ !₂[v 0, v 1, k v]) '' (range α ∪ range β) with hA
  have hsub : range α ∪ range β ⊆ closedBall 0 1 := union_subset
    (hαb.trans (union_ends_subset hc (one_mul 1)))
    (hβb.trans (union_ends_subset hc (by norm_num)))
  have hAD : A ⊆ D := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hsub hv, (proj_apply hψ v _).symm⟩
  refine ⟨(K \ D) ∪ A, ⟨⟨K, h, rfl⟩, ?_, α.cast rfl h1c.symm, β.cast rfl h2c.symm, k, hα, hβ, ?_,
    ?_, hk.continuousOn, ?_⟩, ?_, ?_⟩
  · rw [union_sdiff_distrib, sdiff_idem, sdiff_eq_empty.2 hAD, union_empty]
  · show Disjoint (range α) (range β)
    rw [hαr, hβr]
    refine disjoint_left.2 fun v hv hv' => ?_
    linarith [hv.1, hv'.1]
  · show range α ∪ range β ⊆ _
    rw [← h1c, ← h2c]
    refine union_subset (hαb.trans (union_subset_union_right _ ?_))
      (hβb.trans (union_subset_union_right _ ?_))
    · rintro v (rfl | rfl)
      exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
    · rintro v (rfl | rfl)
      exacts [Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))]
  · show _ = A
    rw [union_inter_distrib_right, sdiff_inter_self, empty_union, inter_eq_left.2 hAD]
  · have hDs : D ⊆ p ⁻¹' e.source := by
      rintro x ⟨v, -, hv⟩
      rw [mem_preimage, ← hv]
      exact e.map_target (by simp [hψ.1])
    ext y
    constructor
    · rintro ⟨⟨x, hx | hx, rfl⟩, hy⟩
      exacts [⟨⟨x, hx.1, rfl⟩, hy⟩, absurd (hDs (hAD hx)) hy]
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨⟨x, Or.inl ⟨hx, fun h => hy (hDs h)⟩, rfl⟩, hy⟩
  · have hS : ∀ v, v ∈ range α ∪ range β ↔ |v 0| + |v 1| = 1 ∧ 0 ≤ c * (v 0 * v 1) := fun v => by
      have h1 : |v 1| = |c * v 1| := by
        rw [abs_mul, (abs_eq zero_le_one).2 (mul_self_eq_one_iff.1 hc), one_mul]
      rw [hαr, hβr, h1, mul_left_comm]
      exact chords_iff (v 0) (c * v 1)
    have hout : ∀ v, e.symm v ∉ e.symm '' closedBall 0 1 ↔ 1 < v 0 ^ 2 + v 1 ^ 2 := fun v => by
      have hinj : Function.Injective e.symm := fun v w hvw =>
        e.symm.injOn (by simp [hψ.1]) (by simp [hψ.1]) hvw
      rw [hinj.mem_set_image, mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _),
        norm_sq_plane, not_le]
    rw [← hcb]
    ext y
    constructor
    · rintro ⟨⟨x, hx | ⟨v, hv, rfl⟩, rfl⟩, hy⟩
      · rcases hK.subset ⟨hx.1, hy⟩ with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have h2 : p (ψ !₂[t, 0, f t]) = e.symm !₂[t, 0] := proj_apply hψ !₂[t, 0] _
          have h3 := (hout !₂[t, 0]).1 fun h => hx.2 (by rwa [← h2] at h)
          refine ⟨!₂[t, 0], Or.inl ⟨?_, Or.inr rfl⟩, h2.symm⟩
          simpa using (one_lt_sq_iff_one_lt_abs t).1 (by simpa using h3) |>.le
        · have h2 : p (ψ !₂[0, t, g t]) = e.symm !₂[0, t] := proj_apply hψ !₂[0, t] _
          have h3 := (hout !₂[0, t]).1 fun h => hx.2 (by rwa [← h2] at h)
          refine ⟨!₂[0, t], Or.inl ⟨?_, Or.inl rfl⟩, h2.symm⟩
          simpa using (one_lt_sq_iff_one_lt_abs t).1 (by simpa using h3) |>.le
      · exact ⟨v, Or.inr ((hS v).1 hv), (proj_apply hψ v _).symm⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨?_, e.map_target (by simp [hψ.1])⟩
      by_cases hv' : v ∈ range α ∪ range β
      · exact ⟨_, Or.inr ⟨v, hv', rfl⟩, proj_apply hψ v _⟩
      · obtain ⟨h1, h2⟩ := hv.resolve_right fun h => hv' ((hS v).2 h)
        have h0 : v 0 * v 1 = 0 := mul_eq_zero.2 h2
        have h3 : 1 < |v 0| + |v 1| := h1.lt_of_ne fun h => hv' ((hS v).2 ⟨h.symm, by simp [h0]⟩)
        have h4 : e.symm v ∉ e.symm '' closedBall 0 1 := (hout v).2 <| by
          rcases h2 with h2 | h2 <;> simpa [h2] using h3
        rcases h2 with h2 | h2
        · have h6 : p (ψ !₂[0, v 1, g (v 1)]) = e.symm v := by
            rw [← h2]
            exact proj_apply hψ v _
          exact ⟨_, Or.inl ⟨(hK.symm.subset (Or.inr ⟨v 1, rfl⟩)).1,
            by rwa [hD, mem_preimage, h6]⟩, h6⟩
        · have h6 : p (ψ !₂[v 0, 0, f (v 0)]) = e.symm v := by
            rw [← h2]
            exact proj_apply hψ v _
          exact ⟨_, Or.inl ⟨(hK.symm.subset (Or.inl ⟨v 0, rfl⟩)).1,
            by rwa [hD, mem_preimage, h6]⟩, h6⟩

/-- **Resolutions of a crossing of a curve diagram.** Every crossing has both resolutions, and they
can be chosen such that their projections are the two resolutions of the projection of the link, as
a curve diagram of the surface. -/
theorem exists_isResolution (h : IsCrossingChart o p K e ψ) : ∃ K₀ K₁,
    IsSmoothedOver o p e ψ false K K₀ ∧ IsSmoothedOver o p e ψ true K K₁ ∧
      MarkedSurface.IsResolution ∅ (p '' K) (e.symm 0) (p '' K₁) (p '' K₀) := by
  obtain ⟨K₀, h0, h0', h0''⟩ := exists_isSmoothedOver h false
  obtain ⟨K₁, h1, h1', h1''⟩ := exists_isSmoothedOver h true
  obtain ⟨hψ, f, g, -, -, -, hK⟩ := h
  let j : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  have hj : ∀ v, j v = ⟨v 0, v 1⟩ := fun v => by
    show Complex.orthonormalBasisOneI.repr.symm v = _
    rw [Complex.orthonormalBasisOneI_repr_symm_apply]
    exact Complex.mk_eq_add_mul_I _ _ |>.symm
  have htgt : (e.transHomeomorph j).target = univ := by simp [hψ.1]
  have hsymm : ∀ v, e.transHomeomorph j (e.symm v) = j v := fun v =>
    congrArg j (e.right_inv (by simp [hψ.1]))
  have himg : ∀ (T : Set (EuclideanSpace ℝ (Fin 2))) (Z : Set ℂ), (∀ v, v ∈ T ↔ j v ∈ Z) →
      e.transHomeomorph j '' (e.symm '' T) = Z ∩ (e.transHomeomorph j).target := by
    intro T Z hT
    rw [htgt, inter_univ]
    ext z
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [hsymm]
      exact (hT v).1 hv
    · intro hz
      exact ⟨_, ⟨j.symm z, (hT _).2 (by rwa [j.apply_symm_apply]), rfl⟩, by
        rw [hsymm, j.apply_symm_apply]⟩
  refine ⟨K₀, K₁, h0, h1, e.transHomeomorph j, e.map_target (by simp [hψ.1]), ?_, ?_, ?_, ?_, ?_,
    ?_, h1', h0'⟩
  · rw [hsymm, hj]
    rfl
  · rw [htgt]
    exact subset_univ _
  · simp
  · show _ '' (p '' K ∩ e.source) = _
    rw [show p '' K ∩ e.source = e.symm '' {v | v 0 = 0 ∨ v 1 = 0} from ?_]
    · refine himg _ _ fun v => ?_
      rw [hj]
      rfl
    · rw [← image_inter_preimage, hK]
      ext y
      constructor
      · rintro ⟨_, ⟨t, rfl⟩ | ⟨t, rfl⟩, rfl⟩
        · exact ⟨!₂[t, 0], Or.inr rfl, (proj_apply hψ !₂[t, 0] _).symm⟩
        · exact ⟨!₂[0, t], Or.inl rfl, (proj_apply hψ !₂[0, t] _).symm⟩
      · rintro ⟨v, hv | hv, rfl⟩
        · refine ⟨_, Or.inr ⟨v 1, rfl⟩, ?_⟩
          rw [← hv]
          exact proj_apply hψ v _
        · refine ⟨_, Or.inl ⟨v 0, rfl⟩, ?_⟩
          rw [← hv]
          exact proj_apply hψ v _
  · show _ '' (p '' K₁ ∩ e.source) = _
    rw [h1'']
    refine himg _ _ fun v => ?_
    rw [hj]
    simp [MarkedSurface.smoothing, MarkedSurface.cross]
  · show _ '' (p '' K₀ ∩ e.source) = _
    rw [h0'']
    refine himg _ _ fun v => ?_
    rw [hj]
    simp [MarkedSurface.smoothing, MarkedSurface.cross]

end General

/-! ### The standard smoothings -/

/-- The middle lines of the two bands of the standard crossing, at half scale, and the middle lines
of its smoothings. -/
theorem isSmoothedOver_arcs (b : Bool) (c : ℝ) (hc : c = if b then 1 else -1) :
    IsSmoothedOver (Manifold.Orientation.euclidean 3) (fun q => !₂[q 0, q 1])
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))) id b
      (range (fun t => (1 / 2 : ℝ) • overStrip (t, 0)) ∪
        range fun t => (1 / 2 : ℝ) • underStrip (t, 0))
      {q | q 2 = 0 ∧ |2 * q 0 + c * (2 * q 1)| = smoothAbs (2 * q 1 - c * (2 * q 0))} := by
  have hc2 : c * c = 1 := by cases b <;> simp [hc]
  have hvec : ∀ q : EuclideanSpace ℝ (Fin 3), q = !₂[q 0, q 1, q 2] := fun q => by
    ext i
    fin_cases i <;> rfl
  have hover : ∀ t, (1 / 2 : ℝ) • overStrip (2 * t, 0) = !₂[t, 0, hill (2 * t) / 2] := fun t => by
    ext i
    fin_cases i <;> simp [overStrip]
    ring
  have hunder : ∀ t, (1 / 2 : ℝ) • underStrip (2 * t, 0) = !₂[0, t, -hill (2 * t) / 2] :=
    fun t => by
      ext i
      fin_cases i <;> simp [underStrip]
      ring
  have hK : range (fun t => (1 / 2 : ℝ) • overStrip (t, 0)) ∪
      range (fun t => (1 / 2 : ℝ) • underStrip (t, 0)) =
        range (fun x => !₂[x, 0, hill (2 * x) / 2]) ∪
          range fun y => !₂[0, y, -hill (2 * y) / 2] := by
    have h2 : Function.Surjective fun t : ℝ => 2 * t := fun t => ⟨t / 2, by ring⟩
    rw [← h2.range_comp fun t => (1 / 2 : ℝ) • overStrip (t, 0),
      ← h2.range_comp fun t => (1 / 2 : ℝ) • underStrip (t, 0)]
    simp only [Function.comp_def, hover, hunder]
  have hD : ∀ q : EuclideanSpace ℝ (Fin 3), q ∈ (fun q => !₂[q 0, q 1]) ⁻¹'
      ((OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))).symm '' closedBall 0 1) ↔
        q 0 ^ 2 + q 1 ^ 2 ≤ 1 := fun q => by
    show !₂[q 0, q 1] ∈ id '' closedBall 0 1 ↔ _
    rw [image_id, mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), norm_sq_plane]
    rfl
  obtain ⟨α, hα, hαr, hαb⟩ := exists_arc hc2 (one_mul 1)
  obtain ⟨β, hβ, hβr, hβb⟩ := exists_arc (s := -1) hc2 (by norm_num)
  have h1c : !₂[0, 1 * c] = (!₂[0, if b then 1 else -1] : EuclideanSpace ℝ (Fin 2)) := by
    rw [one_mul, hc]
  have h2c : !₂[0, -1 * c] = (!₂[0, -if b then 1 else -1] : EuclideanSpace ℝ (Fin 2)) := by
    rw [neg_one_mul, hc]
  rw [hK]
  refine ⟨⟨_, ⟨isVerticalChart_id, fun x => hill (2 * x) / 2, fun y => -hill (2 * y) / 2,
    (contDiff_hill.comp (by fun_prop)).div_const _,
    (contDiff_hill.comp (by fun_prop)).neg.div_const _, ?_, inter_univ _⟩, rfl⟩, ?_,
    α.cast rfl h1c.symm, β.cast rfl h2c.symm, 0, hα, hβ, ?_, ?_, continuousOn_const, ?_⟩
  · norm_num [hill_zero]
  · have hill0 : ∀ x : ℝ, 1 < x ^ 2 → hill (2 * x) = 0 := fun x hx => hill_of_one_le <| by
      rw [← one_le_sq_iff_one_le_abs]
      nlinarith
    have habs : ∀ x : ℝ, 1 < x ^ 2 → smoothAbs (2 * x) = |2 * x| := fun x hx =>
      smoothAbs_eq_abs (by nlinarith)
    ext q
    simp only [mem_sdiff, hD, not_le]
    refine and_congr_left fun hq => ⟨fun ⟨h2, hu⟩ => ?_, ?_⟩
    · have h3 := smoothAbs_mul_self (2 * q 1 - c * (2 * q 0))
      rw [← hu, abs_mul_abs_self] at h3
      have h4 : q 0 * q 1 = 0 := by
        by_cases h : 2 ≤ (2 * q 1 - c * (2 * q 0)) * (2 * q 1 - c * (2 * q 0))
        · rw [Real.smoothTransition.zero_of_nonpos (by linarith)] at h3
          have h5 : c * (q 0 * q 1) = 0 := by
            linear_combination h3 / 16 + (q 0 ^ 2 - q 1 ^ 2) / 4 * hc2
          exact (mul_eq_zero.1 h5).resolve_left fun h => by simp [h] at hc2
        · have h5 := Real.smoothTransition.le_one
            (2 - (2 * q 1 - c * (2 * q 0)) * (2 * q 1 - c * (2 * q 0)))
          have h6 : (2 * q 0 + c * (2 * q 1)) * (2 * q 0 + c * (2 * q 1)) +
              (2 * q 1 - c * (2 * q 0)) * (2 * q 1 - c * (2 * q 0)) =
                8 * (q 0 ^ 2 + q 1 ^ 2) := by
            linear_combination 4 * (q 0 ^ 2 + q 1 ^ 2) * hc2
          linarith
      rcases mul_eq_zero.1 h4 with h | h
      · refine Or.inr ⟨q 1, ?_⟩
        rw [hvec q, h, h2]
        simp [hill0 _ (show 1 < q 1 ^ 2 by simpa [h] using hq)]
      · refine Or.inl ⟨q 0, ?_⟩
        rw [hvec q, h, h2]
        simp [hill0 _ (show 1 < q 0 ^ 2 by simpa [h] using hq)]
    · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · have hx : 1 < x ^ 2 := by simpa using hq
        refine ⟨by simp [hill0 _ hx], ?_⟩
        rcases mul_self_eq_one_iff.1 hc2 with rfl | rfl <;> simp [smoothAbs_neg, habs _ hx]
      · have hy : 1 < y ^ 2 := by simpa using hq
        refine ⟨by simp [hill0 _ hy], ?_⟩
        rcases mul_self_eq_one_iff.1 hc2 with rfl | rfl <;> simp [habs _ hy]
  · show Disjoint (range α) (range β)
    rw [hαr, hβr]
    refine disjoint_left.2 fun v hv hv' => ?_
    linarith [smoothAbs_pos (2 * (v 1 - c * v 0)), hv.1, hv'.1]
  · show range α ∪ range β ⊆ _
    rw [← h1c, ← h2c]
    refine union_subset (hαb.trans (union_subset_union_right _ ?_))
      (hβb.trans (union_subset_union_right _ ?_))
    · rintro v (rfl | rfl)
      exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
    · rintro v (rfl | rfl)
      exacts [Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))]
  · show _ = (fun v : EuclideanSpace ℝ (Fin 2) => !₂[v 0, v 1, 0]) '' (range α ∪ range β)
    have e1 : ∀ x y : ℝ, 2 * y - c * (2 * x) = 2 * (y - c * x) := fun x y => by ring
    have e2 : ∀ x y : ℝ, 2 * x + c * (2 * y) = 2 * (x + c * y) := fun x y => by ring
    ext q
    constructor
    · rintro ⟨⟨h2, hu⟩, hq⟩
      rw [hD] at hq
      rw [e1, e2] at hu
      have h4 : |q 1 - c * q 0| ≤ 1 := by
        have h3 := abs_le_smoothAbs (2 * (q 1 - c * q 0))
        rw [← hu, abs_mul, abs_mul, abs_two] at h3
        have h5 := sq_le_sq.2 (le_of_mul_le_mul_left h3 two_pos)
        have h6 : (q 1 - c * q 0) ^ 2 + (q 0 + c * q 1) ^ 2 = 2 * (q 0 ^ 2 + q 1 ^ 2) := by
          linear_combination (q 0 ^ 2 + q 1 ^ 2) * hc2
        rw [← sq_le_one_iff_abs_le_one]
        linarith
      refine ⟨!₂[q 0, q 1], ?_, by rw [hvec q, h2]; rfl⟩
      rw [hαr, hβr]
      rcases abs_choice (2 * (q 0 + c * q 1)) with h | h <;> rw [h] at hu
      · refine Or.inl ⟨?_, h4⟩
        show 1 * (q 0 + c * q 1) = smoothAbs (2 * (q 1 - c * q 0)) / 2
        linarith
      · refine Or.inr ⟨?_, h4⟩
        show -1 * (q 0 + c * q 1) = smoothAbs (2 * (q 1 - c * q 0)) / 2
        linarith
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨rfl, ?_⟩, (hD _).2 ?_⟩
      · show |2 * v 0 + c * (2 * v 1)| = smoothAbs (2 * v 1 - c * (2 * v 0))
        rw [e1, e2]
        rw [hαr, hβr] at hv
        have h1 := smoothAbs_pos (2 * (v 1 - c * v 0))
        rcases hv with ⟨h, -⟩ | ⟨h, -⟩
        · rw [abs_of_pos] <;> linarith
        · rw [abs_of_neg] <;> linarith
      · show v 0 ^ 2 + v 1 ^ 2 ≤ 1
        rw [← norm_sq_plane, sq_le_one_iff₀ (norm_nonneg _), ← mem_closedBall_zero_iff]
        exact hv.elim (fun h => union_ends_subset hc2 (one_mul 1) (hαb h))
          fun h => union_ends_subset hc2 (by norm_num) (hβb h)

/-- **The standard smoothings.** At half scale, the middle lines of the bands of the standard
`0`-smoothing `Skein.zeroSmoothing` are the `0`-resolution of those of the standard crossing. -/
theorem isSmoothedOver_zeroSmoothing :
    IsSmoothedOver (Manifold.Orientation.euclidean 3) (fun q => !₂[q 0, q 1])
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))) id false
      (range (fun t => (1 / 2 : ℝ) • overStrip (t, 0)) ∪
        range fun t => (1 / 2 : ℝ) • underStrip (t, 0))
      {q | q 2 = 0 ∧ |2 * q 1 - 2 * q 0| = smoothAbs (2 * q 0 + 2 * q 1)} := by
  convert isSmoothedOver_arcs false (-1) rfl using 4 with q
  rw [← abs_neg]
  ring_nf

/-- **The standard smoothings.** At half scale, the middle lines of the bands of the standard
`∞`-smoothing `Skein.inftySmoothing` are the `1`-resolution of those of the standard crossing. -/
theorem isSmoothedOver_inftySmoothing :
    IsSmoothedOver (Manifold.Orientation.euclidean 3) (fun q => !₂[q 0, q 1])
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))) id true
      (range (fun t => (1 / 2 : ℝ) • overStrip (t, 0)) ∪
        range fun t => (1 / 2 : ℝ) • underStrip (t, 0))
      {q | q 2 = 0 ∧ |2 * q 0 + 2 * q 1| = smoothAbs (2 * q 1 - 2 * q 0)} := by
  simpa using isSmoothedOver_arcs true 1 rfl

end Published2.LinkProjection.SmoothedDiscSanity

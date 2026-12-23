/-
The signs of a function cutting both sides of a splitting along a pair of disc systems.
-/
import Canon.Bridge.Proofs.Waldhausen.PairCut

/-!
# The signs of a double cut

For a pair of systems on opposite sides with disjoint slabs the function that cuts both sides has
the signs of the handle model in the slabs of either system, read with the opposite sign in those
of the second, and the signs of the splitting function off all slabs.  A point where a cut is
negative is joined, where it stays negative, to a point of the other side.

## Main results

* `StandardForms.CassonGordon.exists_segment_neg`
* `StandardForms.CassonGordon.pos_iff_chart_left`, `StandardForms.CassonGordon.pos_iff_chart_right`
* `StandardForms.CassonGordon.pos_iff_off`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise WaldhausenSphere
open scoped Manifold ContDiff

noncomputable section

namespace StandardForms.CassonGordon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h f₀ : N → ℝ}

/-- A point of a slab where the model is negative is joined, where it is negative, to a point of
the slab on the negative side. -/
theorem exists_segment_neg (D : DiscSystem h) (i : Fin D.card) {p : ℂ × ℝ}
    (hp : p ∈ slab (D.height i)) (hneg : handleModel (D.height i) p < 0) :
    ∃ J : Set N, IsPreconnected J ∧ D.chart i p ∈ J ∧
      (∀ y ∈ J, ∃ q ∈ slab (D.height i), handleModel (D.height i) q < 0 ∧ D.chart i q = y) ∧
      ∃ y ∈ J, h y < 0 := by
  set τ := D.height i
  have hτ := D.height_pos i
  have hr : ‖p.1‖ ≤ 1 + τ := mem_closedBall_zero_iff.1 hp.1
  -- a unit direction of the point
  obtain ⟨u, hu, hpu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ p.1 = ‖p.1‖ • u := by
    by_cases h0 : p.1 = 0
    · exact ⟨1, norm_one, by simp [h0]⟩
    · exact ⟨‖p.1‖⁻¹ • p.1, by simp [h0], (smul_inv_smul₀ (norm_ne_zero_iff.2 h0) _).symm⟩
  set γ : ℝ → ℂ × ℝ := fun b => (b • u, p.2)
  have hnorm : ∀ b ∈ Icc ‖p.1‖ (1 + τ), ‖(γ b).1‖ = b := fun b hb => by
    simp [γ, hu, abs_of_nonneg ((norm_nonneg p.1).trans hb.1)]
  have hmem : ∀ b ∈ Icc ‖p.1‖ (1 + τ), γ b ∈ slab τ ∧ handleModel τ (γ b) < 0 := by
    intro b hb
    refine ⟨⟨mem_closedBall_zero_iff.2 ((hnorm b hb).trans_le hb.2), hp.2⟩, lt_of_le_of_lt ?_ hneg⟩
    show 1 - ‖(γ b).1‖ ^ 2 - _ ≤ 1 - ‖p.1‖ ^ 2 - _
    rw [hnorm b hb]
    have := pow_le_pow_left₀ (norm_nonneg p.1) hb.1 2
    linarith
  refine ⟨(fun b => D.chart i (γ b)) '' Icc ‖p.1‖ (1 + τ), ?_, ⟨‖p.1‖, left_mem_Icc.2 hr, ?_⟩, ?_,
    _, mem_image_of_mem _ (right_mem_Icc.2 hr), ?_⟩
  · exact isPreconnected_Icc.image _ ((D.chart i).continuousOn.comp
      ((continuous_id.smul continuous_const).prodMk continuous_const).continuousOn
      fun b hb => D.slab_subset i (hmem b hb).1)
  · show D.chart i (γ ‖p.1‖) = _
    rw [show γ ‖p.1‖ = p from Prod.ext hpu.symm rfl]
  · rintro _ ⟨b, hb, rfl⟩
    exact ⟨γ b, (hmem b hb).1, (hmem b hb).2, rfl⟩
  · have hend := right_mem_Icc.2 hr
    refine not_le.1 fun hle => ?_
    have := ((D.isMeridianChart i).nonneg_iff (D.slab_subset i (hmem _ hend).1)).1 hle
    rw [hnorm _ hend] at this
    linarith

variable {P : SystemPair f₀ h} (C : PairCut P)

/-- The cut of both sides is positive only on the positive side, off the second slabs. -/
theorem pos_of_pos_off {x : N} (hx : x ∉ P.right.slabs) (hg : 0 < C.g x) : 0 < h x := by
  have h2 : 0 < -C.g₂ x := C.isCut_left'.pos_of_pos hg
  exact (signsAgree_of_isCut (h := h) (k := fun x => -C.g₂ x) (fun _ => rfl) C.isCut_right
    fun _ => rfl).pos_iff x hx |>.1 h2

/-- The cut of both sides is negative only where the first cut is. -/
theorem neg_of_neg {x : N} (hg : C.g x < 0) : C.g₁ x < 0 :=
  neg_pos.1 (C.isCut_right'.pos_of_pos (neg_pos.2 hg))

/-- In the slabs of the first system the cut of both sides has the signs of the model. -/
theorem pos_iff_chart_left (i : Fin P.left.card) {p : ℂ × ℝ}
    (hp : p ∈ slab (P.left.height i)) :
    (0 < C.g (P.left.chart i p) ↔ 0 < handleModel (P.left.height i) p) ∧
      (C.g (P.left.chart i p) = 0 ↔ handleModel (P.left.height i) p = 0) := by
  have hoff : ∀ q ∈ slab (P.left.height i), P.left.chart i q ∉ P.right.slabs := fun q hq =>
    disjoint_left.1 C.disjoint_slabs (P.left.mem_slabs hq)
  have hz : ∀ q ∈ slab (P.left.height i),
      (C.g (P.left.chart i q) = 0 ↔ handleModel (P.left.height i) q = 0) := fun q hq =>
    (C.eq_zero_iff _ (hoff q hq)).trans (C.isCut_left.eq_zero_iff_chart i q hq)
  refine ⟨⟨fun hg => ?_, fun hm => ?_⟩, hz p hp⟩
  · -- otherwise the segment to the negative side has a zero of the cut
    rcases lt_trichotomy (handleModel (P.left.height i) p) 0 with hm | hm | hm
    · obtain ⟨J, hJ, hpJ, hJm, y, hy, hy0⟩ := exists_segment_neg P.left i hp hm
      have hy' : C.g y ≤ 0 := by
        obtain ⟨q, hq, -, rfl⟩ := hJm y hy
        exact not_lt.1 fun hlt => (pos_of_pos_off C (hoff q hq) hlt).not_gt hy0
      obtain ⟨y', hy'J, h0⟩ := hJ.intermediate_value hy hpJ
        C.isCut_left'.contMDiff.continuous.continuousOn ⟨hy', hg.le⟩
      obtain ⟨q, hq, hqm, rfl⟩ := hJm y' hy'J
      exact absurd ((hz q hq).1 h0) hqm.ne
    · exact absurd ((hz p hp).2 hm) hg.ne'
    · exact hm
  · refine (not_lt.1 fun hlt => ?_).lt_of_ne fun h0 => hm.ne' ((hz p hp).1 h0.symm)
    exact (neg_of_neg C hlt).not_ge ((C.isCut_left.pos_iff_chart i p hp).2 hm).le

/-- In the slabs of the second system it has the signs of the opposite of the model. -/
theorem pos_iff_chart_right (i : Fin P.right.card) {p : ℂ × ℝ}
    (hp : p ∈ slab (P.right.height i)) :
    (0 < -C.g (P.right.chart i p) ↔ 0 < handleModel (P.right.height i) p) ∧
      (-C.g (P.right.chart i p) = 0 ↔ handleModel (P.right.height i) p = 0) := by
  have hn : P.right.chart i p ∉ C.left'.slabs := by
    rw [C.left'_slabs]
    exact disjoint_right.1 C.disjoint_slabs (P.right.mem_slabs hp)
  have h1 := C.isCut_left'.pos_iff _ hn
  have h2 := C.isCut_left'.eq_zero_iff _ hn
  rw [← C.isCut_right.pos_iff_chart i p hp, ← C.isCut_right.eq_zero_iff_chart i p hp]
  simp only [neg_eq_zero] at h2 ⊢
  exact ⟨⟨fun hg => (not_le.1 fun hle => by
      rcases eq_or_lt_of_le hle with he | hlt
      · linarith [h2.2 he]
      · linarith [h1.2 (neg_pos.2 hlt)]), fun hg => (neg_pos.2 (not_le.1 fun hle => by
      rcases eq_or_lt_of_le hle with he | hlt
      · linarith [h2.1 he.symm]
      · linarith [h1.1 hlt]))⟩, h2⟩

/-- Off all slabs it has the signs of the splitting function. -/
theorem pos_iff_off {x : N} (hL : x ∉ P.left.slabs) (hR : x ∉ P.right.slabs) :
    (0 < C.g x ↔ 0 < h x) ∧ (C.g x = 0 ↔ h x = 0) := by
  have hs := signsAgree_of_isCut (h := h) (k := fun x => -C.g₂ x) (fun _ => rfl) C.isCut_right
    fun _ => rfl
  have hL' : x ∉ C.left'.slabs := C.left'_slabs.symm ▸ hL
  exact ⟨(C.isCut_left'.pos_iff x hL').trans (hs.pos_iff x hR),
    (C.isCut_left'.eq_zero_iff x hL').trans (hs.eq_zero_iff x hR)⟩

end StandardForms.CassonGordon

import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxCone
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ReplaceTransverse

/-!
# Subdivisions adapted to a system of boxes

All sufficiently short intervals of parameters of a curve have their inner parameters, after a
shift, in the core of one box of the system.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {A B : CurveDiagram S} (W : BoxSystem A B)

/-- Near an inner parameter in the core of a box all parameters are in it. -/
lemma Box.core_mem_nhds (X : Box A B) {t : ℝ} (ht : t ∈ X.core)
    (hi : t ∈ innerDomain (B.isArc X.curve)) : X.core ∈ 𝓝 t := by
  obtain ⟨⟨hI, hp⟩, hu⟩ := ht
  have hd : X.domain ∈ 𝓝 t := inter_mem (Icc_mem_nhds hI.1 hI.2)
    (mem_of_superset ((isOpen_innerDomain _).mem_nhds hi) (innerDomain_subset _))
  have hc := ((GraphRegion.continuous_apply 0).continuousAt.comp
    ((X.continuousOn_point B.isShapedCurves X.source).continuousAt hd))
  filter_upwards [Ioo_mem_nhds hI.1 hI.2, mem_of_superset ((isOpen_innerDomain _).mem_nhds hi)
    (innerDomain_subset _), hc.eventually_mem (isOpen_Ioo.mem_nhds hu)] with u h1 h2 h3
  exact ⟨⟨h1, h2⟩, h3⟩

/-- Near an end of an arc the inner parameters are in the core of the box there. -/
lemma Box.IsAtEnd.eventually_core {X : Box A B} {e : Fin B.numCurves × Bool} (hX : X.IsAtEnd e)
    (he : B.isArc e.1 = true) :
    ∀ᶠ t in 𝓝 (endParam e.2), t ∈ Ioo X.left X.right ∧ (t ∈ innerDomain true → t ∈ X.core) := by
  have hc := ((GraphRegion.continuous_apply 0).continuousAt.comp_continuousWithinAt
    (X.continuousOn_point B.isShapedCurves X.source _ (hX.end_mem_domain he)))
  have hlt : X.point B.curve (endParam e.2) 0 < X.region.b := by
    rw [Box.point, hX.curve_eq, hX.vertex_eq, hX.apply_vertex]
    simpa [planePoint] using X.region.lt
  filter_upwards [eventually_nhdsWithin_iff.1 (hc.eventually (gt_mem_nhds hlt)),
    isOpen_Ioo.mem_nhds hX.end_mem] with t h1 h2
  refine ⟨h2, fun ht => hX.subset_core t ⟨Ioo_subset_Icc_self h2, ht⟩ ?_⟩
  have hd : t ∈ X.domain := ⟨Ioo_subset_Icc_self h2, by
    rw [hX.curve_eq, he]; exact innerDomain_subset true ht⟩
  have := h1 hd
  rwa [Function.comp_apply, Box.point, hX.curve_eq] at this

/-- Every short interval of parameters of a curve lies, after a shift, in one box, its inner
parameters in the core. -/
theorem BoxSystem.exists_subdivision (i : Fin B.numCurves) :
    ∃ N : ℕ, 8 ≤ N ∧ ∀ z ∈ paramDomain (B.isArc i),
      ∃ x, (W.box x).curve = i ∧ ∃ l : ℤ, IsShift (B.isArc i) l ∧
        ∀ t ∈ Icc (z - 3 / N) (z + 3 / N),
          t + l ∈ Ioo (W.box x).left (W.box x).right ∧
            (t ∈ innerDomain (B.isArc i) → t + l ∈ (W.box x).core) := by
  set U : (B.ends ⊕ Fin W.numInner) × ℤ → Set ℝ := fun p =>
    _root_.interior {t | (W.box p.1).curve = i ∧ IsShift (B.isArc i) p.2 ∧
      t + (p.2 : ℝ) ∈ Ioo (W.box p.1).left (W.box p.1).right ∧
        (t ∈ innerDomain (B.isArc i) → t + (p.2 : ℝ) ∈ (W.box p.1).core)}
  have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ p, U p := fun t ht => by
    rcases mem_innerDomain_or_eq_endParam (B.Icc_subset_paramDomain i ht) with hi | ⟨hi, b, rfl⟩
    · have key : ∀ x, (W.box x).curve = i → ∀ k : ℤ, IsShift (B.isArc i) k →
          t + k ∈ (W.box x).core → t ∈ ⋃ p, U p := fun x hx k hk hm => by
        refine mem_iUnion.2 ⟨(x, k), mem_interior_iff_mem_nhds.2 ?_⟩
        have h1 := (W.box x).core_mem_nhds hm (hx ▸ innerDomain_add hk hi)
        filter_upwards [(continuous_add_const (k : ℝ)).continuousAt.preimage_mem_nhds h1]
          with u hu
        exact ⟨hx, hk, hu.1.1, fun _ => hu⟩
      rcases W.cover i t hi with ⟨e, he, hm⟩ | ⟨m, hm, k, hk, hmem⟩
      · exact key (.inl e) he 0 (fun _ => rfl) (by rw [Int.cast_zero, add_zero]; exact hm)
      · exact key (.inr m) hm k hk hmem
    · set e : B.ends := ⟨(i, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      refine mem_iUnion.2 ⟨(.inl e, 0), mem_interior_iff_mem_nhds.2 ?_⟩
      filter_upwards [(W.endBox_isAtEnd e).eventually_core hi] with u hu
      exact ⟨(W.endBox_isAtEnd e).curve_eq, fun _ => rfl,
        by rw [Int.cast_zero, add_zero]; exact hu.1,
        fun h => by rw [Int.cast_zero, add_zero]; exact hu.2 (hi ▸ h)⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun p => isOpen_interior) hcov
  obtain ⟨N, hN⟩ := exists_nat_gt (max 8 (3 / δ))
  have hN8 : (8 : ℝ) < N := (le_max_left _ _).trans_lt hN
  refine ⟨N, by exact_mod_cast hN8.le, fun z hz => ?_⟩
  have hlt : 3 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ (by linarith)]
    have := (le_max_right (8 : ℝ) _).trans_lt hN
    rw [div_lt_iff₀ hδ] at this
    linarith
  obtain ⟨k, hk, hzk⟩ : ∃ k : ℤ, IsShift (B.isArc i) k ∧ z + k ∈ Icc (0 : ℝ) 1 := by
    cases hi : B.isArc i
    · exact ⟨-⌊z⌋, isShift_of_eq_false rfl _, by push_cast; linarith [Int.floor_le z],
        by push_cast; linarith [Int.lt_floor_add_one z]⟩
    · exact ⟨0, fun _ => rfl, by simpa [hi, paramDomain] using hz⟩
  obtain ⟨⟨x, l⟩, hsub⟩ := hball (z + k) hzk
  have hmem : ∀ t ∈ Icc (z - 3 / N) (z + 3 / N),
      t + k ∈ {u : ℝ | (W.box x).curve = i ∧ IsShift (B.isArc i) l ∧
        u + (l : ℝ) ∈ Ioo (W.box x).left (W.box x).right ∧
          (u ∈ innerDomain (B.isArc i) → u + (l : ℝ) ∈ (W.box x).core)} := fun t ht => by
    refine _root_.interior_subset (hsub ?_)
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hx, hl, -⟩ := hmem z ⟨by linarith [show (0 : ℝ) < 3 / N by positivity],
    by linarith [show (0 : ℝ) < 3 / N by positivity]⟩
  refine ⟨x, hx, k + l, fun h => by rw [hk h, hl h, add_zero], fun t ht => ?_⟩
  obtain ⟨-, -, h1, h2⟩ := hmem t ht
  push_cast
  rw [← add_assoc]
  exact ⟨h1, fun h => h2 (innerDomain_add hk h)⟩

end Canon.MarkedSurface.CurveDiagram

end

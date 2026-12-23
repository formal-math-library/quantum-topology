import Canon.TangleGeneral.Generation.Proofs.Pair.FormSlot
import Canon.TangleGeneral.Generation.Proofs.Pair.Member

/-!
# Pair members between narrower intervals

A pair member stays one in new intervals about its gap, lying inside its outer levels, as the
height increases outside the gap.  So it stays one between intervals inside the old ones: trimming
and shrinking keep pair members.

## Main results

* `TangleGeneral.IsPairProfile.ordConnected_levels`: the times between two outer levels.
* `TangleGeneral.Generation.IsPairCurveIn.isPairMember_inter_box`: new intervals about the gap.
* `TangleGeneral.Generation.IsPairMember.narrower`: members between narrower intervals.
-/

open Set
open scoped ContDiff Matrix

noncomputable section

namespace TangleGeneral

/-- The times at which a pair profile is between two levels outside its gap form an interval. -/
theorem IsPairProfile.ordConnected_levels {D : Set ℝ} {bot bot' lo hi top top' : ℝ} {h : ℝ → ℝ}
    (hh : IsPairProfile D bot lo hi top h) (hD : IsOpen D) (hc : D.OrdConnected)
    (h0 : (0 : ℝ) ∈ D) (hbot : bot' ≤ lo) (htop : hi ≤ top') :
    (D ∩ h ⁻¹' Ioo bot' top').OrdConnected := by
  refine ⟨fun u hu w hw v hv ↦ ?_⟩
  have hvD : v ∈ D := hc.out hu.1 hw.1 hv
  refine ⟨hvD, lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hge ↦ ?_⟩
  · rcases hv.1.eq_or_lt with rfl | huv
    · exact hle.not_gt hu.2.1
    · linarith [(hh.lt_iff_lt_of_le hD hc h0 hvD (hle.trans hbot) hu.1).2 huv, hu.2.1]
  · rcases hv.2.eq_or_lt with rfl | hvw
    · exact hge.not_gt hw.2.2
    · linarith [(hh.lt_iff_lt_of_ge hD hc h0 hvD (htop.trans hge) hw.1).2 hvw, hw.2.2]

namespace Generation

variable {k : ℕ} {K K' : Fin (k + 1) → ℕ} {a b : ∀ i, Fin (K i + 1) → ℝ} {c : ∀ i, Fin (K i)}
  {D : Set ℝ} {γ : ℝ → Fin (k + 1) → ℝ} {lo hi : ∀ i, Fin (K' i + 1) → ℝ}

/-- The times of a pair curve inside a smaller box about its gap are those of its height. -/
theorem IsPairCurveIn.mem_box_iff (h : IsPairCurveIn a b c D γ) {c' : ∀ i, Fin (K' i)}
    (hlow : ∀ i, hi i (c' i).castSucc ≤ b i (c i).castSucc)
    (hup : ∀ i, a i (c i).succ ≤ lo i (c' i).succ)
    (hl : ∀ i, lo i 0 < hi i (c' i).castSucc) (hr : ∀ i, lo i (c' i).succ < hi i (Fin.last _))
    {v : ℝ} (hv : v ∈ D) :
    (∀ i, γ v i ∈ Ioo (lo i 0) (hi i (Fin.last _))) ↔
      γ v (Fin.last k) ∈ Ioo (lo (Fin.last k) 0) (hi (Fin.last k) (Fin.last _)) := by
  refine ⟨fun hb ↦ hb _, fun hb i ↦ ?_⟩
  induction i using Fin.lastCases with
  | last => exact hb
  | cast i =>
    exact ⟨(hl _).trans ((hlow _).trans_lt (h.cell v hv i).1),
      (h.cell v hv i).2.trans ((hup _).trans_lt (hr _))⟩

/-- A pair curve in a smaller box about its gap. -/
theorem IsPairCurveIn.inter_box (h : IsPairCurveIn a b c D γ) {c' : ∀ i, Fin (K' i)}
    (hlow : ∀ i, hi i (c' i).castSucc ≤ b i (c i).castSucc)
    (hup : ∀ i, a i (c i).succ ≤ lo i (c' i).succ)
    (hl : ∀ i, lo i 0 < hi i (c' i).castSucc) (hr : ∀ i, lo i (c' i).succ < hi i (Fin.last _))
    (hbot : a (Fin.last k) 0 ≤ lo (Fin.last k) 0)
    (htop : hi (Fin.last k) (Fin.last _) ≤ b (Fin.last k) (Fin.last _)) :
    IsPairCurveIn lo hi c'
      (D ∩ (fun v ↦ γ v (Fin.last k)) ⁻¹'
        Ioo (lo (Fin.last k) 0) (hi (Fin.last k) (Fin.last _))) γ := by
  have hp := h.profile.mono_levels hbot (hlow (Fin.last k)) (hup (Fin.last k)) htop
  have hcont : ContinuousOn (fun v ↦ γ v (Fin.last k)) D :=
    (continuous_apply _).comp_continuousOn h.smooth.continuousOn
  exact
    { isOpen := hcont.isOpen_inter_preimage h.isOpen isOpen_Ioo
      ordConnected := hp.ordConnected_levels h.isOpen h.ordConnected h.zero_mem
        (hl (Fin.last k)).le (hr (Fin.last k)).le
      zero_mem := ⟨h.zero_mem, (hl _).trans (hp.above 0 h.zero_mem le_rfl),
        (hp.below 0 h.zero_mem le_rfl).trans (hr _)⟩
      bounded := h.bounded.imp fun _ hR v hv ↦ hR v hv.1
      smooth := h.smooth.mono inter_subset_left
      speed := fun v hv ↦ h.speed v hv.1
      forward := h.forward.imp fun _ hξ v hv ↦ hξ v hv.1
      cell := fun v hv i ↦
        ⟨(hlow _).trans_lt (h.cell v hv.1 i).1, (h.cell v hv.1 i).2.trans_le (hup _)⟩
      inside := fun v hv ↦ hv.2
      profile := hp.restrict_levels h.isOpen h.ordConnected h.zero_mem (hl _) (hr _) }

/-- **A pair member stays one in smaller boxes about its gap.** -/
theorem IsPairCurveIn.isPairMember_inter_box (h : IsPairCurveIn a b c D γ) {c' : ∀ i, Fin (K' i)}
    (hlow : ∀ i, hi i (c' i).castSucc ≤ b i (c i).castSucc)
    (hup : ∀ i, a i (c i).succ ≤ lo i (c' i).succ)
    (hl : ∀ i, lo i 0 < hi i (c' i).castSucc) (hr : ∀ i, lo i (c' i).succ < hi i (Fin.last _))
    (hbot : a (Fin.last k) 0 ≤ lo (Fin.last k) 0)
    (htop : hi (Fin.last k) (Fin.last _) ≤ b (Fin.last k) (Fin.last _))
    {w : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ} (hw : ∀ v ∈ D, 0 < w (γ v) ⬝ᵥ deriv γ v) :
    IsPairMember lo hi (γ '' D ∩ {y | ∀ i, y i ∈ Ioo (lo i 0) (hi i (Fin.last _))}) w := by
  refine ⟨c', _, γ, h.inter_box hlow hup hl hr hbot htop, ?_, fun v hv ↦ hw v hv.1⟩
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨mem_image_of_mem γ hv.1, (h.mem_box_iff hlow hup hl hr hv.1).2 hv.2⟩
  · rintro ⟨⟨v, hv, rfl⟩, hy⟩
    exact ⟨v, ⟨hv, hy (Fin.last k)⟩, rfl⟩

/-- **A pair member between intervals inside the old ones** is a pair member. -/
theorem IsPairMember.narrower {a' b' : ∀ i, Fin (K i + 1) → ℝ} {S : Set (Fin (k + 1) → ℝ)}
    {w : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ} (h : IsPairMember a b S w)
    (hlt : ∀ i j, a' i j < b' i j) (hma : ∀ i, Monotone (a' i)) (hmb : ∀ i, Monotone (b' i))
    (hle : ∀ i j, a i j ≤ a' i j) (hge : ∀ i j, b' i j ≤ b i j) :
    IsPairMember a' b' (S ∩ {y | ∀ i, y i ∈ Ioo (a' i 0) (b' i (Fin.last _))}) w := by
  obtain ⟨c, D, γ, hγ, rfl, hw⟩ := h
  exact hγ.isPairMember_inter_box (c' := c) (fun i ↦ hge i _) (fun i ↦ hle i _)
    (fun i ↦ (hlt i 0).trans_le (hmb i (Fin.zero_le _)))
    (fun i ↦ (hma i (Fin.le_last _)).trans_lt (hlt i _)) (hle _ _) (hge _ _) hw

end Generation

end TangleGeneral

import Canon.Other.Proofs.Lemmas.Skein.Encircling.GraphPath

/-!
# Paths that wind once round some of the strands

A path of the plane winds, for the sign `ν`, once round the positions of a set `In` and round none
of a set `Out` when it stays right of `Out`, is right of `In` near both faces, left of `In` in the
middle, and passes `In` below and then above if `ν = 1`, above and then below if `ν = -1`. Any two
such paths are isotopic as strands beside the straight strands at these positions.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space framed)

/-- A path that winds once round the positions in `In` and round none of those in `Out`, for the
sign `ν`. -/
structure IsWinding (ν : ℝ) (In Out : Finset ℝ) (P : ℝ → ℝ × ℝ) : Prop where
  isPath : IsPath P
  gt_out : ∀ y, ∀ x ∈ Out, x < (P y).1
  outer : ∀ y, 1 / 8 ≤ |y| → ∀ x ∈ In, x < (P y).1
  inner : ∀ y, |y| ≤ 1 / 24 → ∀ x ∈ In, (P y).1 < x
  going : ∀ y ∈ Icc (-(1 / 8) : ℝ) (-(1 / 24)), In.Nonempty → ν * (P y).2 < 0
  returning : ∀ y ∈ Icc (1 / 24 : ℝ) (1 / 8), In.Nonempty → 0 < ν * (P y).2

lemma blend_apply_fst (s : ℝ) (a b : ℝ × ℝ) : (blend s a b).1 =
    (1 - Real.smoothTransition s) * a.1 + Real.smoothTransition s * b.1 := rfl

lemma blend_apply_snd (s : ℝ) (a b : ℝ × ℝ) : (blend s a b).2 =
    (1 - Real.smoothTransition s) * a.2 + Real.smoothTransition s * b.2 := rfl

lemma lt_mix {t a b c : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha : c < a) (hb : c < b) :
    c < (1 - t) * a + t * b := by
  rcases ht.2.eq_or_lt with rfl | h
  · simpa using hb
  · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 ha), mul_nonneg ht.1 (sub_nonneg.2 hb.le)]

lemma mix_lt {t a b c : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha : a < c) (hb : b < c) :
    (1 - t) * a + t * b < c := by
  linarith [lt_mix ht (neg_lt_neg ha) (neg_lt_neg hb)]

/-- The segments between two winding paths miss the straight strands. -/
lemma IsWinding.blend_notMem {ν : ℝ} {In Out : Finset ℝ} {P₀ P₁ : ℝ → ℝ × ℝ}
    (h₀ : IsWinding ν In Out P₀) (h₁ : IsWinding ν In Out P₁) (s y : ℝ) :
    graphPt (blend s (P₀ y) (P₁ y)) y ∉ Prod.fst '' lineSet (In ∪ Out) := by
  intro h
  obtain ⟨hx, hz⟩ := mem_image_fst_lineSet.1 h
  simp only [graphPt_zero, graphPt_two, blend_apply_fst, blend_apply_snd] at hx hz
  have ht := LineKink.smoothTransition_mem s
  rcases Finset.mem_union.1 hx with hx | hx
  · rcases le_or_gt (1 / 8) |y| with h8 | h8
    · exact lt_irrefl _ (lt_mix ht (h₀.outer y h8 _ hx) (h₁.outer y h8 _ hx))
    rcases le_or_gt |y| (1 / 24) with h24 | h24
    · exact lt_irrefl _ (mix_lt ht (h₀.inner y h24 _ hx) (h₁.inner y h24 _ hx))
    obtain ⟨hl, hr⟩ := abs_lt.1 h8
    rcases lt_abs.1 h24 with hy | hy
    · have := lt_mix ht (h₀.returning y ⟨hy.le, hr.le⟩ ⟨_, hx⟩)
        (h₁.returning y ⟨hy.le, hr.le⟩ ⟨_, hx⟩)
      nlinarith only [this, hz, show ν * ((1 - Real.smoothTransition s) * (P₀ y).2 +
        Real.smoothTransition s * (P₁ y).2) = 0 by rw [hz, mul_zero]]
    · have hy' : y ∈ Icc (-(1 / 8) : ℝ) (-(1 / 24)) := ⟨hl.le, by linarith⟩
      have := mix_lt ht (h₀.going y hy' ⟨_, hx⟩) (h₁.going y hy' ⟨_, hx⟩)
      nlinarith only [this, hz, show ν * ((1 - Real.smoothTransition s) * (P₀ y).2 +
        Real.smoothTransition s * (P₁ y).2) = 0 by rw [hz, mul_zero]]
  · exact lt_irrefl _ (lt_mix ht (h₀.gt_out y _ hx) (h₁.gt_out y _ hx))

/-- The straight path winds round nothing. -/
lemma isWinding_zero (ν : ℝ) {Out : Finset ℝ} (h : ∀ x ∈ Out, x < 0) :
    IsWinding ν ∅ Out fun _ => 0 where
  isPath := isPath_zero
  gt_out _ := h
  outer _ _ _ hx := absurd hx (Finset.notMem_empty _)
  inner _ _ _ hx := absurd hx (Finset.notMem_empty _)
  going _ _ hne := absurd hne Finset.not_nonempty_empty
  returning _ _ hne := absurd hne Finset.not_nonempty_empty

lemma IsWinding.notMem {ν : ℝ} {In Out : Finset ℝ} {P : ℝ → ℝ × ℝ} (h : IsWinding ν In Out P)
    (y : ℝ) : graphPt (P y) y ∉ Prod.fst '' lineSet (In ∪ Out) := by
  simpa using h.blend_notMem h 0 y

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {φ : Space → M} {C : Set (TangentBundle I M)}
  {L L₀ L₁ : FramedLink I M} {ν : ℝ} {In Out : Finset ℝ} {P₀ P₁ : ℝ → ℝ × ℝ}

/-- Two winding paths give isotopic links. -/
lemma IsStrand.isIsotopic_winding (hS : IsStrand φ C (lineSet (In ∪ Out)) L)
    (h₀ : IsWinding ν In Out P₀) (h₁ : IsWinding ν In Out P₁)
    (hL₀ : HoldsInBox φ C (graphSet P₀ ∪ lineSet (In ∪ Out)) L₀)
    (hL₁ : HoldsInBox φ C (graphSet P₁ ∪ lineSet (In ∪ Out)) L₁) : L₀.IsIsotopic L₁ := by
  rw [← framedGraph_vertical] at hL₀ hL₁
  refine hS.isIsotopic_paths h₀.isPath h₁.isPath isFrame_vertical isFrame_vertical (fun s y => ?_)
    (fun s y _ => h₀.blend_notMem h₁ s y) hL₀ hL₁
  simp

end Canon.Skein.Encircling

/-
Segments between points of the plane in general position, clipped by a horizontal line.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.PlaneGeneric
import Mathlib.Analysis.Convex.Basic

/-!
# Segments between points in general position

Segments between different pairs of points in general position meet at most once, contain none
of the points but their ends, and at most two of them pass through a further point.

## Main results

* `HandleCalculus.Shadow.IsGenericPlane.subsingleton_inter`,
  `HandleCalculus.Shadow.IsGenericPlane.eq_or_eq_of_mem_segment`,
  `HandleCalculus.Shadow.IsGenericPlane.eq_of_three`: the three properties.
* `HandleCalculus.Shadow.exists_clip`: a segment cut off by a horizontal line.
-/

noncomputable section

open Set Function
open Canon.Link (planeCross)

namespace HandleCalculus.Shadow

variable {α : Type*} {V : Finset α} {q : α → ℝ × ℝ} {a b c d e f w : α} {x y : ℝ × ℝ}

/-- A point of a segment is on its line. -/
theorem onPlaneLine_of_mem_segment {A B : ℝ × ℝ} (hx : x ∈ segment ℝ A B) :
    OnPlaneLine A B x := by
  rw [segment_eq_image'] at hx
  obtain ⟨t, -, rfl⟩ := hx
  simp [OnPlaneLine, planeCross]
  ring

/-- A segment contains no other of the points. -/
theorem IsGenericPlane.eq_or_eq_of_mem_segment (h : IsGenericPlane V q) (ha : a ∈ V) (hb : b ∈ V)
    (hw : w ∈ V) (hab : a ≠ b) (hm : q w ∈ segment ℝ (q a) (q b)) : w = a ∨ w = b := by
  by_contra hne
  push Not at hne
  exact h.no_three a ha b hb w hw hab (Ne.symm hne.1) (Ne.symm hne.2)
    (onPlaneLine_of_mem_segment hm)

/-- Segments of different pairs meet at most once. -/
theorem IsGenericPlane.subsingleton_inter (h : IsGenericPlane V q) (ha : a ∈ V) (hb : b ∈ V)
    (hc : c ∈ V) (hd : d ∈ V) (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ({a, b} : Set α) ≠ {c, d}) :
    (segment ℝ (q a) (q b) ∩ segment ℝ (q c) (q d)).Subsingleton := by
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩
  by_contra hxy
  have l1 := onPlaneLine_of_mem_segment hx1
  have l2 := onPlaneLine_of_mem_segment hy1
  have l3 := onPlaneLine_of_mem_segment hx2
  have l4 := onPlaneLine_of_mem_segment hy2
  have hu : q d - q c ≠ 0 := sub_ne_zero.2 fun e => hcd (h.injOn hc hd e.symm)
  obtain ⟨s, hs⟩ := exists_smul_of_planeCross_eq_zero hu l3
  obtain ⟨t, ht⟩ := exists_smul_of_planeCross_eq_zero hu l4
  have key : ∀ r : ℝ, OnPlaneLine x y (q c + r • (q d - q c)) := fun r => by
    rw [OnPlaneLine, show y - x = (t - s) • (q d - q c) by
      linear_combination (norm := module) ht - hs,
      show q c + r • (q d - q c) - x = (r - s) • (q d - q c) by
      linear_combination (norm := module) -hs]
    simp [planeCross]
    ring
  have hqc : OnPlaneLine (q a) (q b) (q c) :=
    OnPlaneLine.trans hxy l1 l2 (by simpa using key 0)
  have hqd : OnPlaneLine (q a) (q b) (q d) :=
    OnPlaneLine.trans hxy l1 l2 (by simpa using key 1)
  have hc' : c = a ∨ c = b := by
    by_contra hn
    push Not at hn
    exact h.no_three a ha b hb c hc hab (Ne.symm hn.1) (Ne.symm hn.2) hqc
  have hd' : d = a ∨ d = b := by
    by_contra hn
    push Not at hn
    exact h.no_three a ha b hb d hd hab (Ne.symm hn.1) (Ne.symm hn.2) hqd
  rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
  · exact hcd rfl
  · exact hne rfl
  · exact hne (pair_comm _ _)
  · exact hcd rfl

/-- At most two of the segments pass through a point that is none of the chosen ones. -/
theorem IsGenericPlane.eq_of_three (h : IsGenericPlane V q) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hd : d ∈ V) (he : e ∈ V) (hf : f ∈ V) (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
    (h1 : ({a, b} : Set α) ≠ {c, d}) (h2 : ({a, b} : Set α) ≠ {e, f})
    (hx : ∀ w ∈ V, q w ≠ x) (m1 : x ∈ segment ℝ (q a) (q b)) (m2 : x ∈ segment ℝ (q c) (q d))
    (m3 : x ∈ segment ℝ (q e) (q f)) : ({c, d} : Set α) = {e, f} := by
  classical
  by_contra h3
  -- segments with a common end meet only there
  have disj : ∀ {a b c d : α}, a ∈ V → b ∈ V → c ∈ V → d ∈ V → a ≠ b → c ≠ d →
      ({a, b} : Set α) ≠ {c, d} → x ∈ segment ℝ (q a) (q b) → x ∈ segment ℝ (q c) (q d) →
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    intro a b c d ha hb hc hd hab hcd hne m1 m2
    have key : ∀ v, v ∈ V → q v ∈ segment ℝ (q a) (q b) → q v ∈ segment ℝ (q c) (q d) → False :=
      fun v hv n1 n2 => hx v hv (h.subsingleton_inter ha hb hc hd hab hcd hne ⟨n1, n2⟩ ⟨m1, m2⟩)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact key _ ha (left_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    · exact key _ ha (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    · exact key _ hb (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    · exact key _ hb (right_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have d1 := disj ha hb hc hd hab hcd h1 m1 m2
  have d2 := disj ha hb he hf hab hef h2 m1 m3
  have d3 := disj hc hd he hf hcd hef h3 m2 m3
  exact h.no_triple a ha b hb c hc d hd e he f hf (by simp; grind) x
    (onPlaneLine_of_mem_segment m1) (onPlaneLine_of_mem_segment m2)
    (onPlaneLine_of_mem_segment m3)

/-- A segment from above a horizontal line to below it, cut off at the line. -/
theorem exists_clip {A B : ℝ × ℝ} {l : ℝ} (hA : l < A.2) (hB : B.2 < l) :
    ∃ R ∈ segment ℝ A B, R.2 = l ∧ R ≠ A ∧ R ≠ B ∧ segment ℝ A R ⊆ segment ℝ A B ∧
      ∀ z ∈ segment ℝ A R, l ≤ z.2 := by
  have hd : 0 < A.2 - B.2 := by linarith
  set r := (A.2 - l) / (A.2 - B.2)
  have hr : r ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  have hm : A + r • (B - A) ∈ segment ℝ A B := by
    rw [segment_eq_image']
    exact ⟨r, hr, rfl⟩
  have h2 : (A + r • (B - A)).2 = l := by
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    have : r * (A.2 - B.2) = A.2 - l := div_mul_cancel₀ _ hd.ne'
    linarith
  refine ⟨_, hm, h2, fun e => hA.ne (h2 ▸ congrArg Prod.snd e), fun e => hB.ne'
    (h2 ▸ congrArg Prod.snd e), (convex_segment A B).segment_subset (left_mem_segment ℝ A B) hm,
    fun z hz => ?_⟩
  rw [segment_eq_image'] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul] at h2 ⊢
  rw [h2]
  nlinarith [hs.1, hs.2]

end HandleCalculus.Shadow

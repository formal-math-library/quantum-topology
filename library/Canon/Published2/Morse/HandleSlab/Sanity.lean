/-
Tests for slabs made of handles of one index.
-/
import Canon.Lemmas.Links2.Morse.DoubleWell
import Canon.Published2.Morse.HandleSlab

/-!
# Slabs made of handles of one index: tests

The function `(x² - 1)² + y²` on the plane has two minima of value `0` and a saddle of value `1`.
The part between the levels `1/2` and `2`, a disc without two smaller discs, is a slab of one handle
of index one and of no other index; the part between `-1` and `1/2` is made of two handles of index
zero; the part between `2` and `3` is an annulus without handles, and a slab of every index.

Turned upside down a slab of handles of index `k` becomes one of handles of the complementary index,
and two slabs of one index, one on top of the other, are a slab of this index.
-/

namespace Published2.Morse.HandleSlabSanity

open Manifold Set
open scoped Manifold ContDiff

section Well

/-- The slabs of the double well are determined by its critical values `0` and `1`. -/
theorem isHandleSlab_well_iff {k : ℕ} {a b : ℝ} (hab : a < b) :
    IsHandleSlab 𝓘(ℝ, ℝ × ℝ) doubleWell k a b ↔ (0 ∈ Icc a b → k = 0 ∧ (0 : ℝ) ∈ Ioo a b) ∧
      ((1 : ℝ) ∈ Icc a b → k = 1 ∧ (1 : ℝ) ∈ Ioo a b) := by
  have mem (h : IsHandleSlab 𝓘(ℝ, ℝ × ℝ) doubleWell k a b) {p : ℝ × ℝ}
      (hp : IsCriticalPoint 𝓘(ℝ, ℝ × ℝ) doubleWell p) (hm : doubleWell p ∈ Icc a b) :
      doubleWell p ∈ Ioo a b :=
    ⟨hm.1.lt_of_ne fun h0 => h.not_isCriticalPoint p (Or.inl h0.symm) hp,
      hm.2.lt_of_ne fun h0 => h.not_isCriticalPoint p (Or.inr h0) hp⟩
  constructor
  · intro h
    have h0 : IsCriticalPoint 𝓘(ℝ, ℝ × ℝ) doubleWell (1, 0) :=
      (isCriticalPoint_doubleWell_iff _).2 (by simp)
    have h1 : IsCriticalPoint 𝓘(ℝ, ℝ × ℝ) doubleWell 0 :=
      (isCriticalPoint_doubleWell_iff _).2 (by simp)
    have e0 : doubleWell (1, 0) = 0 := by simp [doubleWell]
    have e1 : doubleWell 0 = 1 := by simp [doubleWell]
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have hm' := mem h h0 (by rwa [e0])
      exact ⟨(h.morseIndexB_eq _ hm' h0).symm.trans (morseIndexB_doubleWell_of_ne h0 one_ne_zero),
        by rwa [e0] at hm'⟩
    · have hm' := mem h h1 (by rwa [e1])
      exact ⟨(h.morseIndexB_eq _ hm' h1).symm.trans morseIndexB_doubleWell_zero, by rwa [e1] at hm'⟩
  · rintro ⟨h0, h1⟩
    refine ⟨hab, isCompact_doubleWell a b, fun p _ => ContDiffAt.contMDiffAt ?_,
      fun p _ => BoundarylessManifold.isInteriorPoint, fun p hp hc => ?_,
      fun p _ hc => isNondegenerate_doubleWell hc, fun p hp hc => ?_⟩
    · unfold doubleWell
      fun_prop
    · have hm : doubleWell p ∈ Icc a b := by
        rcases hp with hp | hp <;> rw [hp]
        exacts [left_mem_Icc.2 hab.le, right_mem_Icc.2 hab.le]
      have hm' : doubleWell p ∈ Ioo a b := by
        rcases doubleWell_eq hc with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at hm ⊢
        exacts [(h1 hm).2, (h0 hm).2]
      rcases hp with hp | hp <;> rw [hp] at hm'
      exacts [lt_irrefl _ hm'.1, lt_irrefl _ hm'.2]
    · rcases doubleWell_eq hc with ⟨rfl, h⟩ | ⟨h2, h⟩ <;> rw [h] at hp
      · rw [morseIndexB_doubleWell_zero, (h1 (Ioo_subset_Icc_self hp)).1]
      · rw [morseIndexB_doubleWell_of_ne hc h2, (h0 (Ioo_subset_Icc_self hp)).1]

/-- Example: between the levels `1/2` and `2` the double well has one handle, of index one. -/
theorem isHandleSlab_well : IsHandleSlab 𝓘(ℝ, ℝ × ℝ) doubleWell 1 (1 / 2) 2 :=
  (isHandleSlab_well_iff (by norm_num)).2 ⟨fun h => by norm_num at h, fun _ => by norm_num⟩

/-- Example: between the levels `-1` and `1/2` the double well has handles of index zero only. -/
theorem isHandleSlab_well_minima : IsHandleSlab 𝓘(ℝ, ℝ × ℝ) doubleWell 0 (-1) (1 / 2) :=
  (isHandleSlab_well_iff (by norm_num)).2 ⟨fun _ => by norm_num, fun h => by norm_num at h⟩

/-- Example: between the levels `2` and `3` there is no handle, which is a slab of every index. -/
theorem isHandleSlab_well_collar (k : ℕ) : IsHandleSlab 𝓘(ℝ, ℝ × ℝ) doubleWell k 2 3 :=
  (isHandleSlab_well_iff (by norm_num)).2 ⟨fun h => by norm_num at h, fun h => by norm_num at h⟩

/-- Non-example: between the levels `-1` and `2` there are handles of two indices. -/
theorem not_isHandleSlab_well (k : ℕ) :
    ¬ IsHandleSlab 𝓘(ℝ, ℝ × ℝ) doubleWell k (-1) 2 := fun h => by
  obtain ⟨h0, h1⟩ := (isHandleSlab_well_iff (by norm_num)).1 h
  exact zero_ne_one ((h0 (by norm_num)).1.symm.trans (h1 (by norm_num)).1)

/-- Non-example: the levels of a slab are regular. -/
theorem not_isHandleSlab_well_critical (k : ℕ) :
    ¬ IsHandleSlab 𝓘(ℝ, ℝ × ℝ) doubleWell k (1 / 2) 1 := fun h => by
  obtain ⟨-, h1⟩ := (isHandleSlab_well_iff (by norm_num)).1 h
  exact lt_irrefl _ (h1 (by norm_num)).2.2

/-- Non-example: a single level is no slab, even if it is regular. -/
theorem not_isHandleSlab_well_level (k : ℕ) :
    ¬ IsHandleSlab 𝓘(ℝ, ℝ × ℝ) doubleWell k 2 2 := fun h => lt_irrefl _ h.lt

/-- Non-example: a strip of the plane is not compact, and so it is no slab. -/
theorem not_isHandleSlab_strip (k : ℕ) :
    ¬ IsHandleSlab 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p.1) k 0 1 := fun h => by
  obtain ⟨r, hr⟩ := h.isCompact.isBounded.subset_closedBall 0
  have h1 : ((0, |r| + 1) : ℝ × ℝ) ∈ Metric.closedBall 0 r := hr (by simp)
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have h2 := (le_abs_self (|r| + 1)).trans h1.2
  linarith [le_abs_self r]

end Well

section General

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {f : M → ℝ} {k : ℕ} {a b c : ℝ}

/-- **Turned upside down**, a slab of handles of index `k` is one of handles of the complementary
index. -/
theorem isHandleSlab_const_sub (h : IsHandleSlab I f k a b) (c : ℝ) :
    IsHandleSlab I (fun x => c - f x) (Module.finrank ℝ E - k) (c - b) (c - a) := by
  have hI : ∀ x, c - f x ∈ Ioo (c - b) (c - a) → f x ∈ Ioo a b := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine ⟨by linarith [h.lt], ?_, fun x hx => ?_, fun x hx => h.isInteriorPoint x (hI x hx),
    fun x hx => ?_, fun x hx hc => ?_, fun x hx hc => ?_⟩
  · convert h.isCompact using 1
    ext x
    exact ⟨fun hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      fun hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  · have hc : ContDiff ℝ ∞ fun y : ℝ => c - y := contDiff_const.sub contDiff_id
    exact hc.contMDiff.contMDiffAt.comp x
      (h.contMDiffAt x ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  · rw [isCriticalPoint_const_sub_iff]
    exact h.not_isCriticalPoint x (hx.symm.imp (fun h => by linarith) fun h => by linarith)
  · rw [isCriticalPoint_const_sub_iff] at hc
    exact (isNondegenerateCriticalPoint_const_sub_iff c).2 (h.nondegenerate x (hI x hx) hc)
  · rw [isCriticalPoint_const_sub_iff] at hc
    have h1 := morseIndex_const_sub_add (h.isInteriorPoint x (hI x hx))
      ((h.contMDiffAt x (Ioo_subset_Icc_self (hI x hx))).of_le (by norm_cast))
      (h.nondegenerate x (hI x hx) hc) c
    rw [h.morseIndexB_eq x (hI x hx) hc] at h1
    omega

/-- A slab of one index on top of another one of the same index is a slab of this index. -/
theorem isHandleSlab_trans (h : IsHandleSlab I f k a b) (h' : IsHandleSlab I f k b c)
    (hb : ∀ x, f x = b → I.IsInteriorPoint x) : IsHandleSlab I f k a c := by
  have hI : ∀ x, f x ∈ Ioo a c → f x ∈ Ioo a b ∨ f x = b ∨ f x ∈ Ioo b c := fun x hx => by
    rcases lt_trichotomy (f x) b with h0 | h0 | h0
    exacts [Or.inl ⟨hx.1, h0⟩, Or.inr (Or.inl h0), Or.inr (Or.inr ⟨h0, hx.2⟩)]
  refine ⟨h.lt.trans h'.lt, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hc => ?_,
    fun x hx hc => ?_⟩
  · rw [← Icc_union_Icc_eq_Icc h.lt.le h'.lt.le]
    exact h.isCompact.union h'.isCompact
  · rcases le_total (f x) b with h0 | h0
    exacts [h.contMDiffAt x ⟨hx.1, h0⟩, h'.contMDiffAt x ⟨h0, hx.2⟩]
  · rcases hI x hx with h0 | h0 | h0
    exacts [h.isInteriorPoint x h0, hb x h0, h'.isInteriorPoint x h0]
  · rcases hx with h0 | h0
    exacts [h.not_isCriticalPoint x (Or.inl h0), h'.not_isCriticalPoint x (Or.inr h0)]
  · rcases hI x hx with h0 | h0 | h0
    exacts [h.nondegenerate x h0 hc, absurd hc (h.not_isCriticalPoint x (Or.inr h0)),
      h'.nondegenerate x h0 hc]
  · rcases hI x hx with h0 | h0 | h0
    exacts [h.morseIndexB_eq x h0 hc, absurd hc (h.not_isCriticalPoint x (Or.inr h0)),
      h'.morseIndexB_eq x h0 hc]

end General

end Published2.Morse.HandleSlabSanity

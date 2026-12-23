import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Paths through a map on a convex set

Two paths of a subspace with the same ends that come from a convex set by one continuous map into
the subspace, with the same ends there, are homotopic.
-/

noncomputable section

open Set
open scoped unitInterval

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] {S : Set F}
  {V : Type*} [TopologicalSpace V] {V' : Type*} [TopologicalSpace V']

/-- The path is the image under `Θ` of a path in `K` from `x` to `y`. -/
def IsChartPath (Θ : V → F) (K : Set V) (x y : V) {a b : S} (p : Path a b) : Prop :=
  ∃ f : Path x y, ∀ t, f t ∈ K ∧ (p t : F) = Θ (f t)

namespace IsChartPath

variable {Θ : V → F} {K K' : Set V} {x y z : V} {a b c : S} {p p' : Path a b} {q : Path b c}

/-- The first end. -/
lemma left (h : IsChartPath Θ K x y p) : x ∈ K ∧ (a : F) = Θ x := by
  obtain ⟨f, hf⟩ := h
  simpa using hf 0

/-- The last end. -/
lemma right (h : IsChartPath Θ K x y p) : y ∈ K ∧ (b : F) = Θ y := by
  obtain ⟨f, hf⟩ := h
  simpa using hf 1

/-- A path from a set is one from a larger set. -/
lemma mono (h : IsChartPath Θ K x y p) (hKK' : K ⊆ K') : IsChartPath Θ K' x y p := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun t => ⟨hKK' (hf t).1, (hf t).2⟩⟩

/-- A change of the map. -/
lemma comp (h : IsChartPath Θ K x y p) {Θ' : V' → F} {K' : Set V'} {g : V → V'}
    (hg : ContinuousOn g K) (hgK : MapsTo g K K') (he : ∀ v ∈ K, Θ v = Θ' (g v)) :
    IsChartPath Θ' K' (g x) (g y) p := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.map' (hg.mono (range_subset_iff.2 fun t => (hf t).1)), fun t => ⟨hgK (hf t).1, ?_⟩⟩
  exact (hf t).2.trans (he _ (hf t).1)

/-- The reversed path. -/
lemma symm (h : IsChartPath Θ K x y p) : IsChartPath Θ K y x p.symm := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.symm, fun t => hf _⟩

/-- Paths one after the other. -/
lemma trans (h : IsChartPath Θ K x y p) (h' : IsChartPath Θ K y z q) :
    IsChartPath Θ K x z (p.trans q) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  refine ⟨f.trans f', fun t => ?_⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hf _, hf' _]

section Convex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Θ : V → F} {K : Set V} {x y z : V}

/-- Paths from a convex set with the same ends there are homotopic. -/
lemma homotopic (hK : Convex ℝ K) (hΘ : ContinuousOn Θ K) (hS : MapsTo Θ K S)
    (h : IsChartPath Θ K x y p) (h' : IsChartPath Θ K x y p') : p.Homotopic p' := by
  have hxa := h.left.2
  have hyb := h.right.2
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  let g : I × I → V := fun st => (1 - (st.1 : ℝ)) • f st.2 + (st.1 : ℝ) • f' st.2
  have hgK : ∀ st, g st ∈ K := fun st =>
    hK (hf _).1 (hf' _).1 (sub_nonneg.2 st.1.2.2) st.1.2.1 (sub_add_cancel _ _)
  have hg : Continuous g := by fun_prop
  exact ⟨⟨⟨⟨fun st => ⟨Θ (g st), hS (hgK st)⟩, (hΘ.comp_continuous hg hgK).subtype_mk _⟩,
    fun t => Subtype.ext (by simp [g, (hf t).2]), fun t => Subtype.ext (by simp [g, (hf' t).2])⟩,
    fun s t ht => by
      rcases ht with rfl | rfl <;> refine Subtype.ext ?_
      · simp [g, ← add_smul, hxa]
      · simp [g, ← add_smul, hyb]⟩⟩

/-- Two points of a convex set give a path. -/
lemma exists_path (hK : Convex ℝ K) (hΘ : ContinuousOn Θ K) (hS : MapsTo Θ K S) (hx : x ∈ K)
    (hy : y ∈ K) (ha : (a : F) = Θ x) (hb : (b : F) = Θ y) :
    ∃ p : Path a b, IsChartPath Θ K x y p := by
  have hm : ∀ t, Path.segment x y t ∈ K := fun t =>
    hK.segment_subset hx hy (Path.range_segment x y ▸ mem_range_self t)
  exact ⟨⟨⟨fun t => ⟨Θ (Path.segment x y t), hS (hm t)⟩,
    (hΘ.comp_continuous (Path.segment x y).continuous hm).subtype_mk _⟩,
    Subtype.ext (by simp [ha]), Subtype.ext (by simp [hb])⟩,
    Path.segment x y, fun t => ⟨hm t, rfl⟩⟩

/-- A path splits at any point of the convex set. -/
lemma exists_split (hK : Convex ℝ K) (hΘ : ContinuousOn Θ K) (hS : MapsTo Θ K S)
    (h : IsChartPath Θ K x y p) {K₁ K₂ : Set V} (hK₁ : Convex ℝ K₁) (hK₂ : Convex ℝ K₂)
    (h₁ : K₁ ⊆ K) (h₂ : K₂ ⊆ K) (hx : x ∈ K₁) (hz₁ : z ∈ K₁) (hz₂ : z ∈ K₂) (hy : y ∈ K₂) :
    ∃ (m : S) (p₁ : Path a m) (p₂ : Path m b), IsChartPath Θ K₁ x z p₁ ∧
      IsChartPath Θ K₂ z y p₂ ∧ p.Homotopic (p₁.trans p₂) := by
  obtain ⟨p₁, hp₁⟩ := exists_path (a := a) (b := ⟨Θ z, hS (h₁ hz₁)⟩) hK₁ (hΘ.mono h₁)
    (hS.mono_left h₁) hx hz₁ h.left.2 rfl
  obtain ⟨p₂, hp₂⟩ := exists_path (a := (⟨Θ z, hS (h₁ hz₁)⟩ : S)) (b := b) hK₂ (hΘ.mono h₂)
    (hS.mono_left h₂) hz₂ hy rfl h.right.2
  exact ⟨_, p₁, p₂, hp₁, hp₂, h.homotopic hK hΘ hS ((hp₁.mono h₁).trans (hp₂.mono h₂))⟩

end Convex

end IsChartPath

end Canon.Skein

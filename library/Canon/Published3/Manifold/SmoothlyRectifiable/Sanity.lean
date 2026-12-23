/-
Tests of countably rectifiable subsets of a smooth manifold.
-/
import Canon.Published3.Manifold.SmoothlyRectifiable
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Smoothly rectifiable sets, tested

Subsets, countable unions and smooth images of rectifiable sets are rectifiable. In dimension zero
the rectifiable sets are the countable ones. Manifolds of dimension `k` with a countable basis are
`k`-rectifiable, and so is the round sphere in space for `k = 2`. A `k`-rectifiable subset of a
Euclidean space has Hausdorff dimension at most `k`, so that the whole space is not rectifiable in a
lower dimension.
-/

namespace Published3.SmoothlyRectifiableSanity

open Set Metric
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

/-- Subsets of rectifiable sets are rectifiable. -/
theorem IsSmoothlyRectifiable.mono {s t : Set M} (h : IsSmoothlyRectifiable I k t) (hs : s ⊆ t) :
    IsSmoothlyRectifiable I k s := by
  obtain ⟨ι, hι, U, f, hf, ht⟩ := h
  exact ⟨ι, hι, U, f, hf, hs.trans ht⟩

/-- Countable unions of rectifiable sets are rectifiable. -/
theorem IsSmoothlyRectifiable.iUnion {s : ℕ → Set M} (h : ∀ j, IsSmoothlyRectifiable I k (s j)) :
    IsSmoothlyRectifiable I k (⋃ j, s j) := by
  choose ι hι U f hf hs using h
  refine ⟨Σ j, ι j, inferInstance, fun p => U p.1 p.2, fun p => f p.1 p.2, fun p => hf p.1 p.2, ?_⟩
  rw [iUnion_sigma]
  exact iUnion_mono hs

/-- The image of a smooth map on an open set is rectifiable. -/
theorem isSmoothlyRectifiable_image {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin k) → M} (hf : ContMDiffOn (𝓡 k) I ∞ f U) :
    IsSmoothlyRectifiable I k (f '' U) :=
  ⟨Unit, inferInstance, fun _ => U, fun _ => f, fun _ => ⟨hU, hf⟩, (iUnion_const _).ge⟩

/-- Smooth images of rectifiable sets are rectifiable. -/
theorem IsSmoothlyRectifiable.image {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {s : Set M} (h : IsSmoothlyRectifiable I k s) {g : M → M'}
    (hg : ContMDiff I I' ∞ g) : IsSmoothlyRectifiable I' k (g '' s) := by
  obtain ⟨ι, hι, U, f, hf, hs⟩ := h
  refine ⟨ι, hι, U, fun i => g ∘ f i, fun i => ⟨(hf i).1, hg.comp_contMDiffOn (hf i).2⟩, ?_⟩
  refine (image_mono hs).trans ?_
  simp only [image_iUnion, image_comp, subset_refl]

/-- In dimension zero the rectifiable sets are the countable sets. -/
theorem isSmoothlyRectifiable_zero {s : Set M} : IsSmoothlyRectifiable I 0 s ↔ s.Countable := by
  constructor
  · rintro ⟨ι, hι, U, f, hf, hs⟩
    exact (countable_iUnion fun i => (Set.to_countable (U i)).image (f i)).mono hs
  · intro h
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨Empty, inferInstance, fun _ => ∅, Empty.elim, Empty.rec, empty_subset _⟩
    · obtain ⟨g, rfl⟩ := h.exists_eq_range hs
      refine ⟨ℕ, inferInstance, fun _ => univ, fun i _ => g i,
        fun i => ⟨isOpen_univ, contMDiffOn_const⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact mem_iUnion_of_mem i ⟨0, mem_univ _, rfl⟩

/-- A manifold with a countable basis is rectifiable in its own dimension. -/
theorem isSmoothlyRectifiable_univ {N : Type*} [TopologicalSpace N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [IsManifold (𝓡 k) ∞ N] :
    IsSmoothlyRectifiable (𝓡 k) k (univ : Set N) := by
  rcases isEmpty_or_nonempty N with hN | ⟨⟨x₀⟩⟩
  · exact ⟨Empty, inferInstance, fun _ => ∅, Empty.elim, Empty.rec, fun x => hN.elim x⟩
  obtain ⟨c, hc, hu⟩ := _root_.countable_cover_nhds fun x : N =>
    (chartAt (EuclideanSpace ℝ (Fin k)) x).open_source.mem_nhds (mem_chart_source _ x)
  have hne : c.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, biUnion_empty] at hu
    exact notMem_empty x₀ (hu ▸ mem_univ x₀)
  obtain ⟨g, rfl⟩ := hc.exists_eq_range hne
  refine ⟨ℕ, inferInstance, fun i => (chartAt (EuclideanSpace ℝ (Fin k)) (g i)).target,
    fun i => (chartAt (EuclideanSpace ℝ (Fin k)) (g i)).symm,
    fun i => ⟨(chartAt _ (g i)).open_target, contMDiffOn_chart_symm⟩, ?_⟩
  rw [← hu, biUnion_range]
  exact iUnion_mono fun i => (chartAt _ (g i)).symm_image_target_eq_source.ge

/-- The round sphere in space is a rectifiable surface. -/
theorem isSmoothlyRectifiable_sphere :
    IsSmoothlyRectifiable (𝓡 3) 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h := IsSmoothlyRectifiable.image
    (isSmoothlyRectifiable_univ (N := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (contMDiff_coe_sphere (n := 2) (m := ∞))
  rw [image_univ, Subtype.range_coe] at h
  exact h

/-- A rectifiable subset of a Euclidean space has at most the Hausdorff dimension that the name
says. -/
theorem IsSmoothlyRectifiable.dimH_le {m : ℕ} {s : Set (EuclideanSpace ℝ (Fin m))}
    (h : IsSmoothlyRectifiable (𝓡 m) k s) : dimH s ≤ k := by
  obtain ⟨ι, hι, U, f, hf, hs⟩ := h
  refine (dimH_mono hs).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun i => ?_
  refine (dimH_image_le_of_locally_lipschitzOn fun x hx => ?_).trans
    ((dimH_mono (subset_univ (U i))).trans ?_)
  · have h1 : ContDiffAt ℝ 1 (f i) x :=
      ((contMDiffOn_iff_contDiffOn.mp (hf i).2).contDiffAt ((hf i).1.mem_nhds hx)).of_le (by simp)
    obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  · rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]

/-- A Euclidean space is not rectifiable in a lower dimension. -/
theorem not_isSmoothlyRectifiable_univ {m : ℕ} (h : k < m) :
    ¬ IsSmoothlyRectifiable (𝓡 m) k (univ : Set (EuclideanSpace ℝ (Fin m))) := fun h' => by
  have h1 := IsSmoothlyRectifiable.dimH_le h'
  rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin, Nat.cast_le] at h1
  omega

end Published3.SmoothlyRectifiableSanity

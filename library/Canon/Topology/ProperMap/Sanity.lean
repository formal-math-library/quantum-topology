import Canon.Topology.ProperMap
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Sets.Compacts

/-!
# Tests for proper maps

The tests compare `ContinuousMap.IsProper` with Mathlib's `IsProperMap`, prove the properties of
proper maps that the construction of the induced map on cohomology with compact supports uses,
and give examples: the inclusion of a closed subspace, homeomorphisms, maps from compact spaces
and the absolute value on the real line. Constant maps on non-compact spaces, the inclusion of
an open interval in the line and the exponential function are not proper.
-/

namespace ContinuousMap

open Set Filter TopologicalSpace

variable {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-! ### Comparison with Mathlib's proper maps -/

/-- A map which is proper in the sense of Mathlib, that is, universally closed, is proper. -/
theorem isProper_of_isProperMap (f : C(M, N)) (h : IsProperMap f) : f.IsProper :=
  fun _ hL => h.isCompact_preimage hL

/-- For maps to a Hausdorff space whose topology is determined by its compact subsets, for
instance a locally compact Hausdorff space such as a manifold, the proper maps are the proper
maps of Mathlib. -/
theorem isProper_iff_isProperMap [T2Space N] [CompactlyCoherentSpace N] (f : C(M, N)) :
    f.IsProper ↔ IsProperMap f := by
  rw [isProperMap_iff_isCompact_preimage]
  exact ⟨fun h => ⟨f.continuous, fun K hK => h K hK⟩, fun h L hL => h.2 hL⟩

/-- Without the Hausdorff property the two notions differ: the map of a point to the open point
of the Sierpiński space is proper, and it is not a closed map. -/
theorem isProper_const_true_and_not_isProperMap :
    (const PUnit True).IsProper ∧ ¬ IsProperMap (const PUnit True) := by
  refine ⟨fun L _ => (Set.toFinite _).isCompact, fun h => ?_⟩
  have hc : IsClosed ((const PUnit True) '' univ) := h.isClosedMap _ isClosed_univ
  have hmem : False ∈ closure ((const PUnit True) '' univ) := by
    rw [mem_closure_iff]
    intro o ho hFo
    refine ⟨True, ?_, ⟨PUnit.unit, mem_univ _, rfl⟩⟩
    rcases (isOpen_iff_mem_nhds.1 ho) False hFo with h2
    rw [nhds_false] at h2
    have : o = univ := by simpa using h2
    rw [this]
    exact mem_univ _
  rw [hc.closure_eq] at hmem
  obtain ⟨_, _, h3⟩ := hmem
  exact (true_ne_false h3).elim

/-! ### Properties -/

/-- The identity map is proper. -/
theorem isProper_id : (ContinuousMap.id M).IsProper := fun _ hL => hL

/-- A composite of proper maps is proper. -/
theorem IsProper.comp {g : C(N, P)} {f : C(M, N)} (hg : g.IsProper) (hf : f.IsProper) :
    (g.comp f).IsProper := fun L hL => hf _ (hg L hL)

/-- The fibres of a proper map are compact. -/
theorem IsProper.isCompact_preimage_singleton {f : C(M, N)} (h : f.IsProper) (y : N) :
    IsCompact (f ⁻¹' {y}) :=
  h _ isCompact_singleton

/-- The source of a proper map to a compact space is compact. -/
theorem IsProper.compactSpace [CompactSpace N] {f : C(M, N)} (h : f.IsProper) :
    CompactSpace M :=
  ⟨by simpa using h univ isCompact_univ⟩

/-- Every continuous map from a compact space to a Hausdorff space is proper. -/
theorem isProper_of_compactSpace [CompactSpace M] [T2Space N] (f : C(M, N)) : f.IsProper :=
  fun _ hL => (hL.isClosed.preimage f.continuous).isCompact

/-- A proper map to a Hausdorff space whose topology is determined by its compact subsets is a
closed map. -/
theorem IsProper.isClosedMap [T2Space N] [CompactlyCoherentSpace N] {f : C(M, N)}
    (h : f.IsProper) : IsClosedMap f :=
  ((isProper_iff_isProperMap f).1 h).isClosedMap

/-- A proper map tends to infinity at infinity: it carries the filter of complements of compact
sets to the filter of complements of compact sets. -/
theorem IsProper.tendsto_cocompact {f : C(M, N)} (h : f.IsProper) :
    Tendsto f (cocompact M) (cocompact N) :=
  hasBasis_cocompact.tendsto_right_iff.2 fun L hL => (h L hL).compl_mem_cocompact

/-- For maps to a Hausdorff space, to be proper is to tend to infinity at infinity. -/
theorem isProper_iff_tendsto_cocompact [T2Space N] (f : C(M, N)) :
    f.IsProper ↔ Tendsto f (cocompact M) (cocompact N) := by
  refine ⟨IsProper.tendsto_cocompact, fun h L hL => ?_⟩
  obtain ⟨K, hK, hKL⟩ := mem_cocompact.1 (h hL.compl_mem_cocompact)
  refine hK.of_isClosed_subset (hL.isClosed.preimage f.continuous) fun x hx => ?_
  by_contra hxK
  exact hKL hxK hx

/-- The preimages of the compact subsets under a proper map, as a monotone map from the compact
subsets of the target to those of the source: the change of index along which the maps
`H^*(N, N - L) → H^*(M, M - f ⁻¹' L)` assemble to a map of cohomology with compact supports. -/
def IsProper.compactsComap {f : C(M, N)} (h : f.IsProper) : Compacts N →o Compacts M where
  toFun L := ⟨f ⁻¹' L, h L L.isCompact⟩
  monotone' _ _ hL := preimage_mono (f := f) hL

/-- The compact set `IsProper.compactsComap h L` is the preimage of `L`, and the map carries its
complement to the complement of `L`. -/
theorem IsProper.compactsComap_coe {f : C(M, N)} (h : f.IsProper) (L : Compacts N) :
    (h.compactsComap L : Set M) = f ⁻¹' L ∧ MapsTo f (h.compactsComap L : Set M)ᶜ (L : Set N)ᶜ :=
  ⟨rfl, fun _ hx => hx⟩

/-! ### Examples -/

/-- The inclusion of a closed subspace is proper. -/
theorem isProper_restrict_id {s : Set N} (hs : IsClosed s) :
    ((ContinuousMap.id N).restrict s).IsProper :=
  fun _ hL => hs.isClosedEmbedding_subtypeVal.isCompact_preimage hL

/-- In a Hausdorff space whose topology is determined by its compact subsets, the inclusion of a
subspace is proper exactly if the subspace is closed. -/
theorem isProper_restrict_id_iff [T2Space N] [CompactlyCoherentSpace N] {s : Set N} :
    ((ContinuousMap.id N).restrict s).IsProper ↔ IsClosed s := by
  refine ⟨fun h => ?_, isProper_restrict_id⟩
  have hr := h.isClosedMap.isClosed_range
  have he : range ((ContinuousMap.id N).restrict s) = s := by
    ext x
    simp
  rwa [he] at hr

/-- The inclusion of the closed unit interval in the real line is proper. -/
theorem isProper_restrict_Icc : ((ContinuousMap.id ℝ).restrict (Icc (0 : ℝ) 1)).IsProper :=
  isProper_restrict_id isClosed_Icc

/-- A homeomorphism is proper. -/
theorem isProper_homeomorph (e : M ≃ₜ N) : (e : C(M, N)).IsProper :=
  fun _ hL => e.isClosedEmbedding.isCompact_preimage hL

/-- The absolute value is a proper map from the real line to itself. -/
theorem isProper_abs : (⟨fun x : ℝ => |x|, continuous_abs⟩ : C(ℝ, ℝ)).IsProper := by
  intro L hL
  refine Metric.isCompact_of_isClosed_isBounded (hL.isClosed.preimage continuous_abs) ?_
  obtain ⟨r, hr⟩ := hL.isBounded.subset_closedBall (0 : ℝ)
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := r)).subset fun x hx => ?_
  have h1 := hr hx
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_abs,
    ContinuousMap.coe_mk] at h1 ⊢
  exact h1

/-! ### Non-examples -/

/-- A constant map is proper exactly if its source is compact. -/
theorem isProper_const_iff (y : N) : (const M y).IsProper ↔ CompactSpace M := by
  refine ⟨fun h => ⟨?_⟩, fun h L _ => ?_⟩
  · have h1 := h {y} isCompact_singleton
    have h2 : (const M y) ⁻¹' {y} = univ := by
      ext x
      simp
    rwa [h2] at h1
  · by_cases hy : y ∈ L
    · have h2 : (const M y) ⁻¹' L = univ := by
        ext x
        simp [hy]
      rw [h2]
      exact isCompact_univ
    · have h2 : (const M y) ⁻¹' L = ∅ := by
        ext x
        simp [hy]
      rw [h2]
      exact isCompact_empty

/-- No constant map on the real line is proper. -/
theorem not_isProper_const_real (y : N) : ¬ (const ℝ y).IsProper := fun h =>
  (not_compactSpace_iff.2 inferInstance) ((isProper_const_iff y).1 h)

/-- The inclusion of the open unit interval in the real line is not proper. -/
theorem not_isProper_restrict_Ioo : ¬ ((ContinuousMap.id ℝ).restrict (Ioo (0 : ℝ) 1)).IsProper := by
  rw [isProper_restrict_id_iff]
  intro h
  have h1 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]
    exact ⟨le_rfl, zero_le_one⟩
  rw [h.closure_eq] at h1
  exact lt_irrefl _ h1.1

/-- The exponential function, a homeomorphism of the real line onto an open half-line, is not a
proper map to the real line: the preimage of the unit interval is a closed half-line. -/
theorem not_isProper_exp : ¬ (⟨Real.exp, Real.continuous_exp⟩ : C(ℝ, ℝ)).IsProper := by
  intro h
  have h1 := h (Icc 0 1) isCompact_Icc
  have h2 : (⟨Real.exp, Real.continuous_exp⟩ : C(ℝ, ℝ)) ⁻¹' Icc 0 1 = Iic 0 := by
    ext x
    simp [Real.exp_nonneg]
  rw [h2] at h1
  exact not_bddBelow_Iic (a := (0 : ℝ)) h1.bddBelow

end ContinuousMap

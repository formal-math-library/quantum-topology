import Canon.Topology.Homotopy.WellPointed
import Mathlib.Topology.Instances.RatLemmas

namespace TopPair.isNDRPair.WideningProbe

open Filter OnePoint Topology unitInterval

/-- The trace on `ℚ` of a compact subset of `OnePoint ℚ` is closed in `ℚ` (`ℚ` is a
k-space, and the trace on each compact subset of `ℚ` is compact).


Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: Schwede, Global homotopy theory, arXiv:1802.09382; Miller, Lectures on Algebraic Topology,
Proposition 41.1.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
theorem isClosed_preimage_coe_of_isCompact {S : Set (OnePoint ℚ)}
    (hS : IsCompact S) : IsClosed ((↑) ⁻¹' S : Set ℚ) := by
  refine CompactlyGeneratedSpace.isClosed fun A hA => ?_
  have h1 : IsCompact (S ∩ (↑) '' A) := hS.inter_right (isClosed_image_coe.2 ⟨hA.isClosed, hA⟩)
  have h2 := (isOpenEmbedding_coe.isInducing.isCompact_preimage_iff
    (Set.inter_subset_right.trans (Set.image_subset_range _ _))).2 h1
  rw [Set.preimage_inter, Set.preimage_image_eq _ coe_injective] at h2
  exact h2.isClosed

/-- Every compact subset of `OnePoint ℚ` is closed.


Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: Schwede, Global homotopy theory, arXiv:1802.09382; Miller, Lectures on Algebraic Topology,
Proposition 41.1.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
theorem isClosed_of_isCompact {S : Set (OnePoint ℚ)} (hS : IsCompact S) : IsClosed S := by
  by_cases h : ∞ ∈ S
  · exact (isClosed_iff_of_mem h).2 (isClosed_preimage_coe_of_isCompact hS)
  · refine (isClosed_iff_of_notMem h).2 ⟨isClosed_preimage_coe_of_isCompact hS, ?_⟩
    refine (isOpenEmbedding_coe.isInducing.isCompact_preimage_iff fun x hx => ?_).2 hS
    induction x using OnePoint.rec
    · exact absurd hx h
    · exact ⟨_, rfl⟩

/-- The one-point compactification of `ℚ` is not Hausdorff: a compact neighbourhood of `0`
in `ℚ` would have non-empty interior, but compact subsets of `ℚ` have empty interior.


Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: Schwede, Global homotopy theory, arXiv:1802.09382; Miller, Lectures on Algebraic Topology,
Proposition 41.1.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
theorem not_t2Space_onePoint_rat : ¬ T2Space (OnePoint ℚ) := by
  intro _
  obtain ⟨u, v, hu, hv, h0u, hiv, huv⟩ := t2_separation (coe_ne_infty (0 : ℚ))
  have hC : IsCompact ((↑) ⁻¹' v : Set ℚ)ᶜ := ((isOpen_iff_of_mem' hiv).1 hv).1
  have hsub : ((↑) ⁻¹' u : Set ℚ) ⊆ interior ((↑) ⁻¹' v : Set ℚ)ᶜ :=
    interior_maximal (fun _ hx hxv => Set.disjoint_left.1 huv hx hxv)
      (hu.preimage continuous_coe)
  rw [Rat.interior_compact_eq_empty hC] at hsub
  exact hsub h0u

/-- The one-point compactification of `ℚ` is a sequential space: a sequence in `ℚ` with
no subsequence converging in `ℚ` converges to `∞`.


Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: Schwede, Global homotopy theory, arXiv:1802.09382; Miller, Lectures on Algebraic Topology,
Proposition 41.1.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
theorem sequentialSpace_onePoint_rat : SequentialSpace (OnePoint ℚ) := by
  refine ⟨fun s hs => ?_⟩
  have hT : IsClosed ((↑) ⁻¹' s : Set ℚ) :=
    IsSeqClosed.isClosed fun x p hx hp => hs hx ((continuous_coe.tendsto p).comp hp)
  by_cases h : ∞ ∈ s
  · exact (isClosed_iff_of_mem h).2 hT
  refine (isClosed_iff_of_notMem h).2 ⟨hT, IsSeqCompact.isCompact fun x hx => ?_⟩
  by_contra hno
  apply h
  refine hs (x := fun n => (x n : OnePoint ℚ)) hx (tendsto_coe_infty.comp ?_)
  rw [coclosedCompact_eq_cocompact, hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  by_contra hK'
  obtain ⟨a, haK, φ, hφ, hlim⟩ := hK.tendsto_subseq' (not_eventually.1 hK' |>.mono fun _ h => by
    simpa only [Set.mem_compl_iff, not_not] using h)
  exact hno ⟨a, hT.mem_of_tendsto hlim (Eventually.of_forall fun n => hx _), φ, hφ, hlim⟩

/-- The deformation `h : I × (ℚ⁺ ⊔ I) → ℚ⁺ ⊔ I` fixing `ℚ⁺` and sending `(t, s)` to
`(1 - t) s` on the summand `I`.


Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: Schwede, Global homotopy theory, arXiv:1802.09382; Miller, Lectures on Algebraic Topology,
Proposition 41.1.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
noncomputable def deformation : C(I × (OnePoint ℚ ⊕ I), OnePoint ℚ ⊕ I) :=
  ⟨Sum.elim (fun q : I × OnePoint ℚ => Sum.inl q.2)
      (fun q : I × I => Sum.inr ⟨(1 - (q.1 : ℝ)) * q.2,
        mul_nonneg (sub_nonneg.2 q.1.2.2) q.2.2.1,
        mul_le_one₀ (by linarith [q.1.2.1]) q.2.2.1 q.2.2.2⟩) ∘
      Homeomorph.prodSumDistrib,
    ((continuous_inl.comp continuous_snd).sumElim (continuous_inr.comp
      ((by fun_prop : Continuous fun q : I × I => (1 - (q.1 : ℝ)) * q.2).subtype_mk _))).comp
      Homeomorph.prodSumDistrib.continuous⟩

/-- The representation of `(ℚ⁺ ⊔ I, {0})` as an NDR pair, `{0}` in the summand `I`:
`u = 1` on `ℚ⁺`, `u(s) = s` on `I`, and `h = deformation`.


Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: Schwede, Global homotopy theory, arXiv:1802.09382; Miller, Lectures on Algebraic Topology,
Proposition 41.1.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
noncomputable def sumNDR :
    ContinuousMap.NDRPair (Sum.inr '' {0} : Set (OnePoint ℚ ⊕ I)) where
  u := ⟨Sum.elim (fun _ => 1) id, continuous_const.sumElim continuous_id⟩
  h := deformation
  preimage_u_zero := by
    ext z
    rcases z with x | s
    · simp only [ContinuousMap.coe_mk, Set.mem_preimage, Sum.elim_inl, Set.mem_singleton_iff,
        one_ne_zero, Set.mem_image, reduceCtorEq, and_false, exists_false]
    · simp only [ContinuousMap.coe_mk, Set.mem_preimage, Sum.elim_inr, id_eq,
        Set.mem_singleton_iff, Set.mem_image, Sum.inr.injEq, exists_eq_right]
  h_zero x := by
    rcases x with x | s
    · rfl
    · exact congrArg Sum.inr (Subtype.ext (show (1 - ((0 : I) : ℝ)) * s = s by
        simp only [Set.Icc.coe_zero, sub_zero, one_mul]))
  h_of_mem t a ha := by
    obtain ⟨s, hs, rfl⟩ := ha
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact congrArg Sum.inr (Subtype.ext (show (1 - (t : ℝ)) * ((0 : I) : ℝ) = ((0 : I) : ℝ) by
      simp only [Set.Icc.coe_zero, mul_zero]))
  h_one_mem x hx := by
    rcases x with x | s
    · exact absurd hx (lt_irrefl _)
    · exact ⟨0, rfl, congrArg Sum.inr (Subtype.ext (show ((0 : I) : ℝ) = (1 - ((1 : I) : ℝ)) * s by
        simp only [Set.Icc.coe_zero, Set.Icc.coe_one, sub_self, zero_mul]))⟩

/-- The probe's pair `(ℚ⁺ ⊔ I, {0})`, `{0}` in the summand `I`, as a pair of spaces.


Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: Schwede, Global homotopy theory, arXiv:1802.09382; Miller, Lectures on Algebraic Topology,
Proposition 41.1.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
noncomputable abbrev pair : TopPair.{0} :=
  ofSubset (X := TopCat.of (OnePoint ℚ ⊕ I)) (Sum.inr '' {0} : Set (OnePoint ℚ ⊕ I))

/-- The probe. `X = ℚ⁺ ⊔ I` with `A = {0}` in the summand `I`: `(X, A)` satisfies
`TopPair.isNDRPair` (`X` compactly generated and weak Hausdorff, `(X, A)` an NDR pair), `A` is
neither empty nor all of `X`, and `X` is not Hausdorff, against the standing assumption of
Davis–Kirk's
ambient category `K`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: Schwede, Global homotopy theory, arXiv:1802.09382; Miller, Lectures on Algebraic Topology,
Proposition 41.1.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
theorem onePointRat_sum_interval :
    isNDRPair pair ∧ (Sum.inr 0 : OnePoint ℚ ⊕ I) ∈ Set.range pair.map ∧
      (Sum.inr 1 : OnePoint ℚ ⊕ I) ∉ Set.range pair.map ∧ ¬ T2Space pair.fst := by
  have hA : Set.range pair.map = (Sum.inr '' {0} : Set (OnePoint ℚ ⊕ I)) := Subtype.range_coe
  have := sequentialSpace_onePoint_rat
  refine ⟨⟨(inferInstance : UCompactlyGeneratedSpace.{max 0 0} (OnePoint ℚ ⊕ I)),
    ⟨fun K g => ?_⟩, ⟨hA ▸ sumNDR⟩⟩, hA ▸ ⟨0, rfl, rfl⟩, ?_, fun h => ?_⟩
  · have hc : IsCompact (Set.range g) := isCompact_range g.continuous
    exact isClosed_sum_iff.2
      ⟨isClosed_of_isCompact (IsClosedEmbedding.inl.isCompact_preimage hc),
        (IsClosedEmbedding.inr.isCompact_preimage hc).isClosed⟩
  · rw [hA]
    rintro ⟨s, hs, hs'⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact zero_ne_one (α := I) (Sum.inr_injective hs')
  · have h' : T2Space (OnePoint ℚ ⊕ I) := h
    exact not_t2Space_onePoint_rat
      (IsClosedEmbedding.inl (X := OnePoint ℚ) (Y := I)).isEmbedding.t2Space

/-- The probe in the category: an object of `NDRPairCat` whose space is not Hausdorff.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: Schwede, Global homotopy theory, arXiv:1802.09382; Miller, Lectures on Algebraic Topology,
Proposition 41.1.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
theorem exists_ndrPairCat_not_t2Space : ∃ P : NDRPairCat.{0}, ¬ T2Space P.obj.fst :=
  ⟨⟨pair, onePointRat_sum_interval.1⟩, onePointRat_sum_interval.2.2.2⟩

/-- `(X, ∅)` as an NDR pair, `u ≡ 1`, `h(t, x) = x`.


Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: Schwede, Global homotopy theory, arXiv:1802.09382; Miller, Lectures on Algebraic Topology,
Proposition 41.1.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
def emptyNDR (X : Type*) [TopologicalSpace X] : ContinuousMap.NDRPair (∅ : Set X) where
  u := ContinuousMap.const X 1
  h := ContinuousMap.snd
  preimage_u_zero := Set.eq_empty_of_forall_notMem fun _ hx ↦ one_ne_zero (α := I) hx
  h_zero _ := rfl
  h_of_mem _ _ ha := absurd ha (Set.notMem_empty _)
  h_one_mem _ hx := absurd hx (lt_irrefl _)

/-- The standard case: `(I, ∅)` is an object of `K₂` and `I` is Hausdorff.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: Schwede, Global homotopy theory, arXiv:1802.09382; Miller, Lectures on Algebraic Topology,
Proposition 41.1.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
theorem interval_empty : isNDRPair (ofTopCat (TopCat.of I)) ∧ T2Space I := by
  have h : Set.range (ofTopCat (TopCat.of I)).map = (∅ : Set I) :=
    Set.eq_empty_of_forall_notMem fun _ ⟨a, _⟩ ↦ PEmpty.elim a
  have hwh : WeakHausdorffSpace.{0} I := ⟨fun _ g ↦ (isCompact_range g.continuous).isClosed⟩
  exact ⟨⟨(inferInstance : CompactlyGeneratedSpace I), hwh, ⟨h ▸ emptyNDR I⟩⟩, inferInstance⟩

end TopPair.isNDRPair.WideningProbe

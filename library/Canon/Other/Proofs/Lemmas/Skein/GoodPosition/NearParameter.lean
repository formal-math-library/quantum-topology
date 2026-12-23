import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.SlabExists

/-!
# Parameters near a point of a tangle

A point of a tangle near a given one has a parameter near the parameter of that point.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {δ : Strands F n m}

/-- Near a point of a tangle every point of the tangle has a parameter near that of the point. -/
lemma IsTangle.eventually_exists_near (hT : IsTangle δ) {d : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ times d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (δ d s).proj, ∀ d', ∀ t ∈ times d', (δ d' t).proj = y →
      ∃ t' ∈ times d, |t' - s| < ε ∧ SameTime d' t d t' := by
  set B : Fin n ⊕ Fin m → Set ℝ := fun d' =>
    Icc 0 1 ∩ ⋂ k : ℤ, {t | d' = d ∧ (d'.isRight → k = 0) → ε ≤ |t + k - s|}
  have hB : ∀ d', IsCompact (B d') := fun d' =>
    isCompact_Icc.inter_right <| isClosed_iInter fun k => by
      by_cases hc : d' = d ∧ (d'.isRight → k = 0)
      · have he : ∀ t : ℝ, (d' = d ∧ (d'.isRight → k = 0) → ε ≤ |t + k - s|) ↔
            ε ≤ |t + k - s| := fun t => ⟨fun h => h hc, fun h _ => h⟩
        simp only [he]
        exact isClosed_le continuous_const
          (((continuous_id (X := ℝ)).add continuous_const).sub continuous_const).abs
      · simp only [hc, false_implies, ofPred_true]
        exact isClosed_univ
  set K := ⋃ d', (fun t => (δ d' t).proj) '' B d'
  have hK : IsClosed K := by
    refine (isCompact_iUnion fun d' => (hB d').image_of_continuousOn ?_).isClosed
    refine ((FiberBundle.continuous_proj _ _).comp_continuousOn ?_).mono inter_subset_left
    rcases d' with i | i
    exacts [(hT.loops.smooth i).continuous.continuousOn, (hT.smooth i).continuousOn]
  have hz : (δ d s).proj ∉ K := fun h => by
    obtain ⟨d', t, ht, e⟩ := mem_iUnion.1 h
    have h01 : t ∈ times d' := Icc_subset_times d' ht.1
    obtain ⟨rfl, k, hk, hr⟩ := hT.sameTime_of_proj_eq h01 hs e
    have := mem_iInter.1 ht.2 k ⟨rfl, hr⟩
    rw [← hk, sub_self, abs_zero] at this
    linarith
  filter_upwards [hK.isOpen_compl.mem_nhds hz] with y hy d' t ht e
  obtain ⟨t₀, ht₀, hst⟩ := exists_sameTime_mem_Icc ht
  have hn : t₀ ∉ B d' := fun h => hy (mem_iUnion.2 ⟨d', t₀, h, by
    rw [← e, hT.eq_of_sameTime hst]⟩)
  simp only [B, mem_inter_iff, ht₀, true_and, mem_iInter, mem_ofPred_eq, not_forall, not_le] at hn
  obtain ⟨k, ⟨rfl, hk⟩, hlt⟩ := hn
  refine ⟨t₀ + k, ?_, hlt, hst.symm.trans ⟨rfl, k, rfl, hk⟩⟩
  rcases d' with i | i
  · exact mem_univ _
  · simpa [hk rfl] using Icc_subset_times (.inr i) ht₀

end Canon.Skein

end

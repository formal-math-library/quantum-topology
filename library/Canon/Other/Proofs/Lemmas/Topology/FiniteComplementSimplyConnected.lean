import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Punctured
import Canon.Other.Proofs.Lemmas.Topology.ExtendHom
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Finitely many points removed from a space of dimension at least three

The complement of finitely many points of a real inner product space of dimension at least three
is simply connected: small punctured balls about the points are, so the identity of its group
extends to the group of the whole space, which is trivial.

## Main results

* `Canon.isSimplyConnected_compl_finite`
-/

noncomputable section

open Set Filter Metric Topology
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Finitely many points removed from a space of dimension at least three leave a simply
connected space. -/
theorem isSimplyConnected_compl_finite (hE : 2 < Module.finrank ℝ E) {s : Set E} (hs : s.Finite) :
    IsSimplyConnected sᶜ := by
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]; exact_mod_cast (show 1 < Module.finrank ℝ E by omega)
  have hpc : IsPathConnected sᶜ := hs.countable.isPathConnected_compl_of_one_lt_rank hrank
  have : PathConnectedSpace ↥sᶜ := isPathConnected_iff_pathConnectedSpace.1 hpc
  -- a small ball about a point meets the complement in a ball or in a punctured ball
  have hball : ∀ p : E, ∃ r > 0, ∀ q ∈ s, q ∈ ball p r → q = p := fun p => by
    obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 (hs.sdiff (t := {p})).isClosed.isOpen_compl p
      fun h => h.2 rfl
    exact ⟨r, hr, fun q hq hqr => by_contra fun h => hr' hqr ⟨hq, h⟩⟩
  have hsc : ∀ p : E, ∀ r > 0, (∀ q ∈ s, q ∈ ball p r → q = p) →
      IsSimplyConnected (ball p r ∩ sᶜ) := fun p r hr h => by
    by_cases hp : p ∈ s
    · have e : ball p r ∩ sᶜ = (fun v => p + v) '' (ball 0 r \ {0}) := by
        ext y
        simp only [mem_inter_iff, mem_compl_iff, image_add_left, mem_preimage, Set.mem_sdiff,
          mem_singleton_iff, mem_ball, dist_eq_norm, sub_zero, neg_add_eq_sub]
        exact ⟨fun ⟨hy, hys⟩ => ⟨hy, fun e => hys (by rwa [sub_eq_zero.1 e])⟩, fun ⟨hy, hy0⟩ =>
          ⟨hy, fun hys => hy0 (sub_eq_zero.2 (h y hys (by rwa [mem_ball, dist_eq_norm])))⟩⟩
      rw [e]
      exact (Homeomorph.addLeft p).isEmbedding.isSimplyConnected_image.2
        (isSimplyConnected_ball_diff_zero hE hr)
    · rw [inter_eq_left.2 (show ball p r ⊆ sᶜ from fun y hy hys => hp (h y hys hy ▸ hys))]
      have := (convex_ball p r).contractibleSpace ⟨p, mem_ball_self hr⟩
      exact SimplyConnectedSpace.ofContractible _
  have hbasis : ∀ p ∉ sᶜ, ∀ V ∈ 𝓝 p, ∃ W : Set E, IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧
      IsPathConnected ((↑) ⁻¹' W : Set ↥sᶜ) := fun p _ V hV => by
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨r', hr', h'⟩ := hball p
    refine ⟨ball p (min r r'), isOpen_ball, mem_ball_self (lt_min hr hr'),
      (ball_subset_ball (min_le_left _ _)).trans hrV, ?_⟩
    rw [IsInducing.subtypeVal.isPathConnected_iff, image_preimage_eq_inter_range,
      Subtype.range_coe]
    exact (hsc p _ (lt_min hr hr') fun q hq hqr =>
      h' q hq (ball_subset_ball (min_le_right _ _) hqr)).isPathConnected
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x₀ γ => ?_⟩
  have hkill : ∀ p : E, ∃ V ∈ 𝓝 p, ∀ (a : ↥sᶜ) (c : Path x₀ a) (l : Path a a),
      (∀ t, (l t : E) ∈ V) → MonoidHom.id (FundamentalGroup ↥sᶜ x₀)
        (FundamentalGroup.fromPath (mk ((c.trans l).trans c.symm))) = 1 := fun p => by
    obtain ⟨r, hr, h⟩ := hball p
    refine ⟨ball p r, ball_mem_nhds p hr, fun a c l hl => ?_⟩
    have hW : IsSimplyConnected (Subtype.val ⁻¹' (ball p r ∩ sᶜ) : Set ↥sᶜ) := by
      refine IsEmbedding.subtypeVal.isSimplyConnected_image.1 ?_
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 inter_subset_right]
      exact hsc p r hr h
    have h1 : mk l = mk (Path.refl a) := Path.Homotopic.Quotient.eq.2 (hW.path_homotopic
      (range_subset_iff.2 fun t => ⟨hl t, (l t).2⟩)
      (by simpa [Path.refl_range] using (⟨by simpa using hl 0, a.2⟩ : (a : E) ∈ ball p r ∩ sᶜ)))
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, h1,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]
    exact map_one _
  obtain ⟨Ψ, hΨ⟩ := exists_perm_extending (MonoidHom.id (FundamentalGroup ↥sᶜ x₀))
    hs.isClosed.isOpen_compl hbasis hkill
  have : SimplyConnectedSpace E := SimplyConnectedSpace.ofContractible _
  have h := congrArg Ψ (Subsingleton.elim
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀
      (FundamentalGroup.fromPath (mk γ))) 1)
  rw [hΨ, map_one] at h
  have h' : FundamentalGroup.fromPath (mk γ) = 1 := by
    exact inv_eq_one.1 ((one_mul _).symm.trans (congrArg (fun f : Equiv.Perm _ => f 1) h))
  exact Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath h')

end Canon

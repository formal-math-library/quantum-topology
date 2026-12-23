/-
The exchange homeomorphism on the ends.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.Coordinates
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Square

/-!
# The exchange homeomorphism on the ends

The fold is the identity on the bottom and on the top of the cylinder outside the open caps, so on
the ends the exchange homeomorphism is the identity of the surfaces read in the models, and near
the marked points it respects the collars.

## Main results

* `BordismPresentation.ModularFunctor.ExchangeData.apply_inEnd`, `apply_outEnd`.
* `BordismPresentation.ModularFunctor.ExchangeData.apply_inCollar`, `apply_outCollar`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface Metric Set Manifold

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {U S₁ S₂ T : ParametrizedSurface} {a c b d : U.index} {b₁ d₁ : S₁.index}
  {a₂ c₂ : S₂.index} {G₁ : Gluing U a c S₁} {G₁₂ : Gluing S₁ b₁ d₁ T} {G₂ : Gluing U b d S₂}
  {G₂₁ : Gluing S₂ a₂ c₂ T} {X : SmoothModel U} {X₁ Y₁ : SmoothModel S₁}
  {X₂ Y₂ : SmoothModel S₂} {Y : SmoothModel T}
  {B₁ : BordismB X.surface Y₁.surface} {B₂ : BordismB X.surface Y₂.surface}
  {B₁₂ : BordismB X₁.surface Y.surface} {B₂₁ : BordismB X₂.surface Y.surface}
  {Z : BordismB Y₁.surface Y₂.surface} {Z' : BordismB X₁.surface X₂.surface}
  {k₁ : (BordismB.reverse B₁).carrier → Z.carrier} {k₂ : B₂.carrier → Z.carrier}
  {j₁ : B₁₂.carrier → Z'.carrier} {j₂ : (BordismB.reverse B₂₁).carrier → Z'.carrier}
  {p₁ : X.surface.carrier × ℝ → B₁.carrier} {p₂ : X.surface.carrier × ℝ → B₂.carrier}
  {q₁ : X₁.surface.carrier × ℝ → B₁₂.carrier} {q₂ : X₂.surface.carrier × ℝ → B₂₁.carrier}
  {D : U.index → ℂ → U.surface.carrier} {r : ℝ} {F : Z.carrier → Z'.carrier}

namespace ExchangeData

variable (h : ExchangeData G₁ G₁₂ G₂ G₂₁ D k₁ k₂ j₁ j₂ p₁ p₂ q₁ q₂ r)

include h

/-- The fold keeps the bottom outside the open caps of the first pair. -/
theorem foldSurface_bottom {v : U.surface.carrier} (hv : v ∈ pairBody U a c) :
    foldSurface D a c b d (v, 0) = (v, 0) := by
  by_cases hx : ∃ i, v ∈ range (D i)
  · obtain ⟨i, z, rfl⟩ := hx
    rw [foldSurface_apply h.isOpenEmbedding h.disjoint]
    suffices e : foldAt a c b d i (z, (0 : ℝ)) = (z, 0) by rw [e]
    unfold foldAt
    split_ifs with h1 h2
    · refine foldCap_zero (not_lt.1 fun hlt => hv ?_)
      rcases h1 with rfl | rfl
      exacts [Or.inl ((plane_mem_disc_image_ball_iff h.isOpenEmbedding h.eqOn_disc h.disjoint).2
          ⟨rfl, hlt⟩),
        Or.inr ((plane_mem_disc_image_ball_iff h.isOpenEmbedding h.eqOn_disc h.disjoint).2
          ⟨rfl, hlt⟩)]
    · simp [turnedFold, foldCap_two]
    · rfl
  · exact foldSurface_of_notMem (by exact not_exists.1 hx)

/-- The fold keeps the top outside the open caps of the second pair. -/
theorem foldSurface_top {v : U.surface.carrier} (hv : v ∈ pairBody U b d) :
    foldSurface D a c b d (v, 2) = (v, 2) := by
  by_cases hx : ∃ i, v ∈ range (D i)
  · obtain ⟨i, z, rfl⟩ := hx
    rw [foldSurface_apply h.isOpenEmbedding h.disjoint]
    suffices e : foldAt a c b d i (z, (2 : ℝ)) = (z, 2) by rw [e]
    unfold foldAt
    split_ifs with h1 h2
    · exact foldCap_two z
    · have hz : 1 ≤ ‖z‖ := not_lt.1 fun hlt => hv (by
        rcases h2 with rfl | rfl
        exacts [Or.inl ((plane_mem_disc_image_ball_iff h.isOpenEmbedding h.eqOn_disc h.disjoint).2
            ⟨rfl, hlt⟩),
          Or.inr ((plane_mem_disc_image_ball_iff h.isOpenEmbedding h.eqOn_disc h.disjoint).2
            ⟨rfl, hlt⟩)])
      simp [turnedFold, foldCap_zero hz]
    · rfl
  · exact foldSurface_of_notMem (by exact not_exists.1 hx)

variable (hF : ∀ x, ∀ s ∈ Icc (0 : ℝ) 2, F (backForth (k₁ ∘ p₁) (k₂ ∘ p₂) (x, s)) =
    foldedMap G₁ G₂ D X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) (x, s))

include hF

/-- On the incoming end it is the identity of the glued surface read in the models. -/
theorem apply_inEnd (w : S₁.surface.carrier) :
    F (Z.inEnd (Y₁.homeo w)) = Z'.inEnd (X₁.homeo w) := by
  obtain ⟨v, hv, rfl⟩ := surjOn_cappedMap G₁ (mem_univ w)
  have e : Z.inEnd (Y₁.homeo (cappedMap G₁ v)) =
      backForth (k₁ ∘ p₁) (k₂ ∘ p₂) (X.homeo v, 0) := by
    rw [backForth_of_le (x := (X.homeo v, (0 : ℝ))) zero_le_one, sub_zero,
      h.map₁.top_cappedMap hv]
    exact (h.gluing.apply_inEnd _).symm
  rw [e, hF _ 0 ⟨le_rfl, zero_le_two⟩, foldedMap, X.homeo.symm_apply_apply, h.foldSurface_bottom hv,
    piecesMap_of_le (p := (v, (0 : ℝ))) zero_le_one hv]
  show j₁ (q₁ (X₁.homeo (cappedMap G₁ v), 0)) = _
  rw [h.map₁₂.bottom]
  exact h.gluing'.apply_inEnd _

/-- On the outgoing end it is the identity of the glued surface read in the models. -/
theorem apply_outEnd (w : S₂.surface.carrier) :
    F (Z.outEnd (Y₂.homeo w)) = Z'.outEnd (X₂.homeo w) := by
  obtain ⟨v, hv, rfl⟩ := surjOn_cappedMap G₂ (mem_univ w)
  have e : Z.outEnd (Y₂.homeo (cappedMap G₂ v)) =
      backForth (k₁ ∘ p₁) (k₂ ∘ p₂) (X.homeo v, 2) := by
    rw [h.backForth_of_ge (x := (X.homeo v, (2 : ℝ))) one_le_two,
      show ((2 : ℝ) - 1) = 1 by norm_num, h.map₂.top_cappedMap hv]
    exact (h.gluing.apply_outEnd _).symm
  rw [e, hF _ 2 ⟨zero_le_two, le_rfl⟩, foldedMap, X.homeo.symm_apply_apply, h.foldSurface_top hv,
    piecesMap_of_ge h.keep_keep h.toFun_toFun h.keep_b₁ h.keep_d₁ h.keep_a₂ h.keep_c₂ h.gluing'
      h.map₁₂ h.map₂₁ (p := (v, (2 : ℝ))) one_le_two hv]
  show j₂ (q₂ (X₂.homeo (cappedMap G₂ v), 2 - 2)) = _
  rw [sub_self, h.map₂₁.bottom]
  exact h.gluing'.apply_outEnd _

/-- Near the marked points below it respects the collars. -/
theorem apply_inCollar : ∃ δ > (0 : ℝ), ∀ j, ∀ z ∈ ball (0 : ℂ) r, ∀ t ∈ Ico 0 δ,
    F (Z.inCollar (halfLineMk t, Y₁.disc j z)) = Z'.inCollar (halfLineMk t, X₁.disc j z) := by
  obtain ⟨δ, hδ, hp⟩ := h.map₁.eq_outCollar
  obtain ⟨δ', hδ', hq⟩ := h.map₁₂.eq_inCollar
  obtain ⟨ε, hε, hk⟩ := h.gluing.exists_inCollar
  obtain ⟨ε', hε', hj⟩ := h.gluing'.exists_inCollar
  refine ⟨min (min δ δ') (min (min ε ε') (1 / 8)), by positivity, fun j z hz t ht => ?_⟩
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩, t5⟩ : (t < δ ∧ t < δ') ∧ (t < ε ∧ t < ε') ∧ t < 1 / 8 := by
    simpa [lt_min_iff] using ht.2
  have hc : (halfLineMk t).1 0 = t := halfLineCoord_mk_of_nonneg ht.1
  have hz2 : ‖z‖ ≤ 1 / 2 := (mem_ball_zero_iff.1 hz).le.trans h.map₁.radius_le
  have hs : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, by linarith⟩
  have e : Z.inCollar (halfLineMk t, Y₁.disc j z) =
      backForth (k₁ ∘ p₁) (k₂ ∘ p₂) (X.disc (G₁.keep j) z, t) := by
    rw [backForth_of_le (x := (X.disc (G₁.keep j) z, t)) (show t ≤ 1 by linarith)]
    refine (hk _ (hc.trans_lt t3)).symm.trans ?_
    exact congrArg k₁ (hp j z hz t ⟨ht.1, t1⟩).symm
  rw [e, ← hj _ (hc.trans_lt t4), ← hq j z hz t ⟨ht.1, t2⟩]
  by_cases hk' : j ∈ range G₁₂.keep
  · obtain ⟨k, rfl⟩ := hk'
    rw [h.apply_keep hF k (hz2.trans (by norm_num)) hs, crossLine, joinLine,
      if_pos (show t ≤ 1 by linarith)]
    rfl
  · have hj' : j = b₁ ∨ j = d₁ := by
      simpa only [G₁₂.range_keep, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_not]
        using hk'
    rw [h.apply_line_b hF hj' hz2 hs, axisHeight_of_ge (by linarith),
      show 1 - (2 - t - 1) = t by ring]

/-- Near the marked points above it respects the collars. -/
theorem apply_outCollar : ∃ δ > (0 : ℝ), ∀ j, ∀ z ∈ ball (0 : ℂ) r, ∀ t ∈ Ico 0 δ,
    F (Z.outCollar (halfLineMk t, Y₂.disc j z)) = Z'.outCollar (halfLineMk t, X₂.disc j z) := by
  obtain ⟨δ, hδ, hp⟩ := h.map₂.eq_outCollar
  obtain ⟨δ', hδ', hq⟩ := h.map₂₁.eq_inCollar
  obtain ⟨ε, hε, hk⟩ := h.gluing.exists_outCollar
  obtain ⟨ε', hε', hj⟩ := h.gluing'.exists_outCollar
  refine ⟨min (min δ δ') (min (min ε ε') (1 / 8)), by positivity, fun j z hz t ht => ?_⟩
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩, t5⟩ : (t < δ ∧ t < δ') ∧ (t < ε ∧ t < ε') ∧ t < 1 / 8 := by
    simpa [lt_min_iff] using ht.2
  have hc : (halfLineMk t).1 0 = t := halfLineCoord_mk_of_nonneg ht.1
  have hz2 : ‖z‖ ≤ 1 / 2 := (mem_ball_zero_iff.1 hz).le.trans h.map₁.radius_le
  have hs : 2 - t ∈ Icc (0 : ℝ) 2 := ⟨by linarith, by linarith [ht.1]⟩
  have e : Z.outCollar (halfLineMk t, Y₂.disc j z) =
      backForth (k₁ ∘ p₁) (k₂ ∘ p₂) (X.disc (G₂.keep j) z, 2 - t) := by
    rw [h.backForth_of_ge (x := (X.disc (G₂.keep j) z, 2 - t)) (show 1 ≤ 2 - t by linarith)]
    refine (hk _ (hc.trans_lt t3)).symm.trans ?_
    show k₂ _ = k₂ (p₂ (X.disc (G₂.keep j) z, 2 - t - 1))
    rw [show 2 - t - 1 = 1 - t by ring]
    exact congrArg k₂ (hp j z hz t ⟨ht.1, t1⟩).symm
  rw [e, ← hj _ (hc.trans_lt t4)]
  show _ = j₂ (B₂₁.inCollar _)
  rw [← hq j z hz t ⟨ht.1, t2⟩]
  by_cases hk' : j ∈ range G₂₁.keep
  · obtain ⟨k, rfl⟩ := hk'
    rw [← h.keep_keep k, h.apply_keep hF k (hz2.trans (by norm_num)) hs, crossLine, joinLine,
      if_neg (show ¬ (2 - t ≤ 1) by linarith)]
    show j₂ (q₂ (X₂.disc (G₂₁.keep k) z, 1 - (2 - t - 1))) = _
    rw [show 1 - (2 - t - 1) = t by ring]
  · have hj' : j = a₂ ∨ j = c₂ := by
      simpa only [G₂₁.range_keep, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_not]
        using hk'
    rw [h.apply_line_a hF hj' hz2 hs, axisHeight_of_ge (by linarith),
      show 1 - (2 - t - 1) = t by ring]

end ExchangeData

end BordismPresentation.ModularFunctor

end

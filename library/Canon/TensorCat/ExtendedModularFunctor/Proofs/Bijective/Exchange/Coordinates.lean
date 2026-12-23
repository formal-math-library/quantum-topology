/-
The exchange homeomorphism in the coordinates about the lines and the arcs.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.CrossFigure
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.Homeo

/-!
# The exchange homeomorphism near the graph

The exchange homeomorphism is the identity in the coordinates about the lines of the circles that
are glued in neither piece, changes only the height on the lines over the four glued circles, and
is the identity in the coordinates about the two arcs.

## Main results

* `BordismPresentation.ModularFunctor.ExchangeData.apply_keep`, `apply_line_b`, `apply_line_a`.
* `BordismPresentation.ModularFunctor.ExchangeData.apply_arc_ac`, `apply_arc_bd`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface Metric Set

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The height over the axis of a fold is nonnegative at nonnegative heights. -/
theorem axisHeight_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ axisHeight s :=
  axisHeight_zero ▸ strictMono_axisHeight.monotone hs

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
  (hF : ∀ x, ∀ s ∈ Icc (0 : ℝ) 2, F (backForth (k₁ ∘ p₁) (k₂ ∘ p₂) (x, s)) =
    foldedMap G₁ G₂ D X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) (x, s))

include h hF

/-- The homeomorphism over a disc is the fold in its plane. -/
theorem apply_disc (i : U.index) {z : ℂ} (hz : ‖z‖ ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    F (backForth (k₁ ∘ p₁) (k₂ ∘ p₂) (X.disc i z, s)) =
      piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂)
        (D i (foldAt a c b d i (z, s)).1, (foldAt a c b d i (z, s)).2) := by
  rw [hF _ _ hs, foldedMap, ← foldSurface_apply h.isOpenEmbedding h.disjoint,
    h.eqOn_disc i (mem_closedBall_zero_iff.2 hz)]
  exact congrArg (fun x => piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) (foldSurface D a c b d (x, s)))
    (X.homeo.symm_apply_apply _)

/-- On the lines of the circles which are glued in neither piece it is the identity. -/
theorem apply_keep (k : T.index) {z : ℂ} (hz : ‖z‖ ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    F (backForth (k₁ ∘ p₁) (k₂ ∘ p₂) (X.disc (G₁.keep (G₁₂.keep k)) z, s)) =
      crossLine G₁₂ G₂₁ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ fun x => q₂ (x.1, 1 - x.2)) k (z, s) := by
  set i := G₁.keep (G₁₂.keep k) with hi
  have hac : i ≠ a ∧ i ≠ c := keep_ne_glued G₁ _
  have hbd : i ≠ b ∧ i ≠ d :=
    ⟨fun e => (keep_ne_glued G₁₂ k).1 (G₁.injective_keep (e.trans h.keep_b₁.symm)),
      fun e => (keep_ne_glued G₁₂ k).2 (G₁.injective_keep (e.trans h.keep_d₁.symm))⟩
  have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz
  rw [h.apply_disc hF i hz hs]
  have hfold : foldAt a c b d i (z, s) = (z, s) := by
    simp [foldAt, hac.1, hac.2, hbd.1, hbd.2]
  rw [hfold]
  show piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) (D i z, s) = _
  rw [h.eqOn_disc i hz']
  rcases le_or_gt s 1 with h1 | h1
  · rw [piecesMap_of_le (p := (U.disc i z, s)) h1 (disc_mem_pairBody hac.1 hac.2 hz'),
      crossLine, joinLine, if_pos h1]
    show j₁ (q₁ (X₁.homeo (cappedMap G₁ (U.disc i z)), s)) = _
    rw [hi, cappedMap_disc G₁ _ hz']
    rfl
  · rw [piecesMap_of_ge h.keep_keep h.toFun_toFun h.keep_b₁ h.keep_d₁ h.keep_a₂ h.keep_c₂
        h.gluing' h.map₁₂ h.map₂₁ (p := (U.disc i z, s)) h1.le
        (disc_mem_pairBody hbd.1 hbd.2 hz'),
      crossLine, joinLine, if_neg (not_le.2 h1)]
    show j₂ (q₂ (X₂.homeo (cappedMap G₂ (U.disc i z)), 2 - s)) =
      j₂ (q₂ (X₂.disc (G₂₁.keep k) z, 1 - (s - 1)))
    rw [hi, h.keep_keep, cappedMap_disc G₂ _ hz', show 1 - (s - 1) = 2 - s by ring]
    rfl

/-- On the lines over the first glued pair of the second piece only the height changes. -/
theorem apply_line_a {j : S₂.index} (hj : j = a₂ ∨ j = c₂) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 2) :
    F (backForth (k₁ ∘ p₁) (k₂ ∘ p₂) (X.disc (G₂.keep j) z, s)) =
      j₂ (q₂ (X₂.disc j z, 1 - axisHeight s)) := by
  have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (hz.trans (by norm_num))
  have hi : G₂.keep j = a ∨ G₂.keep j = c := by
    rcases hj with rfl | rfl
    exacts [Or.inl h.keep_a₂, Or.inr h.keep_c₂]
  rw [h.apply_disc hF _ (hz.trans (by norm_num)) hs, foldAt, if_pos hi,
    foldCap_of_le_half (p := (z, s)) hz]
  show piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) (D _ z, 1 + axisHeight s) = _
  rw [h.eqOn_disc _ hz', piecesMap_of_ge h.keep_keep h.toFun_toFun h.keep_b₁ h.keep_d₁ h.keep_a₂
    h.keep_c₂ h.gluing' h.map₁₂ h.map₂₁ (p := (U.disc (G₂.keep j) z, 1 + axisHeight s))
    (show (1 : ℝ) ≤ 1 + axisHeight s by linarith [axisHeight_nonneg hs.1])
    (disc_mem_pairBody (keep_ne_glued G₂ j).1 (keep_ne_glued G₂ j).2 hz')]
  show j₂ (q₂ (X₂.homeo (cappedMap G₂ (U.disc (G₂.keep j) z)), 2 - (1 + axisHeight s))) = _
  rw [cappedMap_disc G₂ _ hz', show 2 - (1 + axisHeight s) = 1 - axisHeight s by ring]
  rfl

/-- On the lines over the second glued pair of the first piece only the height changes. -/
theorem apply_line_b {j : S₁.index} (hj : j = b₁ ∨ j = d₁) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 2) :
    F (backForth (k₁ ∘ p₁) (k₂ ∘ p₂) (X.disc (G₁.keep j) z, s)) =
      j₁ (q₁ (X₁.disc j z, 1 - axisHeight (2 - s))) := by
  have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (hz.trans (by norm_num))
  have hi : G₁.keep j = b ∨ G₁.keep j = d := by
    rcases hj with rfl | rfl
    exacts [Or.inl h.keep_b₁, Or.inr h.keep_d₁]
  have hn : ¬ (G₁.keep j = a ∨ G₁.keep j = c) :=
    not_or.2 ⟨(keep_ne_glued G₁ j).1, (keep_ne_glued G₁ j).2⟩
  rw [h.apply_disc hF _ (hz.trans (by norm_num)) hs, foldAt, if_neg hn, if_pos hi, turnedFold,
    foldCap_of_le_half (p := (z, 2 - s)) hz]
  show piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) (D _ z, 2 - (1 + axisHeight (2 - s))) = _
  rw [h.eqOn_disc _ hz', piecesMap_of_le (p := (U.disc (G₁.keep j) z, 2 - (1 + axisHeight (2 - s))))
    (show (2 : ℝ) - (1 + axisHeight (2 - s)) ≤ 1 by
      linarith [axisHeight_nonneg (show (0 : ℝ) ≤ 2 - s by linarith [hs.2])])
    (disc_mem_pairBody (keep_ne_glued G₁ j).1 (keep_ne_glued G₁ j).2 hz')]
  show j₁ (q₁ (X₁.homeo (cappedMap G₁ (U.disc (G₁.keep j) z)), 2 - (1 + axisHeight (2 - s)))) = _
  rw [cappedMap_disc G₁ _ hz',
    show 2 - (1 + axisHeight (2 - s)) = 1 - axisHeight (2 - s) by ring]
  rfl

/-- In the coordinates about the arc of the first pair it is the identity. -/
theorem apply_arc_ac {p : ℂ × ℝ} (hp : p ∈ arcNhd) :
    F (arcMap X a c (k₁ ∘ p₁) p) = arcMap X₂ a₂ c₂ (j₂ ∘ q₂) p := by
  obtain ⟨z, u⟩ := p
  obtain ⟨hz, hu⟩ := hp
  have hz' : ‖z‖ ≤ 1 / 2 := (mem_ball_zero_iff.1 hz).le.trans (by norm_num)
  have key : ∀ {j : S₂.index}, j = a₂ ∨ j = c₂ → ∀ w : ℂ, ‖w‖ ≤ 1 / 2 →
      ∀ v ∈ Icc (3 / 16 : ℝ) 1,
      F (k₁ (p₁ (X.disc (G₂.keep j) w, v))) = j₂ (q₂ (X₂.disc j w, v)) := by
    intro j hj w hw v hv
    have e := h.apply_line_a hF hj hw (s := 1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
    rw [backForth_of_le (show 1 - v ≤ 1 by linarith [hv.1]),
      axisHeight_of_le (by linarith [hv.1]), sub_sub_cancel] at e
    simpa only [Function.comp_apply, sub_sub_cancel] using e
  simp only [arcMap]
  split_ifs with h1
  · rw [← h.keep_a₂]
    exact key (Or.inl rfl) z hz' u ⟨hu.1.le, h1⟩
  · rw [← h.keep_c₂]
    exact key (Or.inr rfl) _ (by rwa [norm_seamReflection]) _
      ⟨by linarith [hu.2], by linarith [not_le.1 h1]⟩

/-- In the coordinates about the arc of the second pair it is the identity. -/
theorem apply_arc_bd {p : ℂ × ℝ} (hp : p ∈ arcNhd) :
    F (arcMap X b d (k₂ ∘ p₂) p) = arcMap X₁ b₁ d₁ (j₁ ∘ q₁) p := by
  obtain ⟨z, u⟩ := p
  obtain ⟨hz, hu⟩ := hp
  have hz' : ‖z‖ ≤ 1 / 2 := (mem_ball_zero_iff.1 hz).le.trans (by norm_num)
  have key : ∀ {j : S₁.index}, j = b₁ ∨ j = d₁ → ∀ w : ℂ, ‖w‖ ≤ 1 / 2 →
      ∀ v ∈ Icc (3 / 16 : ℝ) 1,
      F (k₂ (p₂ (X.disc (G₁.keep j) w, v))) = j₁ (q₁ (X₁.disc j w, v)) := by
    intro j hj w hw v hv
    have e := h.apply_line_b hF hj hw (s := 1 + v) ⟨by linarith [hv.1], by linarith [hv.2]⟩
    rw [h.backForth_of_ge (show (1 : ℝ) ≤ 1 + v by linarith [hv.1]),
      show (2 : ℝ) - (1 + v) = 1 - v by ring, axisHeight_of_le (by linarith [hv.1]),
      sub_sub_cancel] at e
    simpa only [Function.comp_apply, add_sub_cancel_left] using e
  simp only [arcMap]
  split_ifs with h1
  · rw [← h.keep_b₁]
    exact key (Or.inl rfl) z hz' u ⟨hu.1.le, h1⟩
  · rw [← h.keep_d₁]
    exact key (Or.inr rfl) _ (by rwa [norm_seamReflection]) _
      ⟨by linarith [hu.2], by linarith [not_le.1 h1]⟩

end ExchangeData

end BordismPresentation.ModularFunctor

end

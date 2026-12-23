/-
The chart across the middle seam of the closed gluing of the S-move.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.DiscDiffeomorph
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.HalfFigure

/-!
# The chart across the middle seam

Where two bordisms are glued by a representative of a homeomorphism, their collars about the
centre of a disc continue each other.  In the coordinates of the track of the first hole the
height `2` is the seam.

## Main definitions

* `BordismPresentation.ModularFunctor.middleChart`: the two coordinates side by side.

## Main results

* `BordismPresentation.ModularFunctor.eventually_bicollar_eq_middleChart`,
  `isLocalDiffeomorphAt_middleChart`.
* `BordismPresentation.ModularFunctor.ribbonsOver_seam`: the ribbon at the seam is the track.
* `BordismPresentation.ModularFunctor.comp_middleChart_eventuallyEq`: reading of the chart.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface DGGPR DGGPR.Spanning RibbonGraphB
open Metric Set Filter Manifold

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The coordinates `c₁` up to the height `2` and the coordinates `c₂` read down above it. -/
def middleChart {A B K : Type*} (j₁ : A → K) (j₂ : B → K) (c₁ : ℝ × ℝ × ℝ → A)
    (c₂ : ℝ × ℝ × ℝ → B) (p : ℝ × ℝ × ℝ) : K :=
  if p.2.2 ≤ 2 then j₁ (c₁ p) else j₂ (c₂ (p.1, p.2.1, 4 - p.2.2))

/-- Maps which read the two coordinates as one map on the two sides read the chart as this
map. -/
theorem comp_middleChart_eventuallyEq {A B K Z : Type*} [TopologicalSpace A] {j₁ : A → K}
    {j₂ : B → K} {c₁ : ℝ × ℝ × ℝ → A} {c₂ : ℝ × ℝ × ℝ → B} {e : K → Z} {Ψ : A → Z}
    {Ψ' : B → Z} {s : Z → Z} {φ : A → A} {g : ℝ × ℝ × ℝ → Z}
    (he₁ : ∀ w, e (j₁ w) = Ψ (φ w)) (he₂ : ∀ w, e (j₂ w) = s (Ψ' w)) {p₀ : ℝ × ℝ × ℝ}
    (hc : ContinuousWithinAt c₁ {p | p.2.2 ≤ 2} p₀) (hφ : φ =ᶠ[𝓝 (c₁ p₀)] id)
    (hl : ∀ᶠ p in 𝓝[{p | p.2.2 ≤ 2}] p₀, Ψ (c₁ p) = g p)
    (hr : ∀ᶠ p in 𝓝[{p | 2 ≤ p.2.2}] p₀, s (Ψ' (c₂ (p.1, p.2.1, 4 - p.2.2))) = g p) :
    e ∘ middleChart j₁ j₂ c₁ c₂ =ᶠ[𝓝 p₀] g := by
  filter_upwards [eventually_nhdsWithin_iff.1 (hl.and (hc.tendsto.eventually hφ)),
    eventually_nhdsWithin_iff.1 hr] with p hp hp'
  show e (middleChart j₁ j₂ c₁ c₂ p) = g p
  unfold middleChart
  split_ifs with h
  · rw [he₁, show φ (c₁ p) = c₁ p from (hp h).2]
    exact (hp h).1
  · rw [he₂]
    exact hp' (not_le.1 h).le

section Seam

variable {T T' : ParametrizedSurface} {σ : T.index ≃ T'.index} {Y : SmoothModel T}
  {Y' : SmoothModel T'} {M R : ClosedOrientedManifold 2} {N₁ : BordismB M Y.surface}
  {N₂ : BordismB Y'.surface R} {h : DiscHomeo σ}
  {d : Y.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y'.surface.carrier} (hd : Y.Represents Y' h d)
  {K : BordismB M R} {j₁ : N₁.carrier → K.carrier} {j₂ : N₂.carrier → K.carrier}
  (hg : BordismB.IsGluing (N₁.relabelOut d hd.preserves) N₂ K j₁ j₂)
  {c₁ : ℝ × ℝ × ℝ → N₁.carrier} {c₂ : ℝ × ℝ × ℝ → N₂.carrier}
  (h₁ : ∃ δ > (0 : ℝ), ∀ j, ∀ w ∈ ball (0 : ℂ) δ, ∀ u ∈ Ico 0 δ,
    N₁.outCollar (halfLineMk u, Y.disc j w) = c₁ (trackPlace 0 (w, 2 - u)))
  (h₂ : ∃ δ > (0 : ℝ), ∀ j, ∀ w ∈ ball (0 : ℂ) δ, ∀ u ∈ Ico 0 δ,
    N₂.inCollar (halfLineMk u, Y'.disc j w) = c₂ (trackPlace 0 (w, 2 - u)))

include hd in
/-- A representative takes discs to discs near their centres. -/
theorem eventually_apply_disc (j : T.index) :
    ∀ᶠ w in 𝓝 (0 : ℂ), d (Y.disc j w) = Y'.disc (σ j) w := by
  obtain ⟨H, -, h0, h1, hfix⟩ := hd
  have hc : ContinuousAt (Y.disc j) 0 :=
    (Y.smooth j 0 (mem_ball_self (by norm_num))).contMDiffAt.continuousAt
  filter_upwards [hc.tendsto.eventually (hfix j), closedBall_mem_nhds (0 : ℂ) one_pos] with w hw hb
  rw [← h1, hw 1, h0, Y.read_disc Y' h j hb]

include h₁ h₂ in
/-- The bicollar is the chart near the centre of a disc. -/
theorem eventually_bicollar_eq_middleChart (j : T.index) :
    ∀ᶠ p : ℂ × ℝ in 𝓝 ((0 : ℂ), (2 : ℝ)),
      bicollar (N₁.relabelOut d hd.preserves) N₂ j₁ j₂ (p.2 - 2, Y'.disc (σ j) p.1) =
        middleChart j₁ j₂ c₁ c₂ (trackPlace 0 p) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := h₁
  obtain ⟨δ₂, hδ₂, h₂⟩ := h₂
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  filter_upwards [continuousAt_fst.preimage_mem_nhds (ball_mem_nhds (0 : ℂ) hδ),
    continuousAt_fst.tendsto.eventually (eventually_apply_disc hd j),
    continuousAt_snd.preimage_mem_nhds (ball_mem_nhds (2 : ℝ) hδ)] with p hp hdp hu
  rw [mem_preimage, mem_ball_zero_iff] at hp
  rw [mem_preimage, mem_ball, Real.dist_eq, abs_lt] at hu
  have hm₁ := min_le_left δ₁ δ₂
  have hm₂ := min_le_right δ₁ δ₂
  by_cases ht : p.2 ≤ 2
  · unfold bicollar
    rw [if_pos (show p.2 - 2 ≤ 0 by linarith), middleChart,
      if_pos (show (trackPlace 0 p).2.2 ≤ 2 from ht)]
    refine congrArg j₁ ?_
    show N₁.outCollar (halfLineMk (-(p.2 - 2)), d.symm (Y'.disc (σ j) p.1)) = _
    rw [← hdp, d.symm_apply_apply,
      h₁ j p.1 (mem_ball_zero_iff.2 (hp.trans_le hm₁)) _ ⟨by linarith, by linarith⟩,
      show 2 - -(p.2 - 2) = p.2 by ring]
  · unfold bicollar
    rw [if_neg (show ¬ p.2 - 2 ≤ 0 by linarith [not_le.1 ht]), middleChart,
      if_neg (show ¬ (trackPlace 0 p).2.2 ≤ 2 from ht),
      h₂ (σ j) p.1 (mem_ball_zero_iff.2 (hp.trans_le hm₂)) _
        ⟨by linarith [not_le.1 ht], by linarith⟩, show 2 - (p.2 - 2) = 4 - p.2 by ring]
    rfl

include hg h₁ h₂

/-- **The chart is regular at the seam.** -/
theorem isLocalDiffeomorphAt_middleChart (j : T.index) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (middleChart j₁ j₂ c₁ c₂)
      (trackPlace 0 (0, 2)) := by
  have h0 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun p : ℂ × ℝ => (p.2 - 2, Y'.disc (σ j) p.1)) (0, 2) := by
    have hs : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
        (fun p : ℂ × ℝ => (p.2 - 2, p.1)) (0, 2) :=
      ({ toFun := fun p => (p.2 - 2, p.1)
         invFun := fun p => (p.2, p.1 + 2)
         left_inv := fun p => Prod.ext rfl (sub_add_cancel p.2 2)
         right_inv := fun p => Prod.ext (add_sub_cancel_right p.1 2) rfl
         contMDiff_toFun := ((contDiff_snd.sub contDiff_const).contMDiff).prodMk
           contDiff_fst.contMDiff
         contMDiff_invFun := contMDiff_snd.prodMk_space
           ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst) } :
        (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)⟯ (ℝ × ℂ)).isLocalDiffeomorph _
    exact IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × Y'.surface.carrier)
      (g := Prod.map id (Y'.disc (σ j))) hs
      (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap
        (Y'.smooth (σ j) 0 (mem_ball_self (by norm_num))))
  have hL : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞
      (middleChart j₁ j₂ c₁ c₂ ∘ trackPlace 0) (0, 2) :=
    isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) K.carrier h0
        (g := bicollar (N₁.relabelOut d hd.preserves) N₂ j₁ j₂)
        (by rw [sub_self]; exact hg.isLocalDiffeomorphAt_bicollar _))
      (eventually_bicollar_eq_middleChart hd h₁ h₂ j)
  rw [show ((0 : ℂ), (2 : ℝ)) = (trackDiffeo 0).symm (trackPlace 0 (0, 2)) from
    ((trackDiffeo 0).symm_apply_apply _).symm] at hL
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) K.carrier
      ((trackDiffeo 0).symm.isLocalDiffeomorph (trackPlace 0 (0, 2))) hL)
    (Eventually.of_forall fun x => ?_)
  exact congrArg (middleChart j₁ j₂ c₁ c₂) ((trackDiffeo 0).apply_symm_apply x)

/-- **The ribbon at the seam is the track at the height `2`.** -/
theorem ribbonsOver_seam {C : Type u} [CategoryTheory.Category.{v} C] [Subsingleton T'.index]
    (l : T'.index → C) (j : T.index) :
    ((ribbonsOver (bicollar (N₁.relabelOut d hd.preserves) N₂ j₁ j₂) (Y'.decorate l).marks {0},
        ∅) : BordismFigure C K.carrier) =
      Figure.image (𝓡∂ (2 + 1)) (middleChart j₁ j₂ c₁ c₂) (trackFigure 0 {2} (l (σ j)), ∅) := by
  have hχ := (isLocalDiffeomorphAt_middleChart hd hg h₁ h₂ j).mdifferentiableAt (by simp)
  have hΨ : ∀ i, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1))
      (fun p => bicollar (N₁.relabelOut d hd.preserves) N₂ j₁ j₂ (p.2, Y'.disc i p.1)) (0, 0) :=
    fun i => by
    have hp : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2))
        (fun p : ℂ × ℝ => (p.2, Y'.disc i p.1)) ((0 : ℂ), (0 : ℝ)) :=
      differentiableAt_snd.mdifferentiableAt.prodMk
        (MDifferentiableAt.comp (g := Y'.disc i) (f := Prod.fst) ((0 : ℂ), (0 : ℝ))
          ((Y'.isLocalDiffeomorphAt_disc i
            (mem_ball_self (by norm_num) : (0 : ℂ) ∈ _)).mdifferentiableAt (by simp))
          differentiableAt_fst.mdifferentiableAt)
    exact ((hg.contMDiff_bicollar _).mdifferentiableAt (by simp)).comp ((0 : ℂ), (0 : ℝ)) hp
  refine Eq.trans (b := (rod (middleChart j₁ j₂ c₁ c₂ ∘ trackPlace 0) {2} (l (σ j)), ∅))
    (Prod.ext ?_ rfl) (image_trackFigure (χ := middleChart j₁ j₂ c₁ c₂) 0
      (I := {2}) (V := l (σ j)) (by rintro t rfl; exact hχ)).symm
  refine (ribbonsOver_marks Y' _ l 0 hΨ).trans ?_
  have : Nonempty T'.index := ⟨σ j⟩
  refine (iUnion_congr fun i => by rw [Subsingleton.elim i (σ j)]).trans
    ((iUnion_const (rod (fun p => bicollar (N₁.relabelOut d hd.preserves) N₂ j₁ j₂
      (p.2, Y'.disc (σ j) p.1)) {0} (l (σ j)))).trans ?_)
  have hlim : Tendsto (fun p : ℂ × ℝ => (p.1, p.2 + 2)) (𝓝 (0, 0)) (𝓝 (0, 2)) :=
    (continuous_fst.prodMk (continuous_snd.add continuous_const)).tendsto' _ _ (by simp)
  refine (rod_comp (Γ' := middleChart j₁ j₂ c₁ c₂ ∘ trackPlace 0) (φ := fun t => t + 2)
    (fun t ht => (show t = 0 from ht) ▸ hΨ _)
    (fun t ht => by
      obtain rfl : t = 0 := ht
      rw [zero_add]
      exact hχ.comp _ ((trackDiffeo 0).mdifferentiable (by simp) _))
    (fun t _ => ⟨1, one_pos, (hasDerivAt_id t).add_const 2⟩) (fun t ht => ?_)).trans
    (congrArg (fun I => rod (middleChart j₁ j₂ c₁ c₂ ∘ trackPlace 0) I (l (σ j)))
      (show (fun t : ℝ => t + 2) '' {0} = ({2} : Set ℝ) by rw [image_singleton, zero_add]))
  obtain rfl : t = 0 := ht
  filter_upwards [hlim.eventually (eventually_bicollar_eq_middleChart hd h₁ h₂ j)] with w hw
  simpa only [add_sub_cancel_right, Function.comp_apply] using hw

end Seam

end BordismPresentation.ModularFunctor

end

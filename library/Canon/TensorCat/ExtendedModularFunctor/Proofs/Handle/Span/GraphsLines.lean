/-
Lines between the two ends of a bordism as graphs.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate.Verticals
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.Tube

/-!
# Graphs of straight lines

Coordinates about lines between the same circles at the two ends of a bordism, with heights
between `-1` and `1`, carry a graph of straight ribbons.  The lines of the circles which stay,
through both halves of a handle, are such coordinates.

## Main results

* `BordismPresentation.ModularFunctor.exists_lineGraph`: lines between the same circles.
* `BordismPresentation.ModularFunctor.IsHandleMap.exists_keepLineGraph`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function Manifold
open CGP (tube tubeCentre)

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : ParametrizedSurface} {X : SmoothModel S} {Y : SmoothModel T}

variable {W : BordismB Y.surface Y.surface} {Γ : T.index → ℂ × ℝ → W.carrier}

/-- **Lines between the same circles as a graph**, with the heights between `-1` and `1`. -/
theorem exists_lineGraph (l : T.index → C)
    (hreg : ∀ j, ∀ p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (-1 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (Γ j) p)
    (hinj : ∀ i j, ∀ p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (-1 : ℝ) 1,
      ∀ p' ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (-1 : ℝ) 1, Γ i p = Γ j p' → i = j ∧ p = p')
    (hends : ∃ d > (0 : ℝ), ∀ j, ∀ z ∈ ball (0 : ℂ) (1 / 4), ∀ s ∈ Ioo 0 d,
      Γ j (z, -1 + s) = W.inCollar (halfLineMk s, Y.disc j z) ∧
        Γ j (z, 1 - s) = W.outCollar (halfLineMk s, Y.disc j z)) :
    ∃ K : CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) W,
      K.figure = (⋃ j, rod (Γ j) (Ioo (-1) 1) (l j), ∅) ∧
        ∀ h, ∀ p ∈ K.nhd, ∃ j, ∃ w ∈ ball (0 : ℂ) (1 / 8) ×ˢ Ioo (-1 : ℝ) 1,
          K.chart h p = Γ j w := by
  obtain ⟨d, hd, hend⟩ := hends
  have hmem : ∀ {r : ℝ} {p : ℂ × ℝ}, p ∈ ball (0 : ℂ) r ×ˢ Ioo (0 : ℝ) 2 →
      (p.1, p.2 + -1) ∈ ball (0 : ℂ) r ×ˢ Ioo (-1 : ℝ) 1 := fun {r p} hp =>
    ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  obtain ⟨K, hK, hK'⟩ := exists_tubeLineGraph (X := Y) (W := W) (k := id)
    (ψ := fun j p => Γ j (p.1, p.2 + -1)) two_pos
    (fun j p hp => IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W.carrier
      ((liftDiffeo (-1)).isLocalDiffeomorph p) (hreg j _ (hmem hp)))
    (fun i j p hp p' hp' he => by
      obtain ⟨h₁, h₂⟩ := hinj i j _ (hmem hp) _ (hmem hp') he
      obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 h₂
      exact ⟨h₁, Prod.ext h₃ (by linarith)⟩)
    ⟨d, hd, fun j z hz s hs => by
      show Γ j (z, s + -1) = _ ∧ Γ j (z, 2 - s + -1) = _
      rw [add_comm s, show (2 : ℝ) - s + -1 = 1 - s by ring]
      exact hend j z hz s hs⟩
    (lS := l) (l := l) (fun _ => rfl) (A := (Y.decorate l).marks) (hA := subset_rfl)
    (by rw [range_id, image_univ]; rfl)
  refine ⟨K, hK.trans (Prod.ext (iUnion_congr fun j => ?_) rfl), fun h p hp => ?_⟩
  · have hr : ∀ u ∈ Ioo (0 : ℝ) 2, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (Γ j)
        ((0 : ℂ), u + -1) := fun u hu =>
      (hreg j _ (hmem (p := ((0 : ℂ), u)) ⟨mem_ball_self (by norm_num), hu⟩)).mdifferentiableAt
        (by simp)
    refine (rod_comp (Γ' := Γ j) (φ := fun u => u + -1) (fun u hu => ?_) hr
      (fun u _ => ⟨1, one_pos, (hasDerivAt_id' u).add_const _⟩)
      (fun u _ => Eventually.of_forall fun _ => rfl)).trans ?_
    · exact (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W.carrier
        ((liftDiffeo (-1)).isLocalDiffeomorph ((0 : ℂ), u)) (hreg j _
          (hmem (p := ((0 : ℂ), u)) ⟨mem_ball_self (by norm_num), hu⟩))).mdifferentiableAt
        (n := ∞) (by simp)
    · rw [image_add_const_Ioo]
      norm_num
  · obtain ⟨j, w, hw, e⟩ := hK' h p hp
    exact ⟨j, _, hmem hw, e⟩

variable {a b : S.index} {G : Gluing S a b T} {B : BordismB X.surface Y.surface}
  {Z : BordismB Y.surface Y.surface} {j₁ : (BordismB.reverse B).carrier → Z.carrier}
  {j₂ : B.carrier → Z.carrier} {q : X.surface.carrier × ℝ → B.carrier}
  (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (hq : IsHandleMap G X Y B q (1 / 4))

include hg hq

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The lines of the circles which stay are disjoint. -/
theorem IsHandleMap.keepLine_inj {i j : T.index} {p p' : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (-1 : ℝ) 1)
    (hp' : p' ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (-1 : ℝ) 1)
    (he : keepLine X G q j₁ j₂ i p = keepLine X G q j₁ j₂ j p') : i = j ∧ p = p' := by
  have key : ∀ {i j : T.index} {z z' : ℂ} {s t : ℝ}, z ∈ ball (0 : ℂ) (1 / 4) →
      z' ∈ ball (0 : ℂ) (1 / 4) → s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 →
      q (X.disc (G.keep i) z, s) = q (X.disc (G.keep j) z', t) → i = j ∧ z = z' ∧ s = t := by
    intro i j z z' s t hz hz' hs ht e
    obtain ⟨e₁, e₂⟩ := hq.eq_of_apply_eq (Ico_subset_Icc_self hs) (Ico_subset_Icc_self ht)
      (Or.inl hs.2) e
    obtain ⟨e₃, e₄⟩ := X.disc_inj (ball_subset_closedBall (ball_subset_ball (by norm_num) hz))
      (ball_subset_closedBall (ball_subset_ball (by norm_num) hz')) e₁
    exact ⟨G.injective_keep e₃, e₄, e₂⟩
  obtain ⟨z, h⟩ := p
  obtain ⟨z', h'⟩ := p'
  obtain ⟨hz, hh⟩ := hp
  obtain ⟨hz', hh'⟩ := hp'
  have mixed : ∀ {i j : T.index} {z z' : ℂ} {h h' : ℝ}, h ∈ Ioo (-1 : ℝ) 1 → h' ∈ Ioo (-1 : ℝ) 1 →
      h ≤ 0 → 0 < h' → keepLine X G q j₁ j₂ i (z, h) ≠ keepLine X G q j₁ j₂ j (z', h') := by
    intro i j z z' h h' _ hh' h0 h0' e
    rw [keepLine_of_nonpos i z h0, hq.keepLine_of_nonneg hg j z' h0'.le] at e
    obtain ⟨y, -, hy⟩ := (hg.eq_iff _ _).1 e
    exact hq.notMem_range_inEnd (p := (X.disc (G.keep j) z', h')) ⟨h0', hh'.2.le⟩ ⟨y, hy.symm⟩
  rcases le_or_gt h 0 with h0 | h0 <;> rcases le_or_gt h' 0 with h0' | h0'
  · rw [keepLine_of_nonpos i z h0, keepLine_of_nonpos j z' h0'] at he
    obtain ⟨rfl, rfl, e⟩ := key hz hz' ⟨by linarith, by linarith [hh.1]⟩
      ⟨by linarith, by linarith [hh'.1]⟩ (hg.injective_left he)
    exact ⟨rfl, Prod.ext rfl (neg_inj.1 e)⟩
  · exact absurd he (mixed hh hh' h0 h0')
  · exact absurd he.symm (mixed hh' hh h0' h0)
  · rw [hq.keepLine_of_nonneg hg i z h0.le, hq.keepLine_of_nonneg hg j z' h0'.le] at he
    obtain ⟨rfl, rfl, rfl⟩ := key hz hz' ⟨h0.le, hh.2⟩ ⟨h0'.le, hh'.2⟩ (hg.injective_right he)
    exact ⟨rfl, rfl⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Near its ends the line of a circle which stays is a collar over its disc. -/
theorem IsHandleMap.keepLine_ends :
    ∃ d > (0 : ℝ), ∀ j, ∀ z ∈ ball (0 : ℂ) (1 / 4), ∀ s ∈ Ioo 0 d,
      keepLine X G q j₁ j₂ j (z, -1 + s) = Z.inCollar (halfLineMk s, Y.disc j z) ∧
        keepLine X G q j₁ j₂ j (z, 1 - s) = Z.outCollar (halfLineMk s, Y.disc j z) := by
  obtain ⟨η, hη, hout⟩ := hq.eq_outCollar
  obtain ⟨-, -, -, -, -, -, ⟨ε₁, hε₁, h₁⟩, ⟨ε₂, hε₂, h₂⟩⟩ := id hg
  refine ⟨min (min η 1) (min ε₁ ε₂), lt_min (lt_min hη one_pos) (lt_min hε₁ hε₂),
    fun j z hz s hs => ?_⟩
  obtain ⟨hs0, hs'⟩ := hs
  simp only [lt_min_iff] at hs'
  obtain ⟨⟨hsη, hs1⟩, hsε₁, hsε₂⟩ := hs'
  have he : (halfLineMk s).1 0 = s := by simp [halfLineMk, hs0.le]
  have e := hout j z hz s ⟨hs0.le, hsη⟩
  constructor
  · rw [keepLine_of_nonpos j z (by linarith), show -(-1 + s) = 1 - s by ring, e]
    exact h₁ (halfLineMk s, Y.disc j z) (he.trans_lt hsε₁)
  · rw [hq.keepLine_of_nonneg hg j z (by linarith), e]
    exact h₂ (halfLineMk s, Y.disc j z) (he.trans_lt hsε₂)

/-- **The lines of the circles which stay as a graph.** -/
theorem IsHandleMap.exists_keepLineGraph (l : T.index → C) :
    ∃ K : CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z,
      K.figure = keepFigure X G q j₁ j₂ l ∧
        ∀ h, ∀ p ∈ K.nhd, ∃ j, ∃ w ∈ ball (0 : ℂ) (1 / 8) ×ˢ Ioo (-1 : ℝ) 1,
          K.chart h p = keepLine X G q j₁ j₂ j w :=
  exists_lineGraph l (fun j _ hp => hq.regular_keepLine hg j hp)
    (fun _ _ _ hp _ hp' => hq.keepLine_inj hg hp hp') (hq.keepLine_ends hg)

end BordismPresentation.ModularFunctor

end

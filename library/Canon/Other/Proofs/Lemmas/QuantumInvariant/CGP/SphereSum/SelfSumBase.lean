import Canon.Other.Proofs.Lemmas.Manifold.Graph.MeridianUnique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSumReading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumPosition
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.TypicalStrand

/-!
# A self-sum of a piece with a strand away from the balls, read beside the circle

If the piece of a self-sum has, away from both balls, a strand whose colour has no integral
degree, the self-sum is read by a link in the window beside the unit circle and by that circle,
with non-integral degrees, and sees the collar of the first ball through the map of the window.

## Main results

* `Canon.ColouredTriple.IsSelfSum.exists_pieceCharts`
* `Canon.ColouredTriple.IsSelfSum.exists_circleReading`
-/

noncomputable section

open Set Function Metric
open scoped Real Manifold ContDiff

namespace Canon.ColouredTriple

open CircleSurgery Skein UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}

/-- The standard ball and the scaled ball about the pole are apart. -/
private lemma disjoint_balls :
    Disjoint (toSphereThree '' closedBall (0 : E3) 4) (periodTurnChart '' closedBall 0 4) := by
  rw [disjoint_left]
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [periodTurnChart, smul_zero, turnChart_zero] at e
    exact toSphereThree_ne_northPole v e.symm
  · rw [periodTurnChart_eq hw0] at e
    have hn := congrArg norm (toSphereThree_injective e)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_sphereTurn] at hn
    have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have h1 := mem_closedBall_zero_iff.1 hv
    rw [← hn, mul_div_assoc', div_le_iff₀ hwp] at h1
    nlinarith [mem_closedBall_zero_iff.1 hw, seven_lt_exp_two_pi]

/-- The piece of a self-sum, with a non-integral class, is surgery on a framed link that misses
the two standard balls, which go onto the balls of the self-sum as their charts say, with
non-integral class on every new core off the graph. -/
theorem IsSelfSum.exists_pieceCharts
    (hread : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsCompatible →
      ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
        (ψ : SphereThree → X.manifold.carrier)
        (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier) (G : SpaceRibbonGraph r)
        (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
        L.toLink.HasTubeFramings τ L.framingNumber ∧
        L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ ∧ X.IsReadBy L ψ G g)
    (h : X.IsSelfSum Y φ₁ φ₂ e t x) (hc : ConnectedSpace Y.manifold.carrier) (hY : Y.IsCompatible)
    (hω : ∃ γ : C(Circle, ↥Y.graph.imageᶜ),
      ∀ m : ℤ, Y.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)) :
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → Y.manifold.carrier)
      (σ : Fin L.numComponents → ℝ × ℂ → Y.manifold.carrier),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing Y.manifold.orientation τ ψ σ ∧
      (∀ i t, σ i (t, 0) ∉ Y.graph.image) ∧
      (∀ i (γ : C(Circle, ↥Y.graph.imageᶜ)),
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : Y.manifold.carrier) = σ i (t, 0)) →
          Y.omega (loopHomologyClass γ) ∉ integralDegrees) ∧
      (∀ v ∈ closedBall (0 : E3) 4,
        toSphereThree v ∉ L.toLink.sphereImage ∧ ψ (toSphereThree v) = φ₁ v) ∧
      ∀ v ∈ closedBall (0 : E3) 4,
        periodTurnChart v ∉ L.toLink.sphereImage ∧ ψ (periodTurnChart v) = φ₂ v := by
  obtain ⟨L, τ, ψ, σ, hτ, hg, hcore, hclass, hk, -⟩ :=
    exists_surgery_charts hread Y hc hY hω (l := 2) (φ := ![φ₁, φ₂])
      (Fin.forall_fin_two.2 ⟨h.chart₁, h.chart₂⟩)
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp [onFun] at hij ⊢
        exacts [h.disjoint, h.disjoint.symm])
      (k := ![toSphereThree, periodTurnChart])
      (Fin.forall_fin_two.2 ⟨⟨fun v => CircleSurgery.isLocalDiffeomorphAt_toSphereThree v,
        toSphereThree_injective, preservesOrientationAt_toSphereThree⟩,
        isLocalDiffeomorph_periodTurnChart, periodTurnChart_injective,
        isOrientationPreserving_periodTurnChart⟩)
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp [onFun] at hij ⊢
        exacts [disjoint_balls, disjoint_balls.symm])
  exact ⟨L, τ, ψ, σ, hτ, hg, hcore, hclass, hk 0, hk 1⟩

/-- **The reading of a self-sum beside the circle.** -/
theorem IsSelfSum.exists_circleReading
    (hread : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsCompatible →
      ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
        (ψ : SphereThree → X.manifold.carrier)
        (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier) (G : SpaceRibbonGraph r)
        (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
        L.toLink.HasTubeFramings τ L.framingNumber ∧
        L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ ∧ X.IsReadBy L ψ G g)
    (h : X.IsSelfSum Y φ₁ φ₂ e t x) (hc : ConnectedSpace Y.manifold.carrier) (hY : Y.IsCompatible)
    (hoff : ∃ e₀, ∃ s ∈ interior (Y.graph.domain e₀),
      Y.graph.curve e₀ s ∉ φ₁ '' closedBall 0 4 ∪ φ₂ '' closedBall 0 4 ∧
      ∀ g, weightDegree g (Y.graph.strandColour e₀) → g ∉ integralDegrees) :
    ∃ (L U : SpatialFramedLink) (hap : L.IsApart U)
      (τ : Fin (L.join U hap).numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → X.manifold.carrier)
      (σ : Fin (L.join U hap).numComponents → ℝ × ℂ → X.manifold.carrier)
      (G : SpaceRibbonGraph r)
      (g : Fin (L.join U hap).numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      (U.numComponents = 1 ∧
        (∀ k s, U.curve k s = !₂[Real.cos (2 * π * s), -Real.sin (2 * π * s), 0]) ∧
        ∀ k, U.framingNumber k = 0) ∧
      (L.join U hap).toLink.HasTubeFramings τ (L.join U hap).framingNumber ∧
      (L.join U hap).toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ ∧
      X.IsReadBy (L.join U hap) ψ G g ∧
      (RibbonPicture.ofGraph G.1).map (ψ ∘ toSphereThree) = RibbonPicture.ofGraph X.graph ∧
      (∀ i, g i ∉ integralDegrees) ∧
      (∀ i s, σ i (s, 0) ∉ X.graph.image) ∧ ψ SphereThree.northPole ∉ X.graph.image ∧
      ∀ v ∈ range boxShell, ‖v‖ ≤ 3 →
        windowMap v ∉ (L.join U hap).toLink.image ∧
          ψ (toSphereThree (windowMap v)) = e (φ₁ v) := by
  obtain ⟨e₀, s₀, hs₀, hoff₀, hdeg⟩ := hoff
  have hω := hY.exists_omega_ne_int_of_degree (e := e₀) fun g hg =>
    notMem_integralDegrees.1 (hdeg g hg)
  obtain ⟨L₀, τ₀, ψ₀, σ₀, hτ₀, hg₀, hcore, hclass, hk₁, hk₂⟩ := h.exists_pieceCharts hread hc hY hω
  obtain ⟨χ, s, hχ, -, hχU, hsD⟩ := Y.graph.exists_meridianChart Y.manifold.orientation hs₀
    (((h.chart₁.isClosed_image 4).union (h.chart₂.isClosed_image 4)).isOpen_compl.mem_nhds hoff₀)
  have hcirc : ∀ w : Circle, χ !₂[(w : ℂ).re, (w : ℂ).im, 0] ∉ Y.graph.image := fun w hm => by
    obtain ⟨h₀, h₁⟩ := (hχ.mem_iff _).1 hm
    exact Circle.coe_ne_zero w (Complex.ext (by simpa using h₀) (by simpa using h₁))
  have hχl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ := hχ.localDiffeomorph
  let μ : C(Circle, ↥Y.graph.imageᶜ) := ⟨fun w => ⟨_, hcirc w⟩, (hχl.contMDiff.continuous.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop))).subtype_mk _⟩
  have hμ : IsMeridianLoop Y.manifold.orientation Y.graph.image (Y.graph.curve e₀)
      (Y.graph.domain e₀) μ :=
    ⟨χ, hχ.localDiffeomorph, hχ.injective, hχ.oriented, hχ.mem_iff,
      ⟨s, hχ.strictMono, hχ.continuous_param, fun z => ⟨interior_subset (hsD z), hχ.axis z⟩⟩,
      fun _ => rfl⟩
  obtain ⟨A, L, U, hap, -, τ, ψ, σ, G, g, hU, -, ⟨hτ, hg, -, -⟩, ⟨hR, hP, hgi⟩, ⟨hcoreX, hpole⟩,
    -, hwin, -⟩ := h.exists_windowReading hg₀ hτ₀ hk₁ hk₂ hcore hclass hχl hχ.injective
      (disjoint_left.2 fun z hz hz' => hχU hz hz') hχ.mem_iff (μ := μ) (fun _ => rfl)
      (hdeg _ (hY e₀ μ hμ))
  exact ⟨L, U, hap, τ, ψ, σ, G, g, hU, hτ, hg, hR, hP, hgi, hcoreX, hpole,
    fun v hv h3 => ⟨(hwin v hv h3).2.1, (hwin v hv h3).2.2⟩⟩

end Canon.ColouredTriple

end

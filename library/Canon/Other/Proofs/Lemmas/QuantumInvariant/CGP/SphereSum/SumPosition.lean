import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Carried
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.ChartReading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumBox
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumReading

/-!
# A sum in position

The two triples of a sum are read in space with the cores off the balls: the first with its link
outside the ball of radius four, the second with its link in the unit ball after the turn. Moved
by the motion of the box, the graph in the cube is that of the second triple and the graph outside
it that of the first.

## Main results

* `Canon.ColouredTriple.exists_chartRead`: a triple read beside a ball.
* `Canon.ColouredTriple.exists_turnRead`: a triple read in the unit ball.
* `Canon.SpaceRibbonGraph.exists_moved_valueWithLoops`
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

open Skein UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo]
  (hread : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsCompatible →
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → X.manifold.carrier)
      (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier) (G : SpaceRibbonGraph r)
      (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ ∧ X.IsReadBy L ψ G g)
  (Y : ColouredTriple r) (hc : ConnectedSpace Y.manifold.carrier) (hY : Y.IsCompatible)
  (hω : ∃ γ : C(Circle, ↥Y.graph.imageᶜ),
    ∀ m : ℤ, Y.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ))
  {φ : E3 → Y.manifold.carrier} (hφ : Y.IsBallChart φ)

include hread hc hY hω hφ in
/-- A triple is read outside a ball in space, which shows the chart of a capped ball. -/
theorem exists_chartRead :
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → Y.manifold.carrier)
      (σ : Fin L.numComponents → ℝ × ℂ → Y.manifold.carrier),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing Y.manifold.orientation τ ψ σ ∧
      (∀ i t, σ i (t, 0) ∉ Y.graph.image) ∧
      (∀ i (γ : C(Circle, ↥Y.graph.imageᶜ)),
        (∀ t : ℝ, (γ (Circle.exp (2 * Real.pi * t)) : Y.manifold.carrier) = σ i (t, 0)) →
          Y.omega (loopHomologyClass γ) ∉ integralDegrees) ∧
      ψ SphereThree.northPole ∉ Y.graph.image ∧
      (∀ w ∈ closedBall (0 : E3) 4,
        toSphereThree w ∉ L.toLink.sphereImage ∧ ψ (toSphereThree w) = φ w) ∧
      ∀ i p, τ i p ∉ closedBall (0 : E3) 4 := by
  obtain ⟨L, τ, ψ, σ, hτ, hg, hcore, hclass, hk, hpole⟩ :=
    exists_surgery_charts hread Y hc hY hω (l := 1) (φ := fun _ => φ) (fun _ => hφ)
      (fun i j h => absurd (Subsingleton.elim i j) h) (k := fun _ => toSphereThree)
      (fun _ => ⟨fun x => CircleSurgery.isLocalDiffeomorphAt_toSphereThree x,
        toSphereThree_injective,
        preservesOrientationAt_toSphereThree⟩)
      (fun i j h => absurd (Subsingleton.elim i j) h)
  have hout : ∀ i t, L.curve i t ∉ closedBall (0 : E3) 4 := fun i t hm =>
    (hk 0 _ hm).1 (mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩))
  obtain ⟨τ', σ', hτ', hg', hd, hσ⟩ := hg.exists_shrink_off hτ isClosed_closedBall hout
  refine ⟨L, τ', ψ, σ', hτ', hg', fun i t => hσ i t ▸ hcore i t,
    fun i γ hγ => hclass i γ fun t => (hγ t).trans (hσ i t), hpole fun _ => ?_, hk 0, hd⟩
  rintro ⟨w, -, e⟩
  exact toSphereThree_ne_northPole w e

include hread hc hY hω hφ in
/-- A triple is read in the unit ball in space, which shows the chart of a capped ball turned. -/
theorem exists_turnRead :
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → Y.manifold.carrier)
      (σ : Fin L.numComponents → ℝ × ℂ → Y.manifold.carrier),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing Y.manifold.orientation τ ψ σ ∧
      (∀ i t, σ i (t, 0) ∉ Y.graph.image) ∧
      (∀ i (γ : C(Circle, ↥Y.graph.imageᶜ)),
        (∀ t : ℝ, (γ (Circle.exp (2 * Real.pi * t)) : Y.manifold.carrier) = σ i (t, 0)) →
          Y.omega (loopHomologyClass γ) ∉ integralDegrees) ∧
      (∀ v ∈ closedBall (0 : E3) 4, turnChart v ∉ L.toLink.sphereImage ∧ ψ (turnChart v) = φ v) ∧
      ∀ i p, τ i p ∈ ball (0 : E3) 1 := by
  obtain ⟨L, τ, ψ, σ, hτ, hg, hcore, hclass, hk, -⟩ :=
    exists_surgery_charts hread Y hc hY hω (l := 1) (φ := fun _ => φ) (fun _ => hφ)
      (fun i j h => absurd (Subsingleton.elim i j) h) (k := fun _ => turnChart)
      (fun _ => ⟨isLocalDiffeomorph_turnChart, turnChart_injective,
        isOrientationPreserving_turnChart⟩)
      (fun i j h => absurd (Subsingleton.elim i j) h)
  have hin : ∀ i t, L.curve i t ∉ (ball (0 : E3) 1)ᶜ := fun i t hm => by
    have hw : 1 ≤ ‖L.curve i t‖ := not_lt.1 fun h => hm (mem_ball_zero_iff.2 h)
    obtain ⟨he, hv⟩ := toSphereThree_eq_turnChart hw
    exact (hk 0 _ hv).1 (he ▸ mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩))
  obtain ⟨τ', σ', hτ', hg', hd, hσ⟩ := hg.exists_shrink_off hτ isOpen_ball.isClosed_compl hin
  exact ⟨L, τ', ψ, σ', hτ', hg', fun i t => hσ i t ▸ hcore i t,
    fun i γ hγ => hclass i γ fun t => (hγ t).trans (hσ i t), hk 0,
    fun i p => not_not.1 (hd i p)⟩

end ColouredTriple

namespace SpaceRibbonGraph

variable {r : ℕ} [r.AtLeastTwo]

/-- A graph and a link moved together by a motion of space have the value they had. -/
theorem exists_moved_valueWithLoops (G : SpaceRibbonGraph r) (Φ : AmbientIsotopy) :
    ∃ G' : SpaceRibbonGraph r,
      RibbonPicture.ofGraph G'.1 = (RibbonPicture.ofGraph G.1).map (Φ.toFun 1) ∧
      G'.1.image = Φ.toFun 1 '' G.1.image ∧
      ∀ (L : SpatialFramedLink) (Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ),
        G'.valueWithLoops (L.stage Φ 1).toFramedLink Ω = G.valueWithLoops L.toFramedLink Ω := by
  have hd : Differentiable ℝ (Φ.toFun 1) := (Φ.smooth_at 1).differentiable (by simp)
  have hd' : Differentiable ℝ (Φ.invFun 1) := (Φ.smooth_inv_at 1).differentiable (by simp)
  have himm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) (Φ.toFun 1) x) := fun x => by
    have e := ((hd' _).hasFDerivAt.comp x (hd x).hasFDerivAt).unique
      ((funext (Φ.left_inv 1) : Φ.invFun 1 ∘ Φ.toFun 1 = id) ▸ hasFDerivAt_id x)
    rw [mfderiv_eq_fderiv]
    exact LeftInverse.injective fun v => DFunLike.congr_fun e v
  let G' : SpaceRibbonGraph r := G.map (Φ.smooth_at 1).contMDiff (Φ.injective_at 1) himm
  have hcar : EmbeddedRibbonGraph.IsCarriedBy (Φ.toFun 1) G.1 G'.1 :=
    .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl
  have hpic := G.1.ofGraph_map (J := 𝓡 3) (Φ.smooth_at 1).contMDiff (Φ.injective_at 1) himm
  have himg := G.1.image_map (J := 𝓡 3) (Φ.smooth_at 1).contMDiff (Φ.injective_at 1) himm
  refine ⟨G', hpic, himg, fun L Ω => ?_⟩
  have him : (L.stage Φ 1).toFramedLink.image = Φ.toFun 1 '' L.toFramedLink.image := by
    rw [SpatialFramedLink.toFramedLink_image_eq, SpatialFramedLink.toFramedLink_image_eq]
    simp only [Link.image, image_iUnion, ← range_comp]
    rfl
  have hiff : Disjoint (L.stage Φ 1).toFramedLink.image G'.1.image ↔
      Disjoint L.toFramedLink.image G.1.image := by
    rw [him, show G'.1.image = _ from himg, disjoint_image_iff (Φ.injective_at 1)]
  classical
  by_cases h : Disjoint L.toFramedLink.image G.1.image
  · simp only [valueWithLoops, dif_pos h, dif_pos (hiff.2 h)]
    refine Finset.sum_congr rfl fun c _ => congrArg _ (value_eq_value_of_isIsotopic ?_).symm
    exact withLoops_isIsotopic_of_motion L (L.stage Φ 1) (Equiv.refl _) Φ
      (fun i => ⟨.id, fun _ => rfl, ((L.stage Φ 1).isFraming i).homotopic_refl⟩) hcar c h (hiff.2 h)
  · simp only [valueWithLoops, dif_neg h, dif_neg (mt hiff.1 h)]

end SpaceRibbonGraph

end Canon

end

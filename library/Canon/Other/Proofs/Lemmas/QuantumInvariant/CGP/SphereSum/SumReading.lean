import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.ExactPicture
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.CorePush
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumGluing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumGraph

/-!
# The reading of a sum

The graph of a sum is read by the two links together: outside the unit ball it shows the graph of
the first triple, inside the ball of radius four that of the second, and each component has its
degree there.

## Main results

* `Canon.ColouredTriple.exists_isReadBy_picture`,
  `Canon.ColouredTriple.exists_isReadBy_picture_of_notMem`
* `Canon.ColouredTriple.IsExteriorMap.omega_eq`
* `Canon.ColouredTriple.IsSphereSum.exists_reading`
* `Canon.ColouredTriple.IsSumReading.degree_natAdd_eq`
-/

noncomputable section

open Set Function Metric Filter
open scoped Real Manifold ContDiff Topology

namespace Canon

open Skein

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A meridian beside a closed set is one beside every set between the link and that. -/
lemma IsMeridianLoop.exists_recast {A C K : Set E3} {a : ℝ → E3} {γ : C(Circle, ↥(A ∪ C)ᶜ)}
    (h : IsMeridianLoop (standardOrientation 3) (A ∪ C) a univ γ) (ha : range a ⊆ A)
    (hA : A ⊆ K) (hK : K ⊆ A ∪ C) :
    ∃ γ' : C(Circle, ↥Kᶜ), (∀ w, (γ' w : E3) = γ w) ∧
      IsMeridianLoop (standardOrientation 3) K a univ γ' := by
  obtain ⟨φ, hφ, hinj, ho, hax, ⟨s, hs, hsc, hsa⟩, hw⟩ := h
  refine ⟨⟨fun w => ⟨γ w, fun hm => (γ w).2 (hK hm)⟩, by fun_prop⟩, fun _ => rfl,
    φ, hφ, hinj, ho, fun x => ⟨fun hm => (hax x).1 (hK hm), fun hx => hA (ha ?_)⟩,
    ⟨s, hs, hsc, hsa⟩, hw⟩
  have hx' : x = !₂[0, 0, x 2] := by
    ext i
    fin_cases i <;> simp [hx.1, hx.2]
  exact hx' ▸ ⟨_, (hsa _).2.symm⟩

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo] {X Y Y₁ Y₂ : ColouredTriple r}

/-- When the new cores and the pole miss the graph, the triple is read by a graph whose picture is
carried onto that of the graph. -/
theorem exists_isReadBy_picture_of_notMem {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier}
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    (hcore : ∀ i t, σ i (t, 0) ∉ X.graph.image)
    (hpole : ψ SphereThree.northPole ∉ X.graph.image) :
    ∃ (G : SpaceRibbonGraph r) (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      X.IsReadBy L ψ G g ∧
      (RibbonPicture.ofGraph G.1).map (ψ ∘ toSphereThree) = RibbonPicture.ofGraph X.graph := by
  have hcov : X.graph.image ⊆ (ψ ∘ toSphereThree) '' L.toLink.imageᶜ := fun y hy => by
    rcases hg.cover y with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
    · have hn : q ≠ SphereThree.northPole := fun e => hpole (e ▸ hy)
      exact ⟨ofSphereThree q, fun h => hq ⟨_, h, toSphereThree_ofSphereThree hn⟩,
        congrArg ψ (toSphereThree_ofSphereThree hn)⟩
    · exact (hcore i t hy).elim
  obtain ⟨T, hn, hTV, hc, hP⟩ := EmbeddedRibbonGraph.exists_map_ofGraph_eq
    L.toLink.isCompact_image.isClosed.isOpen_compl hg.injOn_comp_toSphereThree
    (fun z hz => hg.isLocalDiffeomorphAt_comp_toSphereThree hz) X.graph hcov
  obtain ⟨g, hR⟩ := exists_isReadBy (G := ⟨T, hn.trans X.isClosed⟩) hg
    (disjoint_right.2 fun z hz => hTV hz) hc
  exact ⟨_, g, hR, hP⟩

/-- When the new cores and the pole miss the graph and the class is non-integral on the cores, the
triple is read by a graph whose picture is carried onto that of the graph, with non-integral
degrees. -/
theorem exists_isReadBy_picture {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier}
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    (hcore : ∀ i t, σ i (t, 0) ∉ X.graph.image)
    (hpole : ψ SphereThree.northPole ∉ X.graph.image)
    (hclass : ∀ i (γ : C(Circle, ↥X.graph.imageᶜ)),
      (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : X.manifold.carrier) = σ i (t, 0)) →
        X.omega (loopHomologyClass γ) ∉ integralDegrees) :
    ∃ (G : SpaceRibbonGraph r) (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      X.IsReadBy L ψ G g ∧ (∀ i (m : ℤ), g i ≠ QuotientAddGroup.mk (m : ℂ)) ∧
      (RibbonPicture.ofGraph G.1).map (ψ ∘ toSphereThree) = RibbonPicture.ofGraph X.graph := by
  obtain ⟨G, g, hR, hP⟩ := exists_isReadBy_picture_of_notMem hg hcore hpole
  refine ⟨G, g, hR, fun i => notMem_integralDegrees.1 fun hi => ?_, hP⟩
  obtain ⟨γ, hγ, -⟩ := hR.exists_coreLoop hg i
  exact hclass i γ hγ ((hR.degree_mem_iff hg i hγ).1 hi)

/-- The class of a loop in an exterior is that of its image. -/
theorem IsExteriorMap.omega_eq {B : Set Y.manifold.carrier}
    {e : Y.manifold.carrier → X.manifold.carrier} (h : IsExteriorMap X Y B e)
    {c : C(Circle, ↥X.graph.imageᶜ)} {c₀ : C(Circle, ↥Y.graph.imageᶜ)}
    (hB : ∀ w, (c₀ w : Y.manifold.carrier) ∉ B)
    (hc : ∀ w, (c w : X.manifold.carrier) = e (c₀ w)) :
    X.omega (loopHomologyClass c) = Y.omega (loopHomologyClass c₀) := by
  obtain ⟨f, j, hf, hj, hfj⟩ := h.omega
  set c' : C(Circle, ↥(Y.graph.image ∪ B)ᶜ) :=
    ⟨fun w => ⟨c₀ w, fun hm => hm.elim (c₀ w).2 (hB w)⟩, by fun_prop⟩
  have hfc : f.comp c' = c := ContinuousMap.ext fun w => Subtype.ext ((hf _).trans (hc w).symm)
  have hjc : j.comp c' = c₀ := ContinuousMap.ext fun w => Subtype.ext (hj _)
  rw [← hfc, ← hjc, ← singularHomologyMap_loopHomologyClass,
    ← singularHomologyMap_loopHomologyClass]
  exact hfj _

variable {φ₁ : E3 → Y₁.manifold.carrier} {φ₂ : E3 → Y₂.manifold.carrier}
  {e₁ : Y₁.manifold.carrier → X.manifold.carrier} {e₂ : Y₂.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
  {L₁ L₂ : SpatialFramedLink} {τ₁ : Fin L₁.numComponents → ℝ × ℂ → E3}
  {τ₂ : Fin L₂.numComponents → ℝ × ℂ → E3} {ψ₁ : SphereThree → Y₁.manifold.carrier}
  {ψ₂ : SphereThree → Y₂.manifold.carrier}
  {σ₁ : Fin L₁.numComponents → ℝ × ℂ → Y₁.manifold.carrier}
  {σ₂ : Fin L₂.numComponents → ℝ × ℂ → Y₂.manifold.carrier}

/-- The graph `G` with the degrees `g` reads the sum through the two links, the graph `G₁` with
the degrees `g₁` the first triple: the two agree outside the unit ball, in the collar they show
the row, and inside the ball of radius four `G` shows the second triple. -/
structure IsSumReading (X Y₁ Y₂ : ColouredTriple r) (φ₂ : E3 → Y₂.manifold.carrier)
    (L₁ L₂ : SpatialFramedLink) (hap : L₁.IsApart L₂)
    (ψ : SphereThree → X.manifold.carrier) (ψ₁ : SphereThree → Y₁.manifold.carrier)
    (ψ₂ : SphereThree → Y₂.manifold.carrier) (t : List (TangleEnd (UnrolledWeightModule r)))
    (x : Fin t.length → ℝ) (G : SpaceRibbonGraph r)
    (g : Fin (L₁.join L₂ hap).numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (G₁ : SpaceRibbonGraph r)
    (g₁ : Fin L₁.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : Prop where
  read : X.IsReadBy (L₁.join L₂ hap) ψ G g
  nonintegral : ∀ i (m : ℤ), g i ≠ QuotientAddGroup.mk (m : ℂ)
  read₁ : Y₁.IsReadBy L₁ ψ₁ G₁ g₁
  nonintegral₁ : ∀ i (m : ℤ), g₁ i ≠ QuotientAddGroup.mk (m : ℂ)
  degree_castAdd : ∀ i, g (Fin.castAdd L₂.numComponents i) = g₁ i
  outside : (RibbonPicture.ofGraph G.1).restrict (closedBall 0 1)ᶜ =
    (RibbonPicture.ofGraph G₁.1).restrict (closedBall 0 1)ᶜ
  inside : ((RibbonPicture.ofGraph G.1).restrict (ball 0 4)).map (ψ₂ ∘ toSphereThree) =
    (RibbonPicture.ofGraph Y₂.graph).restrict (φ₂ '' closedBall 0 1)ᶜ
  picture₁ : (RibbonPicture.ofGraph G₁.1).map (ψ₁ ∘ toSphereThree) =
    RibbonPicture.ofGraph Y₁.graph
  row : ∃ P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)),
    IsRadialRow P t x ∧ (RibbonPicture.ofGraph G₁.1).restrict collarShell = P
  degree_natAdd : ∀ j (K : Set E3) (γ : C(Circle, ↥Kᶜ)), L₂.toLink.image ⊆ K →
    (ball 0 1)ᶜ ⊆ K → G.1.image ∩ ball 0 1 ⊆ K →
    IsMeridianLoop (standardOrientation 3) K (L₂.curve j) univ γ →
    ∃ γ₀ : C(Circle, ↥Y₂.graph.imageᶜ),
      (∀ w, (γ₀ w : Y₂.manifold.carrier) = ψ₂ (toSphereThree (γ w))) ∧
      g (Fin.natAdd L₁.numComponents j) = Y₂.omega (loopHomologyClass γ₀)

/-- The degrees on the second link do not depend on the sum. -/
theorem IsSumReading.degree_natAdd_eq {X' Y₁' : ColouredTriple r} {L₁' : SpatialFramedLink}
    {hap : L₁.IsApart L₂} {hap' : L₁'.IsApart L₂} {ψ : SphereThree → X.manifold.carrier}
    {ψ' : SphereThree → X'.manifold.carrier} {ψ₁' : SphereThree → Y₁'.manifold.carrier}
    {x' : Fin t.length → ℝ} {G G' G₁ G₁' : SpaceRibbonGraph r} {g g' g₁ g₁'}
    (h : IsSumReading X Y₁ Y₂ φ₂ L₁ L₂ hap ψ ψ₁ ψ₂ t x G g G₁ g₁)
    (h' : IsSumReading X' Y₁' Y₂ φ₂ L₁' L₂ hap' ψ' ψ₁' ψ₂ t x' G' g' G₁' g₁')
    (hg₂ : L₂.toLink.IsSurgeryGluing Y₂.manifold.orientation τ₂ ψ₂ σ₂)
    (hsub : L₂.toLink.image ⊆ ball 0 1) (j : Fin L₂.numComponents) :
    g (Fin.natAdd L₁.numComponents j) = g' (Fin.natAdd L₁'.numComponents j) := by
  set C := (ball (0 : E3) 1)ᶜ ∪ (G.1.image ∪ G'.1.image)
  have hC : IsClosed C :=
    isOpen_ball.isClosed_compl.union
      (G.1.isCompact_image.isClosed.union G'.1.isCompact_image.isClosed)
  have hd : Disjoint L₂.toLink.image C := disjoint_left.2 fun z hz hm => by
    rcases hm with hm | hm | hm
    · exact hm (hsub hz)
    · exact disjoint_left.1 h.read.disjoint (SpatialFramedLink.image_join hap ▸ .inr hz) hm
    · exact disjoint_left.1 h'.read.disjoint (SpatialFramedLink.image_join hap' ▸ .inr hz) hm
  obtain ⟨γ, hγ⟩ := hg₂.tubes.exists_isMeridianLoop_union hC hd j
  obtain ⟨γ₀, hγ₀, he⟩ := h.degree_natAdd j _ γ subset_union_left
    (subset_union_left.trans subset_union_right)
    (fun z hz => .inr (.inr (.inl hz.1))) hγ
  obtain ⟨γ₀', hγ₀', he'⟩ := h'.degree_natAdd j _ γ subset_union_left
    (subset_union_left.trans subset_union_right)
    (fun z hz => .inr (.inr (.inr hz.1))) hγ
  rw [he, he', show γ₀ = γ₀' from
    ContinuousMap.ext fun w => Subtype.ext ((hγ₀ w).trans (hγ₀' w).symm)]

/-- **The reading of a sum.** The graph of the sum is the image of the one that reads it, which
misses the cores and the pole, and outside the unit ball the gluing is that of the first triple. -/
theorem IsSphereSum.exists_reading (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x)
    (hg₁ : L₁.toLink.IsSurgeryGluing Y₁.manifold.orientation τ₁ ψ₁ σ₁)
    (hτ₁ : L₁.toLink.HasTubeFramings τ₁ L₁.framingNumber)
    (hcore₁ : ∀ i t, σ₁ i (t, 0) ∉ Y₁.graph.image)
    (hclass₁ : ∀ i (γ : C(Circle, ↥Y₁.graph.imageᶜ)),
      (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : Y₁.manifold.carrier) = σ₁ i (t, 0)) →
        Y₁.omega (loopHomologyClass γ) ∉ integralDegrees)
    (hpole₁ : ψ₁ SphereThree.northPole ∉ Y₁.graph.image)
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L₁.toLink.sphereImage ∧ ψ₁ (toSphereThree w) = φ₁ w)
    (hd₁ : ∀ i p, τ₁ i p ∉ closedBall (0 : E3) 4)
    (hg₂ : L₂.toLink.IsSurgeryGluing Y₂.manifold.orientation τ₂ ψ₂ σ₂)
    (hτ₂ : L₂.toLink.HasTubeFramings τ₂ L₂.framingNumber)
    (hcore₂ : ∀ i t, σ₂ i (t, 0) ∉ Y₂.graph.image)
    (hclass₂ : ∀ i (γ : C(Circle, ↥Y₂.graph.imageᶜ)),
      (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : Y₂.manifold.carrier) = σ₂ i (t, 0)) →
        Y₂.omega (loopHomologyClass γ) ∉ integralDegrees)
    (hk₂ : ∀ v ∈ closedBall (0 : E3) 4,
      turnChart v ∉ L₂.toLink.sphereImage ∧ ψ₂ (turnChart v) = φ₂ v)
    (hd₂ : ∀ i p, τ₂ i p ∈ ball (0 : E3) 1) :
    ∃ (hap : L₁.IsApart L₂) (ψ : SphereThree → X.manifold.carrier)
      (σ : Fin (L₁.join L₂ hap).numComponents → ℝ × ℂ → X.manifold.carrier)
      (G : SpaceRibbonGraph r)
      (g : Fin (L₁.join L₂ hap).numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (G₁ : SpaceRibbonGraph r) (g₁ : Fin L₁.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      (L₁.join L₂ hap).toLink.HasTubeFramings (Fin.append τ₁ τ₂)
        (L₁.join L₂ hap).framingNumber ∧
      (L₁.join L₂ hap).toLink.IsSurgeryGluing X.manifold.orientation (Fin.append τ₁ τ₂) ψ σ ∧
      IsSumReading X Y₁ Y₂ φ₂ L₁ L₂ hap ψ ψ₁ ψ₂ t x G g G₁ g₁ ∧
      (RibbonPicture.ofGraph G.1).map (ψ ∘ toSphereThree) = RibbonPicture.ofGraph X.graph ∧
      (∀ i s, σ i (s, 0) ∉ X.graph.image) ∧ ψ SphereThree.northPole ∉ X.graph.image ∧
      ∀ q, q ∉ toSphereThree '' closedBall (0 : E3) 1 → ψ q = e₁ (ψ₁ q) := by
  have h1 : closedBall (0 : E3) 1 ⊆ ball 0 4 := closedBall_subset_ball (by norm_num)
  have hcirc₁ : ∀ i t, L₁.curve i t ∉ closedBall (0 : E3) 4 := fun i t => by
    rw [← hg₁.tubes.core i t]; exact hd₁ i _
  have hcirc₂ : ∀ j t, L₂.curve j t ∈ ball (0 : E3) 1 := fun j t => by
    rw [← hg₂.tubes.core j t]; exact hd₂ j _
  have hL₂ball : L₂.toLink.image ⊆ ball 0 1 := fun z hz => by
    obtain ⟨j, a, rfl⟩ := mem_iUnion.1 hz
    exact hcirc₂ j a
  have hap : L₁.IsApart L₂ := fun i j s u e =>
    hcirc₁ i s (e ▸ ball_subset_closedBall (ball_subset_ball (by norm_num) (hcirc₂ j u)))
  obtain ⟨ψ, σ, hτ, hg, hψ₁, hψ₂, hσ₁, hσ₂⟩ :=
    h.exists_gluing hg₁ hτ₁ hg₂ hτ₂ hk₁ hk₂ hd₁ hd₂ hap
  have hL : (L₁.join L₂ hap).toLink.image = L₁.toLink.image ∪ L₂.toLink.image :=
    SpatialFramedLink.image_join hap
  have hmem : ∀ {L' : SpatialFramedLink} {w : E3}, w ∉ L'.toLink.image →
      toSphereThree w ∉ L'.toLink.sphereImage :=
    fun hw hm => hw (toSphereThree_injective.mem_set_image.1 hm)
  -- the cores
  have hB₁ : ∀ i s, σ₁ i (s, 0) ∉ φ₁ '' closedBall 0 1 := fun i s ⟨v, hv, e⟩ =>
    hg₁.core_notMem i s ⟨_, (hk₁ v (closedBall_subset_closedBall (by norm_num) hv)).1,
      ((hk₁ v (closedBall_subset_closedBall (by norm_num) hv)).2).trans e⟩
  have hB₂ : ∀ i s, σ₂ i (s, 0) ∉ φ₂ '' closedBall 0 1 := fun i s ⟨v, hv, e⟩ =>
    hg₂.core_notMem i s ⟨_, (hk₂ v (closedBall_subset_closedBall (by norm_num) hv)).1,
      ((hk₂ v (closedBall_subset_closedBall (by norm_num) hv)).2).trans e⟩
  have hcore : ∀ i s, σ i (s, 0) ∉ X.graph.image := fun i s hm => by
    induction i using Fin.addCases with
    | left i =>
      rw [hσ₁] at hm
      exact hcore₁ i s
        ((h.exterior₁.apply_mem_image_iff h.injOn₁ h.coupon_mem_compl₁ (hB₁ i s)).1 hm)
    | right j =>
      rw [hσ₂] at hm
      exact hcore₂ j s
        ((h.exterior₂.apply_mem_image_iff h.injOn₂ h.coupon_mem_compl₂ (hB₂ j s)).1 hm)
  have hout : SphereThree.northPole ∉ toSphereThree '' closedBall (0 : E3) 1 :=
    fun ⟨w, _, e⟩ => toSphereThree_ne_northPole w e
  have hpole : ψ SphereThree.northPole ∉ X.graph.image := fun hm => by
    rw [hψ₁ _ hout] at hm
    exact hpole₁ ((h.exterior₁.apply_mem_image_iff h.injOn₁ h.coupon_mem_compl₁
      (notMem_ball_of_chart hg₁ hk₁ hout L₁.toLink.northPole_notMem_sphereImage)).1 hm)
  have hclass : ∀ i (γ : C(Circle, ↥X.graph.imageᶜ)),
      (∀ s : ℝ, (γ (Circle.exp (2 * π * s)) : X.manifold.carrier) = σ i (s, 0)) →
        X.omega (loopHomologyClass γ) ∉ integralDegrees := fun i γ hγ => by
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨γ₀, hγ₀⟩ := exists_circleLoop (S := Y₁.graph.imageᶜ)
        (f := fun s => σ₁ i (s, 0)) (continuous_iff_continuousAt.2 fun s =>
          (hg₁.solid_localDiffeomorph i (s, 0)).contMDiffAt.continuousAt.comp
            (f := fun s : ℝ => (s, (0 : ℂ))) (by fun_prop))
        (fun s => hg₁.solid_periodic i s 0) (hcore₁ i)
      have hw : ∀ w, ∃ s : ℝ, w = Circle.exp (2 * π * s) := fun w => by
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
        exact ⟨θ / (2 * π), congrArg Circle.exp (by field_simp)⟩
      rw [h.exterior₁.omega_eq (c₀ := γ₀)]
      · exact hclass₁ i γ₀ hγ₀
      · intro w; obtain ⟨s, rfl⟩ := hw w; rw [hγ₀]; exact hB₁ i s
      · intro w; obtain ⟨s, rfl⟩ := hw w; rw [hγ, hσ₁, hγ₀]; rfl
    | right j =>
      obtain ⟨γ₀, hγ₀⟩ := exists_circleLoop (S := Y₂.graph.imageᶜ)
        (f := fun s => σ₂ j (s, 0)) (continuous_iff_continuousAt.2 fun s =>
          (hg₂.solid_localDiffeomorph j (s, 0)).contMDiffAt.continuousAt.comp
            (f := fun s : ℝ => (s, (0 : ℂ))) (by fun_prop))
        (fun s => hg₂.solid_periodic j s 0) (hcore₂ j)
      have hw : ∀ w, ∃ s : ℝ, w = Circle.exp (2 * π * s) := fun w => by
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
        exact ⟨θ / (2 * π), congrArg Circle.exp (by field_simp)⟩
      rw [h.exterior₂.omega_eq (c₀ := γ₀)]
      · exact hclass₂ j γ₀ hγ₀
      · intro w; obtain ⟨s, rfl⟩ := hw w; rw [hγ₀]; exact hB₂ j s
      · intro w; obtain ⟨s, rfl⟩ := hw w; rw [hγ, hσ₂, hγ₀]; rfl
  obtain ⟨G, g, hR, hgI, hGP⟩ := exists_isReadBy_picture hg hcore hpole hclass
  obtain ⟨G₁, g₁, hR₁, hgI₁, hGP₁⟩ := exists_isReadBy_picture hg₁ hcore₁ hpole₁ hclass₁
  -- the maps of space
  set F := ψ ∘ toSphereThree
  set F₁ := ψ₁ ∘ toSphereThree
  set F₂ := ψ₂ ∘ toSphereThree
  have hGV : G.1.image ⊆ (L₁.join L₂ hap).toLink.imageᶜ :=
    fun z hz => disjoint_right.1 hR.disjoint hz
  have hG₁V : G₁.1.image ⊆ L₁.toLink.imageᶜ := fun z hz => disjoint_right.1 hR₁.disjoint hz
  have hsep : ∀ {w : E3}, w ∈ (L₁.join L₂ hap).toLink.imageᶜ →
      w ∉ L₁.toLink.image ∧ w ∉ L₂.toLink.image := fun {w} hw =>
    ⟨fun h' => hw (hL.symm ▸ .inl h'), fun h' => hw (hL.symm ▸ .inr h')⟩
  have hF₁ : ∀ w ∈ (L₁.join L₂ hap).toLink.imageᶜ ∩ (closedBall (0 : E3) 1)ᶜ,
      F₁ w ∉ φ₁ '' closedBall 0 1 ∧
      MDifferentiableAt (𝓡 3) (𝓡 3) F₁ w ∧ F =ᶠ[𝓝 w] e₁ ∘ F₁ := fun w hw => by
    have hq : toSphereThree w ∉ toSphereThree '' closedBall (0 : E3) 1 :=
      fun hm => hw.2 (toSphereThree_injective.mem_set_image.1 hm)
    refine ⟨notMem_ball_of_chart hg₁ hk₁ hq (hmem (hsep hw.1).1),
      (hg₁.isLocalDiffeomorphAt_comp_toSphereThree (hsep hw.1).1).mdifferentiableAt (by simp), ?_⟩
    filter_upwards [(isClosed_closedBall).isOpen_compl.mem_nhds hw.2] with z hz
    exact hψ₁ _ fun hm => hz (toSphereThree_injective.mem_set_image.1 hm)
  have hF₂ : ∀ w ∈ (L₁.join L₂ hap).toLink.imageᶜ ∩ ball (0 : E3) 4, F₂ w ∉ φ₂ '' closedBall 0 1 ∧
      MDifferentiableAt (𝓡 3) (𝓡 3) F₂ w ∧ F =ᶠ[𝓝 w] e₂ ∘ F₂ := fun w hw => by
    refine ⟨notMem_ball_of_turnChart hg₂ hk₂ (mem_ball_zero_iff.1 hw.2) (hmem (hsep hw.1).2),
      (hg₂.isLocalDiffeomorphAt_comp_toSphereThree (hsep hw.1).2).mdifferentiableAt (by simp), ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hw.2,
      L₂.toLink.isCompact_image.isClosed.isOpen_compl.mem_nhds (hsep hw.1).2] with z hz hz₂
    exact hψ₂ z hz (hmem hz₂)
  have hiff₁ : ∀ w ∈ (L₁.join L₂ hap).toLink.imageᶜ, F w ∈ e₁ '' (φ₁ '' closedBall 0 1)ᶜ →
      w ∈ (closedBall (0 : E3) 1)ᶜ := by
    rintro w hw ⟨p, hp, e⟩ hw1
    obtain ⟨hB, -, hev⟩ := hF₂ w ⟨hw, h1 hw1⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hpv⟩ := h.overlap ⟨⟨p, hp, e⟩, F₂ w, hB, hev.self_of_nhds.symm⟩
    have hv1 : v ∈ (closedBall (0 : E3) 1)ᶜ := fun hm => by
      linarith [mem_closedBall_zero_iff.1 hm, hv.1]
    have hv4 : v ∈ closedBall (0 : E3) 4 := mem_closedBall_zero_iff.2 hv.2.le
    have hvL : v ∈ (L₁.join L₂ hap).toLink.imageᶜ := fun hm => by
      rw [hL] at hm
      rcases hm with hm | hm
      · exact (hk₁ v hv4).1 (mem_image_of_mem _ hm)
      · exact hv1 (ball_subset_closedBall (hL₂ball hm))
    have : F v = F w := ((hF₁ v ⟨hvL, hv1⟩).2.2.self_of_nhds.trans
      (congrArg e₁ (hk₁ v hv4).2)).trans hpv
    exact hv1 (hg.injOn_comp_toSphereThree hvL hw this ▸ hw1)
  have hiff₂ : ∀ w ∈ (L₁.join L₂ hap).toLink.imageᶜ, F w ∈ e₂ '' (φ₂ '' closedBall 0 1)ᶜ →
      w ∈ ball (0 : E3) 4 := by
    rintro w hw ⟨p, hp, e⟩
    by_contra hw4
    have hw1 : w ∈ (closedBall (0 : E3) 1)ᶜ := fun hm => hw4 (h1 hm)
    obtain ⟨hB, -, hev⟩ := hF₁ w ⟨hw, hw1⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hpv⟩ := h.overlap ⟨⟨F₁ w, hB, hev.self_of_nhds.symm⟩, p, hp, e⟩
    have hv4 : v ∈ closedBall (0 : E3) 4 := mem_closedBall_zero_iff.2 hv.2.le
    have hw' : F₁ w = F₁ v :=
      (h.injOn₁ (h.chart₁.notMem_of_mem_collarShell hv) hB
        (hpv.trans hev.self_of_nhds)).symm.trans (hk₁ v hv4).2.symm
    have := hg₁.injOn_comp_toSphereThree (hsep hw).1
      (fun hm => (hk₁ v hv4).1 (mem_image_of_mem _ hm)) hw'
    exact hw4 (this ▸ mem_ball_zero_iff.2 hv.2)
  have hGout := h.exterior₁.restrict_map_eq h.injOn₁ h.coupon_mem_compl₁ hGV hGP hF₁ hiff₁
  have hdiff₁ : ∀ z ∈ L₁.toLink.imageᶜ, Injective (mfderiv (𝓡 3) (𝓡 3) F₁ z) := fun z hz =>
    (bijective_differential (hg₁.isLocalDiffeomorphAt_comp_toSphereThree hz) (by simp)).injective
  have hpts : ∀ (T : SpaceRibbonGraph r) (U : Set E3),
      ((RibbonPicture.ofGraph T.1).restrict U).points ⊆ T.1.image := fun T U =>
    (RibbonPicture.points_restrict_subset _ _).trans (RibbonPicture.points_ofGraph T.1).le
  have hsubL : (L₁.join L₂ hap).toLink.imageᶜ ⊆ L₁.toLink.imageᶜ := fun z hz => (hsep hz).1
  refine ⟨hap, ψ, σ, G, g, G₁, g₁, hτ, hg, ⟨hR, hgI, hR₁, hgI₁, fun i => ?_, ?_,
    h.exterior₂.restrict_map_eq h.injOn₂ h.coupon_mem_compl₂ hGV hGP hF₂ hiff₂, hGP₁, ?_,
    fun j K γ hK₂ hKball hKG hγ => ?_⟩, hGP, hcore, hpole, hψ₁⟩
  · -- a degree of the first link
    set C := closedBall (0 : E3) 4 ∪ (G.1.image ∪ G₁.1.image)
    have hd : Disjoint L₁.toLink.image C := disjoint_left.2 fun z hz hm => by
      rcases hm with hm | hm | hm
      · obtain ⟨k, a, rfl⟩ := mem_iUnion.1 hz
        exact hcirc₁ k a hm
      · exact disjoint_left.1 hR.disjoint (hL.symm ▸ .inl hz) hm
      · exact disjoint_left.1 hR₁.disjoint hz hm
    obtain ⟨γ, hγ⟩ := hg₁.tubes.exists_isMeridianLoop_union
      (isClosed_closedBall.union (G.1.isCompact_image.isClosed.union
        G₁.1.isCompact_image.isClosed)) hd i
    have hcurve : range (L₁.curve i) ⊆ L₁.toLink.image := fun z hz =>
      mem_iUnion.2 ⟨i, hz⟩
    obtain ⟨γX, hγX, hγX'⟩ := hγ.exists_recast
      (K := (L₁.join L₂ hap).toLink.image ∪ G.1.image) hcurve
      (fun z hz => .inl (hL.symm ▸ .inl hz)) (by
        rintro z (hz | hz)
        · rw [hL] at hz
          exact hz.imp id fun hz₂ => .inl (mem_closedBall_zero_iff.2
            ((mem_ball_zero_iff.1 (hL₂ball hz₂)).le.trans (by norm_num)))
        · exact .inr (.inr (.inl hz)))
    obtain ⟨γ₁, hγ₁, hγ₁'⟩ := hγ.exists_recast (K := L₁.toLink.image ∪ G₁.1.image) hcurve
      subset_union_left (by
        rintro z (hz | hz)
        exacts [.inl hz, .inr (.inr (.inr hz))])
    obtain ⟨J, hJ⟩ := exists_exteriorMap hg hR.disjoint hR.carried
    obtain ⟨J₁, hJ₁⟩ := exists_exteriorMap hg₁ hR₁.disjoint hR₁.carried
    rw [hR.degree (Fin.castAdd _ i) γX (J.comp γX)
      (by rw [SpatialFramedLink.join_curve_left]; exact hγX') fun w => hJ _,
      hR₁.degree i γ₁ (J₁.comp γ₁) hγ₁' fun w => hJ₁ _]
    have hout' : ∀ w, (γ w : E3) ∈
        (L₁.join L₂ hap).toLink.imageᶜ ∩ (closedBall (0 : E3) 1)ᶜ := fun w =>
      ⟨fun hm => (γX w).2 (.inl (hγX w ▸ hm)), fun hm => (γ w).2
        (.inr (.inl (closedBall_subset_closedBall (by norm_num) hm)))⟩
    refine h.exterior₁.omega_eq (fun w => ?_) fun w => ?_
    · rw [ContinuousMap.comp_apply, hJ₁, hγ₁]
      exact (hF₁ _ (hout' w)).1
    · rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hJ, hJ₁, hγX, hγ₁]
      exact (hF₁ _ (hout' w)).2.2.self_of_nhds
  · -- outside the unit ball
    have hG₁ : ((RibbonPicture.ofGraph G₁.1).restrict (closedBall 0 1)ᶜ).map F₁ =
        (RibbonPicture.ofGraph Y₁.graph).restrict (φ₁ '' closedBall 0 1)ᶜ := by
      rw [← hGP₁, RibbonPicture.restrict_map]
      refine congrArg _ (RibbonPicture.restrict_congr _ fun z hz => ?_).symm
      rw [RibbonPicture.points_ofGraph] at hz
      refine ⟨fun hm hz1 => hm ⟨z, hz1, (hk₁ z (closedBall_subset_closedBall (by norm_num)
        hz1)).2.symm⟩, fun hm hm' => notMem_ball_of_chart hg₁ hk₁
          (fun hq => hm (toSphereThree_injective.mem_set_image.1 hq)) (hmem (hG₁V hz)) hm'⟩
    exact RibbonPicture.eq_of_map_eq hg₁.injOn_comp_toSphereThree hdiff₁
      ((hpts G _).trans (hGV.trans hsubL)) ((hpts G₁ _).trans hG₁V)
      (fun d hd => RibbonPicture.direction_proj G.1 d hd.1)
      (fun d hd => RibbonPicture.direction_proj G₁.1 d hd.1) (hGout.trans hG₁.symm)
  · -- the row
    obtain ⟨P, hP, hPe⟩ := h.row
    refine ⟨P, hP, ?_⟩
    have hPpts : P.points ⊆ collarShell := by
      rintro z (⟨d, hd, rfl⟩ | hz)
      · exact (hP.straight d hd).1
      · obtain ⟨c, hc, -⟩ := mem_iUnion₂.1 hz
        exact absurd hc (eq_empty_iff_forall_notMem.1 hP.coupons c)
    have hgerm : ∀ z ∈ collarShell, φ₁ =ᶠ[𝓝 z] F₁ := fun z hz => by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz.2 : z ∈ ball (0 : E3) 4)]
        with w hw using (hk₁ w (ball_subset_closedBall hw)).2.symm
    have hPd : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj := fun d hd => by
      obtain ⟨d', hd', e⟩ : ∃ d' ∈ ((RibbonPicture.ofGraph Y₁.graph).restrict
          (φ₁ '' collarShell)).ribbons, d' = (tangentMap (𝓡 3) (𝓡 3) φ₁ d.framed,
            tangentMap (𝓡 3) (𝓡 3) φ₁ d.direction, d.colour) :=
        ⟨_, hPe ▸ ⟨d, hd, rfl⟩, rfl⟩
      exact h.chart₁.injective (e ▸ RibbonPicture.direction_proj Y₁.graph d' hd'.1 :)
    refine RibbonPicture.eq_of_map_eq hg₁.injOn_comp_toSphereThree hdiff₁
      ((hpts G₁ _).trans hG₁V) (fun z hz => ?_)
      (fun d hd => RibbonPicture.direction_proj G₁.1 d hd.1) hPd ?_
    · exact fun hm => (hk₁ z (mem_closedBall_zero_iff.2 (hPpts hz).2.le)).1 (mem_image_of_mem _ hm)
    · rw [← RibbonPicture.map_congr_germ hPd fun z hz => hgerm z (hPpts hz), ← hPe, ← hGP₁,
        RibbonPicture.restrict_map]
      refine congrArg _ (RibbonPicture.restrict_congr _ fun z hz => ?_)
      rw [RibbonPicture.points_ofGraph] at hz
      refine ⟨fun hm => ⟨z, hm, ((hgerm z hm).self_of_nhds)⟩, fun ⟨v, hv, e⟩ => ?_⟩
      rwa [← hg₁.injOn_comp_toSphereThree (fun hm => (hk₁ v (mem_closedBall_zero_iff.2 hv.2.le)).1
        (mem_image_of_mem _ hm)) (hG₁V hz) ((hgerm v hv).self_of_nhds.symm.trans e)]
  · -- a degree of the second link
    have hin : ∀ w, (γ w : E3) ∈ ball (0 : E3) 1 := fun w =>
      by_contra fun hm => (γ w).2 (hKball hm)
    have hLw : ∀ w, (γ w : E3) ∈ (L₁.join L₂ hap).toLink.imageᶜ ∩ ball (0 : E3) 4 := fun w =>
      ⟨fun hm => by
        rw [hL] at hm
        rcases hm with hm | hm
        · obtain ⟨k, a, e⟩ := mem_iUnion.1 hm
          exact hcirc₁ k a (mem_closedBall_zero_iff.2 (e ▸
            ((mem_ball_zero_iff.1 (hin w)).le.trans (by norm_num))))
        · exact (γ w).2 (hK₂ hm),
      ball_subset_ball (by norm_num) (hin w)⟩
    obtain ⟨φ, hφ, hinj, ho, hax, ⟨s, hs, hsc, hsa⟩, hw⟩ := hγ
    have hcurve : range (L₂.curve j) ⊆ L₂.toLink.image := fun z hz => mem_iUnion.2 ⟨j, hz⟩
    have hrange : ∀ u, φ u ∈ ball (0 : E3) 1 := fun u => by
      by_contra hm
      obtain ⟨hu0, hu1⟩ := (hax u).1 (hKball hm)
      have hu' : u = !₂[0, 0, u 2] := by
        ext i
        fin_cases i <;> simp [hu0, hu1]

      exact hm (by rw [hu', (hsa _).2]; exact hcirc₂ j _)
    have hoffG : ∀ u, φ u ∈ G.1.image → φ u ∈ L₂.toLink.image := fun u hu => by
      obtain ⟨hu0, hu1⟩ := (hax u).1 (hKG ⟨hu, hrange u⟩)
      have hu' : u = !₂[0, 0, u 2] := by
        ext i
        fin_cases i <;> simp [hu0, hu1]

      rw [hu']
      exact hcurve ⟨_, (hsa _).2.symm⟩
    let γX : C(Circle, ↥((L₁.join L₂ hap).toLink.image ∪ G.1.image)ᶜ) :=
      ⟨fun w => ⟨γ w, fun hm => hm.elim (hLw w).1 fun hG =>
        (γ w).2 (hK₂ (hw w ▸ hoffG _ (hw w ▸ hG)))⟩, by fun_prop⟩
    have hmer : IsMeridianLoop (standardOrientation 3) ((L₁.join L₂ hap).toLink.image ∪ G.1.image)
        ((L₁.join L₂ hap).curve (Fin.natAdd _ j)) univ γX := by
      rw [SpatialFramedLink.join_curve_right]
      refine ⟨φ, hφ, hinj, ho, fun u => ⟨fun hm => (hax u).1 ?_, fun hu => .inl ?_⟩,
        ⟨s, hs, hsc, hsa⟩, hw⟩
      · rcases hm with hm | hm
        · rw [hL] at hm
          rcases hm with hm | hm
          · obtain ⟨k, a, e⟩ := mem_iUnion.1 hm
            exact absurd (mem_closedBall_zero_iff.2 (e ▸
              ((mem_ball_zero_iff.1 (hrange u)).le.trans (by norm_num)))) (hcirc₁ k a)
          · exact hK₂ hm
        · exact hK₂ (hoffG u hm)
      · have hu' : u = !₂[0, 0, u 2] := by
          ext i
          fin_cases i <;> simp [hu.1, hu.2]
        rw [hu', hL]
        exact .inr (hcurve ⟨_, (hsa _).2.symm⟩)
    obtain ⟨J, hJ⟩ := exists_exteriorMap hg hR.disjoint hR.carried
    have hval : ∀ w, (J (γX w) : X.manifold.carrier) = e₂ (F₂ (γ w)) := fun w =>
      (hJ _).trans (hF₂ _ (hLw w)).2.2.self_of_nhds
    have hc0 : ∀ w, F₂ (γ w) ∉ Y₂.graph.image := fun w hm => (J (γX w)).2 (by
      rw [hval w]
      exact (h.exterior₂.apply_mem_image_iff h.injOn₂ h.coupon_mem_compl₂
        (hF₂ _ (hLw w)).1).2 hm)
    have hc : Continuous fun w => F₂ (γ w) := continuous_iff_continuousAt.2 fun w =>
      (hg₂.isLocalDiffeomorphAt_comp_toSphereThree (hsep (hLw w).1).2).contMDiffAt.continuousAt.comp
        (f := fun w => (γ w : E3)) (by fun_prop)
    refine ⟨⟨fun w => ⟨F₂ (γ w), hc0 w⟩, hc.subtype_mk _⟩, fun w => rfl, ?_⟩
    rw [hR.degree (Fin.natAdd _ j) γX (J.comp γX) hmer fun w => hJ _]
    exact h.exterior₂.omega_eq (fun w => (hF₂ _ (hLw w)).1) hval

end ColouredTriple

end Canon

end

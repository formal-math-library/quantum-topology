import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.JoinTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.TurnChart

/-!
# Surgery on two links for a sum

If the two triples are surgeries on links that see the capped balls in the standard chart and in
the chart of the pole, then the first link lies outside the ball of radius four and the second in
the unit ball, and their union has the sum as its surgery, by the two gluing maps followed by the
maps of the exteriors.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_shrink_off`
* `Canon.SpatialFramedLink.image_join`
* `Canon.ColouredTriple.IsSphereSum.exists_gluing`
-/

noncomputable section

open Set Function Metric Filter
open scoped Real Manifold ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Tubes and solid tori of a surgery are squeezed off a closed set that the link misses. -/
theorem Link.IsSurgeryGluing.exists_shrink_off {M : Type*} [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} {f : Fin L.numComponents → ℤ}
    (g : L.IsSurgeryGluing o τ ψ σ) (hτ : L.HasTubeFramings τ f) {C : Set E3} (hC : IsClosed C)
    (hd : ∀ i t, L.curve i t ∉ C) :
    ∃ τ' σ', L.HasTubeFramings τ' f ∧ L.IsSurgeryGluing o τ' ψ σ' ∧
      (∀ i p, τ' i p ∉ C) ∧ ∀ i t, σ' i (t, 0) = σ i (t, 0) := by
  choose δ hδ hoff using fun i => g.tubes.exists_thin i hC (hd i)
  exact ⟨_, _, hτ.shrink hδ, g.shrink hδ,
    fun i p => hoff i _ _ (norm_squeeze_lt (hδ i) _), fun i t => by simp [squeeze_zero]⟩

/-- Two framed links as one cover the points of both. -/
theorem SpatialFramedLink.image_join {A B : SpatialFramedLink} (hap : A.IsApart B) :
    (A.join B hap).toLink.image = A.toLink.image ∪ B.toLink.image := by
  simp only [Link.image]
  refine Set.ext fun p => ?_
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact .inl ⟨i, by rwa [join_curve_left] at hi⟩
    | right i => exact .inr ⟨i, by rwa [join_curve_right] at hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨Fin.castAdd _ i, by rwa [join_curve_left]⟩
    · exact ⟨Fin.natAdd _ i, by rwa [join_curve_right]⟩

/-- Outside the unit ball the chart of the pole is the change of chart in the collar. -/
lemma toSphereThree_eq_turnChart {w : E3} (hw : 1 ≤ ‖w‖) :
    toSphereThree w = turnChart (sphereTurn w) ∧ sphereTurn w ∈ closedBall (0 : E3) 4 := by
  have h0 : (0 : ℝ) < ‖w‖ := by linarith
  have hn : sphereTurn w ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_sphereTurn]; positivity)
  refine ⟨by rw [turnChart_eq hn, sphereTurn_sphereTurn], ?_⟩
  rw [mem_closedBall_zero_iff, norm_sphereTurn, div_le_iff₀ h0]
  linarith

/-- A point of the chart of the pole in the closed unit ball lies outside the ball of radius
four. -/
lemma turnChart_ne_of_norm_lt {w v : E3} (hw : ‖w‖ < 4) (hv : v ∈ closedBall (0 : E3) 1) :
    turnChart v ≠ toSphereThree w := by
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [turnChart_zero]
    exact (toSphereThree_ne_northPole w).symm
  · intro e
    rw [turnChart_eq hv0] at e
    have := congrArg norm (toSphereThree_injective e)
    rw [norm_sphereTurn] at this
    have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv0
    rw [div_eq_iff h0.ne'] at this
    nlinarith [mem_closedBall_zero_iff.1 hv, norm_nonneg w]

/-- A solid torus of a surgery keeps away from the image of a set of space off the link that its
tube misses. -/
lemma Link.IsSurgeryGluing.solid_notMem {M : Type*} [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o τ ψ σ) {Q : Set SphereThree}
    (hQ : Disjoint Q L.sphereImage) {i : Fin L.numComponents}
    (hτ : ∀ p, toSphereThree (τ i p) ∉ Q) (p : ℝ × ℂ) : σ i p ∉ ψ '' Q := by
  rintro ⟨q, hq, e⟩
  rcases eq_or_ne p.2 0 with h | h
  · refine g.core_notMem i p.1 ⟨q, disjoint_left.1 hQ hq, ?_⟩
    rw [e, ← h]
  · have hs : σ i p = ψ (toSphereThree (τ i (Complex.arg p.2 / (2 * π),
        (‖p.2‖ : ℂ) * unitPoint p.1))) := by
      rw [← g.gluing i p.1 _ ‖p.2‖ (norm_pos_iff.2 h), norm_mul_unitPoint_arg]
    rw [hs] at e
    have hoff : toSphereThree (τ i (Complex.arg p.2 / (2 * π), (‖p.2‖ : ℂ) * unitPoint p.1)) ∉
        L.sphereImage := by
      rintro ⟨y, hy, e'⟩
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨-, h2, -⟩ := g.tubes.eq_imp j i (t, 0) _
        ((g.tubes.core j t).trans (toSphereThree_injective e'))
      simp [unitPoint, h] at h2
    exact hτ _ (g.exterior_injective (disjoint_left.1 hQ hq) hoff e ▸ hq)

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo] {X Y₁ Y₂ : ColouredTriple r} {φ₁ : E3 → Y₁.manifold.carrier}
  {φ₂ : E3 → Y₂.manifold.carrier} {e₁ : Y₁.manifold.carrier → X.manifold.carrier}
  {e₂ : Y₂.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
  {L₁ L₂ : SpatialFramedLink} {τ₁ : Fin L₁.numComponents → ℝ × ℂ → E3}
  {τ₂ : Fin L₂.numComponents → ℝ × ℂ → E3} {ψ₁ : SphereThree → Y₁.manifold.carrier}
  {ψ₂ : SphereThree → Y₂.manifold.carrier}
  {σ₁ : Fin L₁.numComponents → ℝ × ℂ → Y₁.manifold.carrier}
  {σ₂ : Fin L₂.numComponents → ℝ × ℂ → Y₂.manifold.carrier}

/-- A point of a triple whose capped ball is seen in the standard chart lies outside the ball of
radius one when its point in the sphere does. -/
lemma notMem_ball_of_chart (hg₁ : L₁.toLink.IsSurgeryGluing Y₁.manifold.orientation τ₁ ψ₁ σ₁)
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L₁.toLink.sphereImage ∧ ψ₁ (toSphereThree w) = φ₁ w)
    {q : SphereThree} (hq : q ∉ toSphereThree '' closedBall (0 : E3) 1)
    (hqL : q ∉ L₁.toLink.sphereImage) : ψ₁ q ∉ φ₁ '' closedBall 0 1 := by
  rintro ⟨v, hv, e⟩
  have hv4 : v ∈ closedBall (0 : E3) 4 := closedBall_subset_closedBall (by norm_num) hv
  exact hq ⟨v, hv, hg₁.exterior_injective (hk₁ v hv4).1 hqL ((hk₁ v hv4).2.trans e)⟩

/-- A point of a triple whose capped ball is seen about the pole lies outside the ball of radius
one when its point in space lies in the ball of radius four. -/
lemma notMem_ball_of_turnChart (hg₂ : L₂.toLink.IsSurgeryGluing Y₂.manifold.orientation τ₂ ψ₂ σ₂)
    (hk₂ : ∀ v ∈ closedBall (0 : E3) 4,
      turnChart v ∉ L₂.toLink.sphereImage ∧ ψ₂ (turnChart v) = φ₂ v)
    {w : E3} (hw : ‖w‖ < 4) (hwL : toSphereThree w ∉ L₂.toLink.sphereImage) :
    ψ₂ (toSphereThree w) ∉ φ₂ '' closedBall 0 1 := by
  rintro ⟨v, hv, e⟩
  have hv4 : v ∈ closedBall (0 : E3) 4 := closedBall_subset_closedBall (by norm_num) hv
  exact turnChart_ne_of_norm_lt hw hv
    (hg₂.exterior_injective (hk₂ v hv4).1 hwL ((hk₂ v hv4).2.trans e))

open scoped Classical in
/-- **Surgery on two separated links gives the sum.** The gluing map is that of the first triple
outside the unit ball and that of the second inside the ball of radius four, each followed by the
map of the exterior. -/
theorem IsSphereSum.exists_gluing (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x)
    (hg₁ : L₁.toLink.IsSurgeryGluing Y₁.manifold.orientation τ₁ ψ₁ σ₁)
    (hτ₁ : L₁.toLink.HasTubeFramings τ₁ L₁.framingNumber)
    (hg₂ : L₂.toLink.IsSurgeryGluing Y₂.manifold.orientation τ₂ ψ₂ σ₂)
    (hτ₂ : L₂.toLink.HasTubeFramings τ₂ L₂.framingNumber)
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L₁.toLink.sphereImage ∧ ψ₁ (toSphereThree w) = φ₁ w)
    (hk₂ : ∀ v ∈ closedBall (0 : E3) 4,
      turnChart v ∉ L₂.toLink.sphereImage ∧ ψ₂ (turnChart v) = φ₂ v)
    (hd₁ : ∀ i p, τ₁ i p ∉ closedBall (0 : E3) 4) (hd₂ : ∀ i p, τ₂ i p ∈ ball (0 : E3) 1)
    (hap : L₁.IsApart L₂) :
    ∃ (ψ : SphereThree → X.manifold.carrier)
      (σ : Fin (L₁.join L₂ hap).numComponents → ℝ × ℂ → X.manifold.carrier),
      (L₁.join L₂ hap).toLink.HasTubeFramings (Fin.append τ₁ τ₂)
        (L₁.join L₂ hap).framingNumber ∧
      (L₁.join L₂ hap).toLink.IsSurgeryGluing X.manifold.orientation (Fin.append τ₁ τ₂) ψ σ ∧
      (∀ q ∉ toSphereThree '' closedBall (0 : E3) 1, ψ q = e₁ (ψ₁ q)) ∧
      (∀ w ∈ ball (0 : E3) 4, toSphereThree w ∉ L₂.toLink.sphereImage →
        ψ (toSphereThree w) = e₂ (ψ₂ (toSphereThree w))) ∧
      (∀ i, σ (Fin.castAdd _ i) = e₁ ∘ σ₁ i) ∧ ∀ j, σ (Fin.natAdd _ j) = e₂ ∘ σ₂ j := by
  set L := L₁.join L₂ hap
  set ψ : SphereThree → X.manifold.carrier := fun q =>
    if q ∈ toSphereThree '' closedBall (0 : E3) 1 then e₂ (ψ₂ q) else e₁ (ψ₁ q)
  have hcirc : ∀ i t, L₁.curve i t ∉ closedBall (0 : E3) 4 := fun i t => by
    rw [← hg₁.tubes.core i t]; exact hd₁ i _
  have hcirc₂ : ∀ j t, L₂.curve j t ∈ ball (0 : E3) 1 := fun j t => by
    rw [← hg₂.tubes.core j t]; exact hd₂ j _
  have hL : L.toLink.sphereImage = L₁.toLink.sphereImage ∪ L₂.toLink.sphereImage := by
    rw [Link.sphereImage, SpatialFramedLink.image_join, image_union]
    rfl
  have hin : ∀ {w : E3}, ‖w‖ ≤ 4 → toSphereThree w ∉ L₁.toLink.sphereImage := fun {w} hw =>
    (hk₁ w (mem_closedBall_zero_iff.2 hw)).1
  -- the two descriptions agree on the collar
  have hψ₁ : ∀ q ∉ toSphereThree '' closedBall (0 : E3) 1, ψ q = e₁ (ψ₁ q) := fun q hq =>
    if_neg hq
  have hψ₂ : ∀ w ∈ ball (0 : E3) 4, ψ (toSphereThree w) = e₂ (ψ₂ (toSphereThree w)) := by
    intro w hw
    by_cases h1 : w ∈ closedBall (0 : E3) 1
    · exact if_pos (mem_image_of_mem _ h1)
    · have hwn : 1 < ‖w‖ := not_le.1 fun h' => h1 (mem_closedBall_zero_iff.2 h')
      obtain ⟨e, hm⟩ := toSphereThree_eq_turnChart hwn.le
      rw [hψ₁ _ fun ⟨v, hv, e⟩ => h1 (toSphereThree_injective e ▸ hv),
        (hk₁ w (ball_subset_closedBall hw)).2, e, (hk₂ _ hm).2]
      exact h.turn w ⟨hwn, mem_ball_zero_iff.1 hw⟩
  have hcase : ∀ q, q ∉ toSphereThree '' closedBall (0 : E3) 1 ∨
      ∃ w ∈ closedBall (0 : E3) 1, q = toSphereThree w := fun q =>
    (em (q ∈ toSphereThree '' closedBall (0 : E3) 1)).symm.imp id
      fun ⟨w, hw, e⟩ => ⟨w, hw, e.symm⟩
  have hsub : closedBall (0 : E3) 1 ⊆ ball 0 4 := closedBall_subset_ball (by norm_num)
  -- a point in both images comes from the collar
  have hmeet : ∀ p ∉ φ₁ '' closedBall 0 1, ∀ p' ∉ φ₂ '' closedBall 0 1, e₁ p = e₂ p' →
      ∃ v ∈ collarShell, p = φ₁ v ∧ p' = φ₂ (sphereTurn v) := fun p hp p' hp' e => by
    obtain ⟨_, ⟨v, hv, rfl⟩, hpv⟩ := h.overlap ⟨⟨p, hp, rfl⟩, p', hp', e.symm⟩
    have hv' : φ₁ v ∉ φ₁ '' closedBall 0 1 := fun ⟨u, hu, e'⟩ => by
      rw [h.chart₁.injective e'] at hu
      linarith [mem_closedBall_zero_iff.1 hu, hv.1]
    have hv₂ : φ₂ (sphereTurn v) ∉ φ₂ '' closedBall 0 1 := fun ⟨u, hu, e'⟩ => by
      rw [h.chart₂.injective e'] at hu
      linarith [mem_closedBall_zero_iff.1 hu, (sphereTurn_mem_collarShell hv).1]
    exact ⟨v, hv, h.injOn₁ hp hv' hpv.symm,
      h.injOn₂ hp' hv₂ (e.symm.trans (hpv.symm.trans (h.turn v hv)))⟩
  have hQ₁ : Disjoint (toSphereThree '' closedBall (0 : E3) 4) L₁.toLink.sphereImage :=
    disjoint_left.2 fun _ ⟨w, hw, e⟩ => e ▸ (hk₁ w hw).1
  have hQ₂ : Disjoint (turnChart '' closedBall (0 : E3) 4) L₂.toLink.sphereImage :=
    disjoint_left.2 fun _ ⟨w, hw, e⟩ => e ▸ (hk₂ w hw).1
  have hs₁ : ∀ i p, σ₁ i p ∉ φ₁ '' closedBall 0 4 := fun i p ⟨v, hv, e⟩ =>
    hg₁.solid_notMem hQ₁ (i := i) (fun p ⟨w, hw, e⟩ => hd₁ i p (toSphereThree_injective e ▸ hw)) p
      ⟨_, mem_image_of_mem _ hv, ((hk₁ v hv).2).trans e⟩
  have hs₂ : ∀ j p, σ₂ j p ∉ φ₂ '' closedBall 0 4 := fun j p ⟨v, hv, e⟩ =>
    hg₂.solid_notMem hQ₂ (i := j) (fun p ⟨w, hw, e⟩ => by
      rcases eq_or_ne w 0 with rfl | hw0
      · exact toSphereThree_ne_northPole _ (e.symm.trans turnChart_zero)
      · rw [turnChart_eq hw0] at e
        have hn := mem_ball_zero_iff.1 (hd₂ j p)
        rw [← toSphereThree_injective e, norm_sphereTurn,
          div_lt_one (norm_pos_iff.2 hw0)] at hn
        linarith [mem_closedBall_zero_iff.1 hw]) p
      ⟨_, mem_image_of_mem _ hv, ((hk₂ v hv).2).trans e⟩
  have hb14 : ∀ {Y : Type} (φ : E3 → Y), φ '' closedBall 0 1 ⊆ φ '' closedBall 0 4 :=
    fun φ => image_mono (closedBall_subset_closedBall (by norm_num))
  have hpre : ∀ q, q ∉ L.toLink.sphereImage →
      q ∉ L₁.toLink.sphereImage ∧ q ∉ L₂.toLink.sphereImage := fun q hq =>
    ⟨fun h' => hq (hL ▸ .inl h'), fun h' => hq (hL ▸ .inr h')⟩
  have hopen₁ : ∀ q ∉ toSphereThree '' closedBall (0 : E3) 1, ψ =ᶠ[𝓝 q] e₁ ∘ ψ₁ := fun q hq =>
    eventually_of_mem (((isCompact_closedBall (0 : E3) 1).image continuous_toSphereThree).isClosed
      |>.isOpen_compl.mem_nhds hq) hψ₁
  have hdiff : ∀ q ∉ L.toLink.sphereImage, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ q ∧
      ∀ w, q = toSphereThree w → IsPositiveFrame (X.manifold.orientation.orient (ψ q))
        fun i => differential 𝓘(ℝ, E3) (𝓡 3) (ψ ∘ toSphereThree) w
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1) := by
    intro q hq
    obtain ⟨hq₁, hq₂⟩ := hpre q hq
    have frame : ∀ {Y : ColouredTriple r} {L' : SpatialFramedLink}
        {τ' : Fin L'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → Y.manifold.carrier}
        {σ' : Fin L'.numComponents → ℝ × ℂ → Y.manifold.carrier}
        {B : Set Y.manifold.carrier} {e : Y.manifold.carrier → X.manifold.carrier},
        L'.toLink.IsSurgeryGluing Y.manifold.orientation τ' ψ' σ' → IsExteriorMap X Y B e →
        q ∉ L'.toLink.sphereImage → ψ' q ∉ B → ψ =ᶠ[𝓝 q] e ∘ ψ' →
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ q ∧
          ∀ w, q = toSphereThree w → IsPositiveFrame (X.manifold.orientation.orient (ψ q))
            fun i => differential 𝓘(ℝ, E3) (𝓡 3) (ψ ∘ toSphereThree) w
              (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1) := by
      intro Y L' τ' ψ' σ' B e hg he hq' hB hev
      refine ⟨((hg.exterior_localDiffeomorph q hq').comp (hg := he.isLocalDiffeomorphAt _ hB)
        ).congr_of_eventuallyEq hev, ?_⟩
      rintro w rfl
      have hw : w ∉ L'.toLink.image := fun h' => hq' (mem_image_of_mem _ h')
      have hd : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (ψ' ∘ toSphereThree) w :=
        ((hg.exterior_localDiffeomorph _ hq').mdifferentiableAt (by simp)).comp w
          (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      have hev' : ψ ∘ toSphereThree =ᶠ[𝓝 w] e ∘ (ψ' ∘ toSphereThree) :=
        hev.comp_tendsto continuous_toSphereThree.continuousAt
      obtain ⟨hr, hp⟩ := he.positive _ hB
      rw [hev.self_of_nhds, differential, hev'.mfderiv_eq,
        mfderiv_comp w ((he.isLocalDiffeomorphAt _ hB).mdifferentiableAt (by simp)) hd]
      exact (hp _).1 (hg.exterior_oriented w hw)
    rcases hcase q with hout | ⟨w, hw, rfl⟩
    · exact frame hg₁ h.exterior₁ hq₁ (notMem_ball_of_chart hg₁ hk₁ hout hq₁) (hopen₁ q hout)
    · refine frame hg₂ h.exterior₂ hq₂
        (notMem_ball_of_turnChart hg₂ hk₂ (mem_ball_zero_iff.1 (hsub hw)) hq₂) ?_
      have ho : toSphereThree '' ball (0 : E3) 4 ∈ 𝓝 (toSphereThree w) :=
        isOpenEmbedding_toSphereThree.isOpenMap.image_mem_nhds
          (isOpen_ball.mem_nhds (hsub hw))
      exact eventually_of_mem ho fun _ ⟨v, hv, e⟩ => e ▸ hψ₂ v hv
  -- the gluing
  refine ⟨ψ, Fin.append (fun i => e₁ ∘ σ₁ i) fun j => e₂ ∘ σ₂ j,
    SpatialFramedLink.hasTubeFramings_join hap hτ₁ hτ₂ fun i j p q e =>
      hd₁ i p (e ▸ closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall (hd₂ j q))),
    ?_, hψ₁, fun w hw _ => hψ₂ w hw, fun i => Fin.append_left .., fun j => Fin.append_right ..⟩
  refine
    { tubes := (SpatialFramedLink.hasTubeFramings_join hap hτ₁ hτ₂ fun i j p q e =>
        hd₁ i p (e ▸ closedBall_subset_closedBall (by norm_num)
          (ball_subset_closedBall (hd₂ j q)))).1
      exterior_localDiffeomorph := fun q hq => (hdiff q hq).1
      exterior_injective := ?_
      exterior_oriented := fun w hw => (hdiff _ fun h' => hw
        (toSphereThree_injective.mem_set_image.1 h')).2 w rfl
      solid_localDiffeomorph := ?_
      solid_periodic := ?_
      gluing := ?_
      core_eq_imp := ?_
      core_notMem := ?_
      cover := ?_ }
  · -- injective
    intro q hq q' hq' e
    obtain ⟨hq₁, hq₂⟩ := hpre q hq
    obtain ⟨hq₁', hq₂'⟩ := hpre q' hq'
    have cross : ∀ {q : SphereThree} {w : E3}, q ∉ toSphereThree '' closedBall (0 : E3) 1 →
        q ∉ L₁.toLink.sphereImage → w ∈ closedBall (0 : E3) 1 →
        toSphereThree w ∉ L₂.toLink.sphereImage → ψ q ≠ ψ (toSphereThree w) := by
      intro q w hout hq₁ hw hw₂ e
      rw [hψ₁ q hout, hψ₂ w (hsub hw)] at e
      obtain ⟨v, hv, -, e'⟩ := hmeet _ (notMem_ball_of_chart hg₁ hk₁ hout hq₁) _
        (notMem_ball_of_turnChart hg₂ hk₂ (mem_ball_zero_iff.1 (hsub hw)) hw₂) e
      obtain ⟨hv', hm⟩ := toSphereThree_eq_turnChart hv.1.le
      have hwv : w = v := toSphereThree_injective
        (hg₂.exterior_injective hw₂ (hv' ▸ (hk₂ _ hm).1) (e'.trans (hv' ▸ (hk₂ _ hm).2).symm))
      linarith [hwv ▸ mem_closedBall_zero_iff.1 hw, hv.1]
    rcases hcase q with hout | ⟨w, hw, rfl⟩ <;> rcases hcase q' with hout' | ⟨w', hw', rfl⟩
    · rw [hψ₁ q hout, hψ₁ q' hout'] at e
      exact hg₁.exterior_injective hq₁ hq₁' (h.injOn₁ (notMem_ball_of_chart hg₁ hk₁ hout hq₁)
        (notMem_ball_of_chart hg₁ hk₁ hout' hq₁') e)
    · exact absurd e (cross hout hq₁ hw' hq₂')
    · exact absurd e.symm (cross hout' hq₁' hw hq₂)
    · rw [hψ₂ w (hsub hw), hψ₂ w' (hsub hw')] at e
      exact hg₂.exterior_injective hq₂ hq₂' (h.injOn₂
        (notMem_ball_of_turnChart hg₂ hk₂ (mem_ball_zero_iff.1 (hsub hw)) hq₂)
        (notMem_ball_of_turnChart hg₂ hk₂ (mem_ball_zero_iff.1 (hsub hw')) hq₂') e)
  · intro i p
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (hg₁.solid_localDiffeomorph i p).comp
        (hg := h.exterior₁.isLocalDiffeomorphAt _ fun hm => hs₁ i p (hb14 φ₁ hm))
    | right j =>
      rw [Fin.append_right]
      exact (hg₂.solid_localDiffeomorph j p).comp
        (hg := h.exterior₂.isLocalDiffeomorphAt _ fun hm => hs₂ j p (hb14 φ₂ hm))
  · intro i a b
    induction i using Fin.addCases <;> simp [hg₁.solid_periodic, hg₂.solid_periodic]
  · intro i a u ρ hρ
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left, comp_apply]
      rw [hg₁.gluing i a u ρ hρ, hψ₁]
      exact fun ⟨w, hw, e⟩ => hd₁ i _ (toSphereThree_injective e ▸
        closedBall_subset_closedBall (by norm_num) hw)
    | right j =>
      simp only [Fin.append_right, comp_apply]
      rw [hg₂.gluing j a u ρ hρ, hψ₂ _ (ball_subset_ball (by norm_num) (hd₂ j _))]
  · intro i j s u e
    have cross : ∀ i j s u, e₁ (σ₁ i (s, 0)) ≠ e₂ (σ₂ j (u, 0)) := fun i j s u e => by
      obtain ⟨v, hv, hv', -⟩ := hmeet _ (fun hm => hs₁ i _ (hb14 φ₁ hm)) _
        (fun hm => hs₂ j _ (hb14 φ₂ hm)) e
      exact hs₁ i _ ⟨v, mem_closedBall_zero_iff.2 hv.2.le, hv'.symm⟩
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, comp_apply] at e
    · obtain ⟨rfl, hk⟩ := hg₁.core_eq_imp _ _ s u
        (h.injOn₁ (fun hm => hs₁ _ _ (hb14 φ₁ hm)) (fun hm => hs₁ _ _ (hb14 φ₁ hm)) e)
      exact ⟨rfl, hk⟩
    · exact absurd e (cross _ _ s u)
    · exact absurd e.symm (cross _ _ u s)
    · obtain ⟨rfl, hk⟩ := hg₂.core_eq_imp _ _ s u
        (h.injOn₂ (fun hm => hs₂ _ _ (hb14 φ₂ hm)) (fun hm => hs₂ _ _ (hb14 φ₂ hm)) e)
      exact ⟨rfl, hk⟩
  · rintro i a ⟨q, hq, e⟩
    obtain ⟨hq₁, hq₂⟩ := hpre q hq
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left, comp_apply] at e
      rcases hcase q with hout | ⟨w, hw, rfl⟩
      · rw [hψ₁ q hout] at e
        exact hg₁.core_notMem i a ⟨q, hq₁, h.injOn₁ (notMem_ball_of_chart hg₁ hk₁ hout hq₁)
          (fun hm => hs₁ i _ (hb14 φ₁ hm)) e⟩
      · rw [hψ₂ w (hsub hw)] at e
        obtain ⟨v, hv, hv', -⟩ := hmeet _ (fun hm => hs₁ i _ (hb14 φ₁ hm)) _
          (notMem_ball_of_turnChart hg₂ hk₂ (mem_ball_zero_iff.1 (hsub hw)) hq₂) e.symm
        exact hs₁ i _ ⟨v, mem_closedBall_zero_iff.2 hv.2.le, hv'.symm⟩
    | right j =>
      simp only [Fin.append_right, comp_apply] at e
      rcases hcase q with hout | ⟨w, hw, rfl⟩
      · rw [hψ₁ q hout] at e
        obtain ⟨v, hv, -, hv'⟩ := hmeet _ (notMem_ball_of_chart hg₁ hk₁ hout hq₁) _
          (fun hm => hs₂ j _ (hb14 φ₂ hm)) e
        exact hs₂ j _ ⟨_, mem_closedBall_zero_iff.2 (sphereTurn_mem_collarShell hv).2.le, hv'.symm⟩
      · rw [hψ₂ w (hsub hw)] at e
        exact hg₂.core_notMem j a ⟨_, hq₂, h.injOn₂
          (notMem_ball_of_turnChart hg₂ hk₂ (mem_ball_zero_iff.1 (hsub hw)) hq₂)
          (fun hm => hs₂ j _ (hb14 φ₂ hm)) e⟩
  · intro y
    rcases h.cover.ge (mem_univ y) with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rcases hg₁.cover p with ⟨q, hq, rfl⟩ | ⟨i, a, rfl⟩
      · have hout : q ∉ toSphereThree '' closedBall (0 : E3) 1 := fun ⟨w, hw, e⟩ => hp
          ⟨w, hw, by rw [← (hk₁ w (closedBall_subset_closedBall (by norm_num) hw)).2, e]⟩
        refine .inl ⟨q, ?_, hψ₁ q hout⟩
        rw [hL]
        exact fun hm => hm.elim hq fun ⟨w, hw, e⟩ => by
          obtain ⟨j, b, rfl⟩ := mem_iUnion.1 hw
          exact hout ⟨_, ball_subset_closedBall (hcirc₂ j b), e⟩
      · exact .inr ⟨Fin.castAdd _ i, a, by simp⟩
    · rcases hg₂.cover p with ⟨q, hq, rfl⟩ | ⟨j, a, rfl⟩
      · have hqN : q ≠ SphereThree.northPole := fun e => hp ⟨0, mem_closedBall_self zero_le_one,
          (hk₂ 0 (mem_closedBall_self (by norm_num))).2.symm.trans
            (congrArg ψ₂ (turnChart_zero.trans e.symm))⟩
        obtain ⟨w, rfl⟩ : ∃ w, q = toSphereThree w :=
          ⟨_, (toSphereThree_ofSphereThree hqN).symm⟩
        have hw : w ∈ ball (0 : E3) 4 := by
          refine mem_ball_zero_iff.2 (not_le.1 fun h4 => hp ?_)
          obtain ⟨e, hm⟩ := toSphereThree_eq_turnChart (w := w) (by linarith)
          refine ⟨sphereTurn w, mem_closedBall_zero_iff.2 ?_, by rw [← (hk₂ _ hm).2, ← e]⟩
          rw [norm_sphereTurn]
          exact div_le_one_of_le₀ h4 (norm_nonneg _)
        refine .inl ⟨_, ?_, hψ₂ w hw⟩
        rw [hL]
        exact fun hm => hm.elim (hin (mem_ball_zero_iff.1 hw).le) hq
      · exact .inr ⟨Fin.natAdd _ j, a, by simp⟩

end ColouredTriple

end Canon

end

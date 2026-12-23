/-
A manifold with loops glued to itself along a small pair of discs.
-/
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.TopologicalGluing
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SublinkGluing
import Canon.Trisection.Proofs.ChainMail.Sum.SplitValue
import Canon.Trisection.Proofs.ChainMail.Sum.Transfer

/-!
# Gluing a manifold with loops to itself along a pair of discs

A surgery link with loops beside it leaves a small ball free.  An unknot framed zero there, added
to the link, glues two discs in the ball together, and it multiplies the value by the dimension.

## Main definitions

* `HandleCalculus.selfPair`: one piece and one pair of discs in it.

## Main results

* `HandleCalculus.IsPairPresentation.exists_selfPair`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter Metric
open scoped Manifold ContDiff Topology
open Canon (SimpleClass SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree
  sphericalDim SphereGluingData IsTopologicallyOrientationPreserving standardOrientation
  IsTopologicallyOrientationPreservingAt PreservesOrientationAt)
open Canon.Smoothing (regularSet)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- One piece with one pair of discs to be glued. -/
def selfPair (Y : ClosedOrientedManifold 3) (d : Bool → E3 → Y.carrier)
    (hd : ∀ b, Topology.IsOpenEmbedding (d b))
    (ht : IsTopologicallyOrientationPreserving (standardOrientation 3) Y.orientation (d true))
    (hf : IsTopologicallyOrientationPreserving (standardOrientation 3) (-Y.orientation) (d false))
    (hdj : Disjoint (d true '' closedBall 0 1) (d false '' closedBall 0 1)) :
    SphereGluingData Unit Unit where
  part _ := Y
  piece _ _ := ()
  disc _ b := d b
  isOpenEmbedding _ b := hd b
  orientation_true _ := ht
  orientation_false _ := hf
  disjoint u v huv := (disjoint_image_iff
    (sigma_mk_injective (β := fun _ : Unit => Y.carrier) (i := ()))).2 <| by
      obtain ⟨⟨⟩, a⟩ := u
      obtain ⟨⟨⟩, b⟩ := v
      cases a <;> cases b
      · exact absurd rfl huv
      · exact hdj.symm
      · exact hdj
      · exact absurd rfl huv


universe w v u

/-- The sphere has an oriented disc in any ball of space, its unit ball about the centre. -/
private theorem exists_ballDisc {ρ : ℝ} (hρ : 0 < ρ) (c : E3) :
    ∃ j : E3 → SphereThree, Topology.IsOpenEmbedding j ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3)
        (Canon.ManifoldOrientation.sphere 3) j ∧
      (∀ v, ∃ x ∈ ball c ρ, toSphereThree x = j v) ∧
      ∃ r, 0 < r ∧ toSphereThree '' closedBall c r ⊆ j '' ball 0 1 := by
  set b := OpenPartialHomeomorph.univBall (0 : E3) ρ
  have hb : Topology.IsOpenEmbedding b :=
    b.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hj : Topology.IsOpenEmbedding fun v => toSphereThree (c + b v) :=
    Canon.isOpenEmbedding_toSphereThree.comp ((Homeomorph.addLeft c).isOpenEmbedding.comp hb)
  refine ⟨_, hj, ?_, fun v => ⟨_, ?_, rfl⟩, ?_⟩
  · have hbd : ∀ v, MDifferentiableAt (𝓡 3) (𝓡 3) b v := fun v =>
      (Canon.isLocalDiffeomorphAt_univBall hρ v).mdifferentiableAt (by simp)
    have hc : ∀ x : E3, MDifferentiableAt (𝓡 3) (𝓡 3) (fun x : E3 => c + x) x := fun x =>
      ((differentiableAt_id).const_add c).mdifferentiableAt
    refine Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
      (fun v => ((Canon.contMDiff_toSphereThree _).mdifferentiableAt (by simp)).comp v
        ((hc _).comp v (hbd v))) fun v => ?_
    refine PreservesOrientationAt.comp (g := toSphereThree) (f := fun v => c + b v)
      (Canon.preservesOrientationAt_toSphereThree _) ?_
      ((Canon.contMDiff_toSphereThree _).mdifferentiableAt (by simp)) ((hc _).comp v (hbd v))
    refine PreservesOrientationAt.comp (g := fun x => c + x) ?_
      (Canon.isOrientationPreserving_univBall hρ v) (hc _) (hbd v)
    refine (Canon.preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [show Canon.differential (𝓡 3) (𝓡 3) (fun x : E3 => c + x) (b v) =
      ContinuousLinearMap.id ℝ E3 from
        mfderiv_eq_fderiv.trans ((hasFDerivAt_id _).const_add c).fderiv]
    simp
  · have h := b.map_source (x := v) (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
    rw [OpenPartialHomeomorph.univBall_target _ hρ, mem_ball_zero_iff] at h
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left]
  · have hn : ((fun v => toSphereThree (c + b v)) '' ball 0 1) ∈ 𝓝 (toSphereThree c) :=
      (hj.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self one_pos, by
        simp only [b, OpenPartialHomeomorph.univBall_apply_zero, add_zero]⟩
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
      (Canon.isOpenEmbedding_toSphereThree.continuous.continuousAt.preimage_mem_nhds hn)
    exact ⟨r, hr, image_subset_iff.2 hsub⟩

/-- A link in the ball of radius two, shrunk and moved, has tubes in a given ball. -/
private theorem exists_tubes_moved (A : SpatialFramedLink) (hA : ∀ i t, ‖A.curve i t‖ < 2)
    {r : ℝ} (hr : 0 < r) (c : E3) :
    ∃ τ : Fin (A.moved hr.ne' c).numComponents → ℝ × ℂ → E3,
      (A.moved hr.ne' c).toLink.HasTubeFramings τ (A.moved hr.ne' c).framingNumber ∧
        ∀ l q, τ l q ∈ closedBall c (2 * r) := by
  obtain ⟨τ₁, hτ₁⟩ := A.exists_hasTubeFramings
  choose ε hε hεC using fun i => hτ₁.1.exists_thin i (isClosed_compl_iff.2
    (isOpen_ball (x := (0 : E3)) (ε := 2))) fun t hm => hm (mem_ball_zero_iff.2 (hA i t))
  refine ⟨_, SpatialFramedLink.hasTubeFramings_moved (hτ₁.shrink hε) hr c, fun l q => ?_⟩
  have h2 := mem_ball_zero_iff.1 (not_not.1 (hεC l q.1 _ (Canon.norm_squeeze_lt (hε l) q.2)))
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  nlinarith

/-- Shrinking and moving keeps framing number zero and what is presented. -/
private theorem isSurgeryPresentation_moved (A : SpatialFramedLink)
    (hA : ∀ i, A.framingNumber i = 0) {M : ClosedOrientedManifold 3}
    (h : A.IsSurgeryPresentation M.orientation) {r : ℝ} (hr : 0 < r) (c : E3) :
    (∀ l, (A.moved hr.ne' c).framingNumber l = 0) ∧
      (A.moved hr.ne' c).IsSurgeryPresentation M.orientation :=
  ⟨fun l => (SpatialFramedLink.framingNumber_moved A hr c l).trans (hA l),
    h.of_isIsotopicUnoriented (isIsotopic_moved_of_pos A hr c).symm.isIsotopicUnoriented⟩

/-- In any ball of space there is an unknot with framing zero and tubes, bounding a disc there,
surgery on which gives the product of circle and sphere. -/
private theorem exists_smallUnknot {r : ℝ} (hr : 0 < r) (c : E3) :
    ∃ (U : SpatialFramedLink) (τ : Fin U.numComponents → ℝ × ℂ → E3) (d : ℂ → E3),
      U.numComponents = 1 ∧ (∀ l, U.framingNumber l = 0) ∧
      U.toLink.HasTubeFramings τ U.framingNumber ∧
      U.IsSurgeryPresentation Canon.CircleSurgery.circleTimesSphereManifold.orientation ∧
      (∀ l q, τ l q ∈ closedBall c r) ∧ ContDiff ℝ ∞ d ∧
      (∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) ∧ InjOn d (closedBall 0 1) ∧
      (∀ l, range (U.curve l) = d '' sphere 0 1) ∧ ∀ z, ‖z‖ ≤ 1 → d z ∈ closedBall c r := by
  have hr₀ : 0 < r / 2 := half_pos hr
  obtain ⟨d, hd, himm, hinj, hrim, hnorm⟩ := exists_flatDisc_moved hr₀ c
  obtain ⟨τ, hτ, hτr⟩ := exists_tubes_moved Canon.CircleFraming.flatUnknot (fun i t => by
    refine (congrArg norm (congrFun (Canon.CircleFraming.curve_unlink_one i) t)).trans_lt ?_
    simp [Canon.HopfPair.horizontalCircle, EuclideanSpace.norm_eq, Fin.sum_univ_three]) hr₀ c
  obtain ⟨hf, hflat⟩ := isSurgeryPresentation_moved
    (M := Canon.CircleSurgery.circleTimesSphereManifold)
    Canon.CircleFraming.flatUnknot Canon.CircleFraming.framingNumber_flatUnknot
    ⟨_, SpatialFramedLink.isIsotopicUnoriented_refl _, by
      rw [show Canon.CircleFraming.flatUnknot.framingNumber = fun _ => 0 from
        funext Canon.CircleFraming.framingNumber_flatUnknot]
      exact Canon.CircleSurgery.isIntegralSurgery_unlink_one_zero⟩ hr₀ c
  exact ⟨_, τ, d, rfl, hf, hτ, hflat,
    fun l q => closedBall_subset_closedBall (by linarith) (hτr l q), hd, himm, hinj, hrim,
    fun w hw => mem_closedBall.2 (dist_eq_norm (d w) c ▸ (hnorm w hw).trans (by linarith))⟩

/-- Discs that lie in the image of the unit ball under a disc are images of discs in the ball,
up to a change off the closed unit ball, and go to discs of the same orientations wherever that
disc goes. -/
private theorem exists_discs_of_mem {S Y : ClosedOrientedManifold 3} {d₀ : Bool → E3 → S.carrier}
    (hd₀ : ∀ β, Topology.IsOpenEmbedding (d₀ β))
    (ht₀ : IsTopologicallyOrientationPreserving (standardOrientation 3) S.orientation (d₀ true))
    (hf₀ : IsTopologicallyOrientationPreserving (standardOrientation 3) (-S.orientation)
      (d₀ false))
    (hdj₀ : Disjoint (d₀ true '' closedBall 0 1) (d₀ false '' closedBall 0 1))
    {i : E3 → S.carrier} (hi : Topology.IsOpenEmbedding i)
    (hio : IsTopologicallyOrientationPreserving (standardOrientation 3) S.orientation i)
    (hmem : ∀ β, ∀ v ∈ closedBall (0 : E3) 1, d₀ β v ∈ i '' ball 0 1)
    {b : E3 → Y.carrier} (hb : Topology.IsOpenEmbedding b)
    (hbo : IsTopologicallyOrientationPreserving (standardOrientation 3) Y.orientation b) :
    ∃ p : Bool → E3 → E3, (∀ β v, p β v ∈ ball 0 1) ∧
      (∀ β v, ‖v‖ ≤ 1 → i (p β v) = d₀ β v) ∧ (∀ β, Topology.IsOpenEmbedding (b ∘ p β)) ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3) Y.orientation (b ∘ p true) ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3) (-Y.orientation)
        (b ∘ p false) ∧
      Disjoint ((b ∘ p true) '' closedBall 0 1) ((b ∘ p false) '' closedBall 0 1) := by
  choose θ hθ hθfix hθo hθi using fun β => exists_squeeze_into
    ((hi.isOpenMap _ isOpen_ball).preimage (hd₀ β).continuous) (hmem β)
  have hpre : ∀ β v, ∃ x ∈ ball (0 : E3) 1, i x = d₀ β (θ β v) := fun β v => hθi β v
  choose p hp hpe using hpre
  have hpfix : ∀ β v, ‖v‖ ≤ 1 → i (p β v) = d₀ β v := fun β v hv => by
    rw [hpe, hθfix β v hv]
  have hpo : ∀ β, Topology.IsOpenEmbedding (p β) ∧ ∀ {o : Canon.ManifoldOrientation (𝓡 3) E3}
      {o' : Canon.ManifoldOrientation (𝓡 3) S.carrier},
      IsTopologicallyOrientationPreserving o o' i →
      IsTopologicallyOrientationPreserving (standardOrientation 3) o' (d₀ β) →
      IsTopologicallyOrientationPreserving (standardOrientation 3) o (p β) := fun β => by
    have he : Topology.IsOpenEmbedding (i ∘ p β) := by
      rw [show i ∘ p β = d₀ β ∘ θ β from funext (hpe β)]
      exact (hd₀ β).comp (hθ β)
    have hpe' := Topology.IsOpenEmbedding.of_comp _ hi he
    refine ⟨hpe', fun {o o'} ho hd => Canon.isTopologicallyOrientationPreserving_iff_forall_at.2
      ⟨hpe'.continuous, fun v => ?_⟩⟩
    have h1 : IsTopologicallyOrientationPreservingAt (standardOrientation 3) o' (i ∘ p β) v := by
      rw [show i ∘ p β = d₀ β ∘ θ β from funext (hpe β)]
      exact (Canon.isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
        (hθ β).continuous.continuousOn (hθ β).injective.injOn isOpen_univ (mem_univ _)
        (hd₀ β).continuous.continuousOn (hd₀ β).injective.injOn ((hθo β).at v)).2 (hd.at _)
    rcases Canon.isTopologicallyOrientationPreserving_or_neg o hpe' with hp' | hp'
    · exact hp'.at v
    · exfalso
      have h2 := (Canon.isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
        hpe'.continuous.continuousOn hpe'.injective.injOn isOpen_univ (mem_univ _)
        hi.continuous.continuousOn hi.injective.injOn (hp'.at v)).2 (ho.at _)
      exact h1.not_neg_left (hi.continuous.comp hpe'.continuous).continuousAt h2
  have hd : ∀ β, Topology.IsOpenEmbedding (b ∘ p β) := fun β => hb.comp (hpo β).1
  have hdo : ∀ β {o : Canon.ManifoldOrientation (𝓡 3) E3}
      {o' : Canon.ManifoldOrientation (𝓡 3) Y.carrier},
      IsTopologicallyOrientationPreserving (standardOrientation 3) o (p β) →
      IsTopologicallyOrientationPreserving o o' b →
      IsTopologicallyOrientationPreserving (standardOrientation 3) o' (b ∘ p β) :=
    fun β {o o'} h1 h2 => Canon.isTopologicallyOrientationPreserving_iff_forall_at.2
      ⟨(hd β).continuous, fun v => (Canon.isTopologicallyOrientationPreservingAt_comp_iff
        isOpen_univ (mem_univ v) (hpo β).1.continuous.continuousOn (hpo β).1.injective.injOn
        isOpen_univ (mem_univ _) hb.continuous.continuousOn hb.injective.injOn (h1.at v)).2
          (h2.at _)⟩
  refine ⟨p, hp, hpfix, hd, hdo true ((hpo true).2 hio ht₀) hbo,
    hdo false (o := -standardOrientation 3) ((hpo false).2
      (Canon.isTopologicallyOrientationPreserving_iff_forall_at.2
        ⟨hi.continuous, fun v => (hio.at v).neg⟩) hf₀)
      (Canon.isTopologicallyOrientationPreserving_iff_forall_at.2
        ⟨hb.continuous, fun v => (hbo.at v).neg⟩), disjoint_left.2 ?_⟩
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
  refine disjoint_left.1 hdj₀ (mem_image_of_mem _ hv) ⟨w, hw, ?_⟩
  rw [← hpfix false w (mem_closedBall_zero_iff.1 hw), ← hpfix true v (mem_closedBall_zero_iff.1 hv),
    hb.injective e]

open Classical in
/-- Two maps, one off a ball in a manifold and one of a manifold glued from two discs in a ball,
that agree on the rim combine into a gluing map. -/
private theorem exists_isGluedBy_of_ball {Y P N : ClosedOrientedManifold 3}
    {D₀ : SphereGluingData Unit Unit} {H : ∀ a, (D₀.part a).carrier → P.carrier}
    (hH : D₀.IsGluedBy (fun _ : Unit => P) (fun _ => ()) H) {i : E3 → (D₀.part ()).carrier}
    (hi : Topology.IsOpenEmbedding i)
    (hio : IsTopologicallyOrientationPreserving (standardOrientation 3) (D₀.part ()).orientation i)
    {b : E3 → Y.carrier} (hb : Topology.IsOpenEmbedding b)
    (hbo : IsTopologicallyOrientationPreserving (standardOrientation 3) Y.orientation b)
    {d : Bool → E3 → Y.carrier} {p : Bool → E3 → E3} (hdp : ∀ β, d β = b ∘ p β)
    (hp : ∀ β v, p β v ∈ ball 0 1) (hpfix : ∀ β v, ‖v‖ ≤ 1 → i (p β v) = D₀.disc () β v)
    {hd : ∀ β, Topology.IsOpenEmbedding (d β)}
    {ht : IsTopologicallyOrientationPreserving (standardOrientation 3) Y.orientation (d true)}
    {hf : IsTopologicallyOrientationPreserving (standardOrientation 3) (-Y.orientation) (d false)}
    {hdj : Disjoint (d true '' closedBall 0 1) (d false '' closedBall 0 1)}
    {φA : Y.carrier → N.carrier} {UA : Set Y.carrier} (hUA : IsOpen UA) (hφAi : InjOn φA UA)
    (hφAs : ∀ x ∈ UA,
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ φA x ∧ PreservesOrientationAt Y.orientation N.orientation φA x)
    (hA : ∀ x ∉ b '' ball 0 1, x ∈ UA)
    {φB : P.carrier → N.carrier} {UB : Set P.carrier} (hUB : IsOpen UB) (hφBi : InjOn φB UB)
    (hφBs : ∀ x ∈ UB,
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ φB x ∧ PreservesOrientationAt P.orientation N.orientation φB x)
    (hB : ∀ v, (⟨(), i v⟩ : D₀.Parts) ∈ D₀.exterior → H () (i v) ∈ UB)
    (hrim : ∀ v, 1 ≤ ‖v‖ → φA (b v) = φB (H () (i v)))
    (hcross : ∀ v x, ‖v‖ < 1 → (⟨(), i v⟩ : D₀.Parts) ∈ D₀.exterior → x ∉ b '' ball 0 1 →
      φA x ≠ φB (H () (i v)))
    (hsurj : ∀ y, (∃ x ∉ b '' ball 0 1, φA x = y) ∨
      ∃ v, (⟨(), i v⟩ : D₀.Parts) ∈ D₀.exterior ∧ φB (H () (i v)) = y) :
    ∃ f : Y.carrier → N.carrier, (∀ x ∉ b '' closedBall 0 1, f x = φA x) ∧
      (selfPair Y d hd ht hf hdj).IsGluedBy (fun _ : Unit => N) (fun _ => ())
        (fun _ => f) := by
  obtain rfl : d = fun β => b ∘ p β := funext hdp
  set D := selfPair Y _ hd ht hf hdj
  set B := b '' closedBall 0 1
  have hBc : IsClosed B := ((isCompact_closedBall _ _).image hb.continuous).isClosed
  set f : Y.carrier → N.carrier := fun x => if h : ∃ v ∈ closedBall (0 : E3) 1, b v = x then
    φB (H () (i h.choose)) else φA x
  have hfA : ∀ x ∉ B, f x = φA x := fun x hx => dif_neg hx
  have hfb : ∀ v, f (b v) = φB (H () (i v)) := fun v => by
    by_cases hv : v ∈ closedBall (0 : E3) 1
    · have hex : ∃ w ∈ closedBall (0 : E3) 1, b w = b v := ⟨v, hv, rfl⟩
      rw [show f (b v) = φB (H () (i hex.choose)) from dif_pos hex,
        hb.injective hex.choose_spec.2]
    · rw [hfA _ fun ⟨w, hw, e⟩ => hv (hb.injective e ▸ hw)]
      rw [mem_closedBall_zero_iff, not_le] at hv
      exact hrim v hv.le
  have hout : ∀ x, x ∉ b '' ball 0 1 → f x = φA x := fun x hx => by
    by_cases hxB : x ∈ B
    · obtain ⟨w, hw, rfl⟩ := hxB
      rw [hfb]
      exact (hrim w (not_lt.1 fun h => hx ⟨w, mem_ball_zero_iff.2 h, rfl⟩)).symm
    · exact hfA x hxB
  have hext : ∀ x, (⟨(), x⟩ : D.Parts) ∈ D.exterior ↔ ∀ β v, ‖v‖ < 1 → x ≠ b (p β v) := fun x =>
    SphereGluingData.mem_exterior_iff.trans
      ⟨fun h β v hv e => h () β v hv (congrArg (Sigma.mk ()) e),
        fun h s β v hv e => h β v hv (eq_of_heq (Sigma.mk.inj e).2)⟩
  have hextb : ∀ v, (⟨(), b v⟩ : D.Parts) ∈ D.exterior ↔ (⟨(), i v⟩ : D₀.Parts) ∈ D₀.exterior :=
    fun v => ((hext _).trans ⟨fun h => SphereGluingData.mem_exterior_iff.2 fun s β w hw e =>
      h β w hw (congrArg b (hi.injective
        ((eq_of_heq (Sigma.mk.inj e).2).trans (hpfix β w hw.le).symm))),
      fun h β w hw e => SphereGluingData.mem_exterior_iff.1 h () β w hw (congrArg (Sigma.mk ())
        (by rw [hb.injective e, hpfix β w hw.le]))⟩)
  have hcf : ContinuousOn f {x | (⟨(), x⟩ : D.Parts) ∈ D.exterior} := by
    intro x hx
    by_cases hxB : x ∈ B
    · obtain ⟨v, -, rfl⟩ := hxB
      set bi := (hb.toOpenPartialHomeomorph b).symm
      have hbiv : bi (b v) = v := hb.toOpenPartialHomeomorph_left_inv b
      have hHc : ContinuousWithinAt (fun u => H () (i u))
          {u | (⟨(), b u⟩ : D.Parts) ∈ D.exterior} v :=
        (IsGluedBy.continuousOn_parts hH _ ((hextb v).1 hx)).comp
          (f := fun u => (⟨(), i u⟩ : D₀.Parts))
          ((continuous_sigmaMk (σ := fun a => (D₀.part a).carrier) (i := ())).comp
            hi.continuous).continuousWithinAt fun u hu => (hextb u).1 hu
      have hG : ContinuousWithinAt (fun u => φB (H () (i u)))
          {u | (⟨(), b u⟩ : D.Parts) ∈ D.exterior} v :=
        (hφBs _ (hB v ((hextb v).1 hx))).1.continuousAt.comp_continuousWithinAt
          (f := fun u => H () (i u)) hHc
      have hbic : ContinuousWithinAt bi ({x | (⟨(), x⟩ : D.Parts) ∈ D.exterior} ∩ range b) (b v) :=
        (bi.continuousAt (show b v ∈ bi.source from by simp [bi])).continuousWithinAt
      refine (continuousWithinAt_inter (hb.isOpen_range.mem_nhds (mem_range_self v))).1 ?_
      refine ((hbiv.symm ▸ hG).comp hbic ?_).congr (fun y hy => ?_) ?_
      · rintro _ ⟨hy, u, rfl⟩
        show (⟨(), b (bi (b u))⟩ : D.Parts) ∈ D.exterior
        rwa [show bi (b u) = u from hb.toOpenPartialHomeomorph_left_inv b]
      · obtain ⟨u, rfl⟩ := hy.2
        rw [Function.comp_apply, show bi (b u) = u from hb.toOpenPartialHomeomorph_left_inv b, hfb]
      · rw [Function.comp_apply, hbiv, hfb]
    · exact ((hφAs x (hA x fun h => hxB (image_mono ball_subset_closedBall h))).1.continuousAt
        |>.congr (Filter.EventuallyEq.symm
          (eventually_of_mem (hBc.isOpen_compl.mem_nhds hxB) hfA))).continuousWithinAt
  have heq : ∀ x, (⟨(), x⟩ : D.Parts) ∈ D.exterior → ∀ y, (⟨(), y⟩ : D.Parts) ∈ D.exterior →
      (D.gluingMap (fun _ : Unit => N) (fun _ => ()) (fun _ => f) ⟨(), x⟩ =
          D.gluingMap (fun _ : Unit => N) (fun _ => ()) (fun _ => f) ⟨(), y⟩ ↔
        (⟨(), x⟩ : D.Parts) = ⟨(), y⟩ ∨ ∃ s b, ∃ v ∈ sphere (0 : E3) 1,
          (⟨(), x⟩ : D.Parts) = D.discIn s b v ∧ (⟨(), y⟩ : D.Parts) = D.discIn s (!b) v) := by
    intro x hx y hy
    have hHd : ∀ β v, ‖v‖ ≤ 1 → H () (i (p β v)) = H () (D₀.disc () β v) :=
      fun β v hv => by rw [hpfix β v hv]
    constructor
    · intro e'
      have e'' : f x = f y := congrArg Sigma.snd e'
      by_cases hxb : x ∈ b '' ball 0 1 <;> by_cases hyb : y ∈ b '' ball 0 1
      · obtain ⟨v, -, rfl⟩ := hxb
        obtain ⟨w, -, rfl⟩ := hyb
        rw [hfb, hfb] at e''
        rcases (hH.eq_iff _ ((hextb v).1 hx) _ ((hextb w).1 hy)).1
          (congrArg (Sigma.mk (β := fun _ : Unit => P.carrier) ())
            (hφBi (hB v ((hextb v).1 hx)) (hB w ((hextb w).1 hy)) e'')) with
          h | ⟨⟨⟩, β, u, hu, h₁, h₂⟩
        · exact .inl (congrArg (Sigma.mk ()) (congrArg b
            (hi.injective (eq_of_heq (Sigma.mk.inj h).2))))
        · have hu' := (mem_sphere_zero_iff_norm.1 hu).le
          refine .inr ⟨(), β, u, hu, congrArg (Sigma.mk ()) (congrArg b ?_),
            congrArg (Sigma.mk ()) (congrArg b ?_)⟩
          · exact hi.injective
              ((eq_of_heq (Sigma.mk.inj h₁).2).trans (hpfix β u hu').symm)
          · exact hi.injective
              ((eq_of_heq (Sigma.mk.inj h₂).2).trans (hpfix (!β) u hu').symm)
      · obtain ⟨v, hv, rfl⟩ := hxb
        exact (hcross v y (mem_ball_zero_iff.1 hv) ((hextb v).1 hx) hyb
          (((hout y hyb).symm.trans e''.symm).trans (hfb v))).elim
      · obtain ⟨v, hv, rfl⟩ := hyb
        exact (hcross v x (mem_ball_zero_iff.1 hv) ((hextb v).1 hy) hxb
          (((hout x hxb).symm.trans e'').trans (hfb v))).elim
      · rw [hout x hxb, hout y hyb] at e''
        exact .inl (congrArg (Sigma.mk ()) (hφAi (hA x hxb) (hA y hyb) e''))
    · rintro (h | ⟨⟨⟩, β, v, hv, h₁, h₂⟩)
      · rw [h]
      · have hv' := (mem_sphere_zero_iff_norm.1 hv).le
        refine congrArg (Sigma.mk ()) ?_
        show f x = f y
        rw [show x = b (p β v) from eq_of_heq (Sigma.mk.inj h₁).2,
          show y = b (p (!β) v) from eq_of_heq (Sigma.mk.inj h₂).2, hfb, hfb, hHd β v hv',
          hHd (!β) v hv']
        refine congrArg φB (congrArg Sigma.snd ((hH.eq_iff (D₀.discIn () β v) ?_
          (D₀.discIn () (!β) v) ?_).2 (.inr ⟨(), β, v, hv, rfl, rfl⟩)))
        all_goals refine SphereGluingData.mem_exterior_iff.2 fun s β' w hw e₁ => ?_
        all_goals obtain ⟨-, -, rfl⟩ := SphereGluingData.eq_of_discIn_eq hv' hw.le e₁
        all_goals exact hw.ne (mem_sphere_zero_iff_norm.1 hv)
  have hfi : InjOn f (D.interior () : Set (D.part ()).carrier) := fun x hx y hy e' => by
    rcases (heq x (SphereGluingData.mk_mem_exterior_of_mem_interior hx) y
      (SphereGluingData.mk_mem_exterior_of_mem_interior hy)).1
        (congrArg (Sigma.mk (β := fun _ : Unit => N.carrier) ()) e') with h | ⟨s, β, v, hv, h, -⟩
    · exact eq_of_heq (Sigma.mk.inj h).2
    · exact absurd hx (SphereGluingData.notMem_interior_of_eq_discIn
        (mem_sphere_zero_iff_norm.1 hv).le h)
  have hfc : ContinuousOn f (D.interior () : Set (D.part ()).carrier) :=
    hcf.mono fun x hx => SphereGluingData.mk_mem_exterior_of_mem_interior hx
  refine ⟨f, hfA, ⟨?_, ?_, ?_, ?_⟩⟩
  · have hsnd : Continuous (Sigma.snd : (Σ _ : Unit, Y.carrier) → Y.carrier) :=
      continuous_sigma fun _ => continuous_id
    exact (continuous_sigmaMk (σ := fun _ : Unit => N.carrier) (i := ())).comp_continuousOn
      (hcf.comp hsnd.continuousOn (s := D.exterior) fun ⟨⟨⟩, _⟩ hx => hx)
  · rintro ⟨⟨⟩, y⟩ -
    rcases hsurj y with ⟨x, hx, rfl⟩ | ⟨v, hv, rfl⟩
    · exact ⟨⟨(), x⟩, (hext x).2 fun β v _ e => hx (e ▸ mem_image_of_mem b (hp β v)),
        congrArg (Sigma.mk ()) (hout x hx)⟩
    · exact ⟨⟨(), b v⟩, (hextb v).2 hv, congrArg (Sigma.mk ()) (hfb v)⟩
  · rintro ⟨⟨⟩, x⟩ hx ⟨⟨⟩, y⟩ hy
    exact heq x hx y hy
  · -- orientations
    rintro ⟨⟩
    refine Canon.isTopologicallyOrientationPreserving_iff_forall_at.2 ⟨?_, fun x => ?_⟩
    · exact continuousOn_iff_continuous_domRestrict.1 hfc
    refine (Canon.isTopologicallyOrientationPreservingAt_restrict_iff (n := 3)
      (M := (D.part ()).carrier) (f := f) x).2 ?_
    obtain ⟨x, hx⟩ := x
    change Y.carrier at x
    by_cases hxB : x ∈ B
    · obtain ⟨v, -, rfl⟩ := hxB
      have hve : (⟨(), b v⟩ : D.Parts) ∈ D.exterior :=
        SphereGluingData.mk_mem_exterior_of_mem_interior hx
      have hint : i v ∈ D₀.interior () := fun hm => by
        obtain ⟨s, hs⟩ := mem_iUnion.1 hm
        obtain ⟨β, u, hu, e'⟩ := mem_iUnion.1 hs
        refine hx (mem_iUnion.2 ⟨(), mem_iUnion.2 ⟨β, u, hu, congrArg (Sigma.mk ()) ?_⟩⟩)
        exact congrArg b (hi.injective
          ((hpfix β u (mem_closedBall_zero_iff.1 hu)).trans (eq_of_heq (Sigma.mk.inj e').2)))
      set G := fun u => φB (H () (i u))
      have hfG : f ∘ b = G := funext hfb
      obtain ⟨O, hOo, hvO, hOsub⟩ : ∃ O : Set E3, IsOpen O ∧ v ∈ O ∧ ∀ u ∈ O,
          i u ∈ D₀.interior () ∧ H () (i u) ∈ UB := by
        refine ⟨{u | i u ∈ D₀.interior () ∧ H () (i u) ∈ UB}, ?_,
          ⟨hint, hB v ((hextb v).1 hve)⟩, fun u hu => hu⟩
        exact ((hH.continuousOn_interior ()).comp hi.continuous.continuousOn
          fun u (hu : u ∈ i ⁻¹' _) => hu).isOpen_inter_preimage
            ((D₀.interior ()).isOpen.preimage hi.continuous) hUB
      have hmaps : MapsTo (i) O (D₀.interior ()) := fun u hu => (hOsub u hu).1
      have hHo : IsTopologicallyOrientationPreservingAt (standardOrientation 3) P.orientation
          (H () ∘ i) v :=
        (Canon.isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
          hi.continuous.continuousOn hi.injective.injOn (D₀.interior ()).isOpen hint
          (hH.continuousOn_interior ()) (hH.injOn_interior ()) (hio.at v)).2
            (hH.at_interior hint)
      have hGo : IsTopologicallyOrientationPreservingAt (standardOrientation 3) N.orientation
          G v :=
        (Canon.isTopologicallyOrientationPreservingAt_comp_iff hOo hvO
          ((hH.continuousOn_interior ()).comp hi.continuous.continuousOn hmaps)
          ((hH.injOn_interior ()).comp hi.injective.injOn hmaps) hUB (hB v ((hextb v).1 hve))
          (fun y hy => (hφBs y hy).1.continuousAt.continuousWithinAt) hφBi hHo).2
          (Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation hUB
            (hB v ((hextb v).1 hve))
            (fun y hy => (hφBs y hy).1.continuousAt.continuousWithinAt) hφBi
            ((hφBs _ (hB v ((hextb v).1 hve))).1.mdifferentiableAt (by simp))
            (hφBs _ (hB v ((hextb v).1 hve))).2)
      rw [← hfG] at hGo
      exact (Canon.isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
        hb.continuous.continuousOn hb.injective.injOn (D.interior ()).isOpen hx
        hfc hfi (hbo.at v)).1 hGo
    · have hxU : x ∈ UA := hA _ fun h => hxB (image_mono ball_subset_closedBall h)
      exact (Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation
        hUA hxU (fun y hy => (hφAs y hy).1.continuousAt.continuousWithinAt) hφAi
        ((hφAs _ hxU).1.mdifferentiableAt (by simp)) (hφAs _ hxU).2).congr
          (Filter.EventuallyEq.symm (eventually_of_mem (hBc.isOpen_compl.mem_nhds hxB) hfA))
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.HasScalarEnd_o k (𝟙_ C)]
  [Fintype (SimpleClass C)] [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]
  {Y : ClosedOrientedManifold 3} {m : ℕ} {T : Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier}
  {F K : SpatialFramedLink} {e : Fin m ≃ Fin K.numComponents}

open Classical in
/-- **A small pair of discs.**  Off the loops of a presented manifold there is a pair of discs,
and a gluing of the manifold to itself along them, regular at the loops, after which the loops
are presented with one more 1-handle and their number is multiplied by the dimension. -/
theorem IsPairPresentation.exists_selfPair (hP : IsPairPresentation Y T F K e) :
    ∃ (d : Bool → E3 → Y.carrier) (hd : ∀ b, Topology.IsOpenEmbedding (d b))
      (ht : IsTopologicallyOrientationPreserving (standardOrientation 3) Y.orientation (d true))
      (hf : IsTopologicallyOrientationPreserving (standardOrientation 3) (-Y.orientation)
        (d false))
      (hdj : Disjoint (d true '' closedBall 0 1) (d false '' closedBall 0 1))
      (N : ClosedOrientedManifold 3) (f : Y.carrier → N.carrier) (J : SpatialFramedLink),
      (∀ b i t, (T i t).proj ∉ d b '' closedBall 0 1) ∧
      (selfPair Y d hd ht hf hdj).IsGluedBy (fun _ : Unit => N) (fun _ => ())
        (fun _ => f) ∧
      (∀ i t, (T i t).proj ∈ regularSet f) ∧
      IsPairPresentation N (fun i t => tangentMap (𝓡 3) (𝓡 3) f (T i t)) J K e ∧
      oneHandleCount J = oneHandleCount F + 1 ∧
      ∀ W : Fin K.numComponents → SimpleClass C → k,
        pairValue k J K W = sphericalDim k C * pairValue k F K W := by
  obtain ⟨hKF, τ₀, ψ, σ₀, hτ₀, g₀, hT⟩ := hP
  rw [image_toFramedLink K, image_toFramedLink F] at hKF
  -- a free ball
  have hFK : IsClosed (F.toLink.image ∪ K.toLink.image) :=
    (F.toLink.isCompact_image.union K.toLink.isCompact_image).isClosed
  obtain ⟨c, hc⟩ : (F.toLink.image ∪ K.toLink.image)ᶜ.Nonempty := by
    rw [nonempty_compl]
    intro h
    exact noncompact_univ E3 (h ▸ F.toLink.isCompact_image.union K.toLink.isCompact_image)
  obtain ⟨ρ, hρ, hρFK⟩ := nhds_basis_closedBall.mem_iff.1 (hFK.isOpen_compl.mem_nhds hc)
  choose δ hδ hδF using fun i => hτ₀.1.exists_thin i (isClosed_closedBall (x := c) (ε := ρ))
    fun t hm => hρFK hm (.inl (mem_iUnion.2 ⟨i, t, rfl⟩))
  set τ := fun i (p : ℝ × ℂ) => τ₀ i (p.1, Canon.squeeze (δ i) p.2)
  have hτ : F.toLink.HasTubeFramings τ F.framingNumber := hτ₀.shrink hδ
  have g := g₀.shrink hδ
  -- a small unknot in it
  obtain ⟨j, hj, hjo, hjρ, r, hr, hrj⟩ := exists_ballDisc hρ c
  obtain ⟨U, τU, dd, hU1, hUf, hτU, hflat, hUball, hdd, himm, hinj, hUrim, hddball⟩ :=
    exists_smallUnknot (lt_min hr hρ) c
  have hsmall : ∀ l q, τU l q ∈ closedBall c r ∩ closedBall c ρ := fun l q =>
    ⟨closedBall_subset_closedBall (min_le_left _ _) (hUball l q),
      closedBall_subset_closedBall (min_le_right _ _) (hUball l q)⟩
  have hUr : ∀ l t, U.curve l t ∈ closedBall c r ∩ closedBall c ρ := fun l t =>
    hτU.1.core l t ▸ hsmall l (t, 0)
  have hUj : U.toLink.sphereImage ⊆ j '' ball 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hx
    exact hrj (mem_image_of_mem _ (hUr l t).1)
  have hjF : ∀ v, j v ∉ F.toLink.sphereImage := fun v ⟨y, hy, e⟩ => by
    obtain ⟨x, hx, hxv⟩ := hjρ v
    obtain rfl := Canon.toSphereThree_injective (e.trans hxv.symm)
    exact hρFK (ball_subset_closedBall hx) (.inl hy)
  have hFU : F.IsApart U := fun a b s t e =>
    hρFK (hUr b t).2 (.inl (mem_iUnion.2 ⟨a, s, e⟩))
  set J := F.join U hFU
  have hτJ : J.toLink.HasTubeFramings (Fin.append τ τU) J.framingNumber :=
    SpatialFramedLink.hasTubeFramings_join hFU hτ hτU fun i l p q e =>
      hδF i p.1 _ (Canon.norm_squeeze_lt (hδ i) p.2)
        ((show τ₀ i (p.1, Canon.squeeze (δ i) p.2) = τU l q from e).symm ▸ (hsmall l q).2)
  obtain ⟨N, ψN, σN, gN⟩ := hτJ.1.exists_isSurgeryGluing
  obtain ⟨P, ψU, σU, gU⟩ := hτU.1.exists_isSurgeryGluing
  obtain ⟨φA, UA, hUA, hUAo, hφAψ, hφAσ, hφAi, hφAs⟩ := g.exists_map_sublink gN
    (Fin.castAdd U.numComponents) (Fin.castAdd_injective _ _) fun i => Fin.append_left _ _ i
  obtain ⟨φB, UB, hUB, hUBo, hφBψ, hφBσ, hφBi, hφBs⟩ := gU.exists_map_sublink gN
    (Fin.natAdd F.numComponents) (Fin.natAdd_injective _ _) fun i => Fin.append_right _ _ i
  obtain ⟨D₀, φ, H, hφ, hH, hD₀j, hHψ⟩ :=
    exists_selfPair_in_ball hflat gU hτU hj hjo hUj
  -- the ball and its discs in the manifold
  have hψc : ContinuousOn ψ F.toLink.sphereImageᶜ := fun q hq =>
    (g.exterior_localDiffeomorph q hq).contMDiffAt.continuousAt.continuousWithinAt
  have hψat : ∀ q ∉ F.toLink.sphereImage, IsTopologicallyOrientationPreservingAt
      (Canon.ManifoldOrientation.sphere 3) Y.orientation ψ q := fun q hq =>
    Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation
      F.toLink.isClosed_sphereImage.isOpen_compl hq hψc g.exterior_injective
      ((g.exterior_localDiffeomorph q hq).mdifferentiableAt (by simp))
      (g.preservesOrientationAt_exterior hq F.toLink.isClosed_sphereImage)
  set b : E3 → Y.carrier := ψ ∘ j
  have hbc : Continuous b := hψc.comp_continuous hj.continuous hjF
  have hbi : Injective b := fun v w e => hj.injective (g.exterior_injective (hjF v) (hjF w) e)
  have hb : Topology.IsOpenEmbedding b := .of_continuous_injective_isOpenMap hbc hbi
    (Canon.isOpenMap_of_injective_interior
      (fun _ => (Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 3)).superset (mem_univ _))
      (fun _ => (Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 3)).superset (mem_univ _))
      hbc hbi)
  have hbo : IsTopologicallyOrientationPreserving (standardOrientation 3) Y.orientation b :=
    Canon.isTopologicallyOrientationPreserving_iff_forall_at.2 ⟨hbc, fun v =>
      (Canon.isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
        hj.continuous.continuousOn hj.injective.injOn F.toLink.isClosed_sphereImage.isOpen_compl
        (hjF v) hψc g.exterior_injective (hjo.at v)).2 (hψat _ (hjF v))⟩
  have hφj : Topology.IsOpenEmbedding (φ ∘ j) := φ.isOpenEmbedding.comp hj
  have hφjo : IsTopologicallyOrientationPreserving (standardOrientation 3)
      (D₀.part ()).orientation (φ ∘ j) := hφ.homeomorph_comp hjo
  obtain ⟨p, hp, hpfix, hd, ht, hf, hdj⟩ := exists_discs_of_mem (S := D₀.part ())
    (d₀ := fun β => D₀.disc () β) (fun β => D₀.isOpenEmbedding () β) (D₀.orientation_true ())
    (D₀.orientation_false ())
    ((disjoint_image_iff (sigma_mk_injective (β := fun a => (D₀.part a).carrier) (i := ()))).1
      (D₀.disjoint (i := ((), true)) (j := ((), false)) (by simp)))
    hφj hφjo (fun β v hv => by
      obtain ⟨x, hx, e'⟩ := hD₀j β v (mem_closedBall_zero_iff.1 hv)
      exact ⟨x, hx, (congrArg φ e').trans (φ.apply_symm_apply _)⟩) hb hbo
  -- where the parts of the surgery go
  have hJmem : ∀ q, q ∈ J.toLink.sphereImage ↔
      q ∈ F.toLink.sphereImage ∨ q ∈ U.toLink.sphereImage := fun q => by
    show q ∈ toSphereThree '' J.toLink.image ↔
      q ∈ toSphereThree '' F.toLink.image ∨ q ∈ toSphereThree '' U.toLink.image
    rw [show J.toLink.image = F.toLink.image ∪ U.toLink.image from ?_, image_union, mem_union]
    rw [← image_toFramedLink J, image_join, image_toFramedLink F, image_toFramedLink U]
  have hjJ : ∀ v, 1 ≤ ‖v‖ → j v ∉ J.toLink.sphereImage := fun v hv hm => by
    rcases (hJmem _).1 hm with h | h
    · exact hjF v h
    · obtain ⟨w, hw, ew⟩ := hUj h
      rw [hj.injective ew, mem_ball_zero_iff] at hw
      exact hv.not_gt hw
  have hFnot : ∀ q ∉ j '' ball 0 1, (⟨(), φ q⟩ : D₀.Parts) ∈ D₀.exterior := fun q hq =>
    SphereGluingData.mem_exterior_iff.2 fun s β w hw e => hq (by
      rw [← φ.symm_apply_apply q, eq_of_heq (Sigma.mk.inj e).2]
      exact hD₀j β w hw.le)
  have heqH : ∀ q q', (⟨(), φ q⟩ : D₀.Parts) ∈ D₀.exterior → q' ∉ j '' ball 0 1 →
      H () (φ q) = ψU q' → q = q' := fun q q' h hq' e' => by
    rw [← hHψ q' hq'] at e'
    rcases (hH.eq_iff _ h _ (hFnot q' hq')).1
      (congrArg (Sigma.mk (β := fun _ : Unit => P.carrier) ()) e') with e' | ⟨s, β, w, hw, -, e'⟩
    · exact φ.injective (eq_of_heq (Sigma.mk.inj e').2)
    · refine absurd ?_ hq'
      rw [← φ.symm_apply_apply q', eq_of_heq (Sigma.mk.inj e').2]
      exact hD₀j _ w (mem_sphere_zero_iff_norm.1 hw).le
  have hB : ∀ v, (⟨(), φ (j v)⟩ : D₀.Parts) ∈ D₀.exterior → H () (φ (j v)) ∈ UB := fun v hv => by
    rw [hUB]
    rintro ⟨q, ⟨hqJ, hqU⟩, e⟩
    have hqF := ((hJmem q).1 hqJ).resolve_right hqU
    exact hjF v ((heqH _ q hv (fun ⟨w, _, ew⟩ => hjF w (ew ▸ hqF)) e.symm).symm ▸ hqF)
  have hA : ∀ x ∉ b '' ball 0 1, x ∈ UA := fun x hx => by
    rw [hUA]
    rintro ⟨q, ⟨hqJ, hqF⟩, rfl⟩
    obtain ⟨w, hw, ew⟩ := hUj (((hJmem q).1 hqJ).resolve_left hqF)
    exact hx ⟨w, hw, congrArg ψ ew⟩
  have hrim : ∀ v, 1 ≤ ‖v‖ → φA (b v) = φB (H () (φ (j v))) := fun v hv => by
    show φA (ψ (j v)) = φB (H () (φ (j v)))
    rw [hHψ _ fun ⟨w, hw, e⟩ => by
        rw [hj.injective e, mem_ball_zero_iff] at hw
        exact hv.not_gt hw,
      hφAψ _ (hjJ v hv), hφBψ _ (hjJ v hv)]
  have hcross : ∀ v x, ‖v‖ < 1 → (⟨(), φ (j v)⟩ : D₀.Parts) ∈ D₀.exterior → x ∉ b '' ball 0 1 →
      φA x ≠ φB (H () (φ (j v))) := fun v x hv hve hx e => by
    rcases g.cover x with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
    · have hqj : q ∉ j '' ball 0 1 := fun ⟨u, hu, e'⟩ => hx ⟨u, hu, congrArg ψ e'⟩
      have hqJ : q ∉ J.toLink.sphereImage := fun h => ((hJmem q).1 h).elim hq fun h => hqj (hUj h)
      have hqU : ψU q ∈ UB := by
        rw [hUB]
        rintro ⟨q', ⟨hq', hq'U⟩, e'⟩
        exact hqJ (gU.exterior_injective hq'U (fun h => hqJ ((hJmem q).2 (.inr h))) e' ▸ hq')
      rw [hφAψ q hqJ, ← hφBψ q hqJ] at e
      exact hqj (heqH _ q hve hqj (hφBi hqU (hB v hve) e).symm ▸
        ⟨v, mem_ball_zero_iff.2 hv, rfl⟩)
    · rw [hφAσ] at e
      rcases gU.cover (H () (φ (j v))) with ⟨q, hq, e'⟩ | ⟨l, s, e'⟩
      · have hqJ : q ∉ J.toLink.sphereImage := fun hm =>
          (hUB.subset (hB v hve)) ⟨q, ⟨hm, hq⟩, e'⟩
        rw [← e', hφBψ q hqJ] at e
        exact gN.core_notMem _ t ⟨q, hqJ, e.symm⟩
      · rw [← e', hφBσ] at e
        have := congrArg Fin.val (gN.core_eq_imp _ _ _ _ e).1
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
  have hsurj : ∀ y, (∃ x ∉ b '' ball 0 1, φA x = y) ∨
      ∃ v, (⟨(), φ (j v)⟩ : D₀.Parts) ∈ D₀.exterior ∧ φB (H () (φ (j v))) = y := fun y => by
    have hin : ∀ w, (∀ q ∉ j '' ball 0 1, q ∉ U.toLink.sphereImage → ψU q ≠ w) →
        ∃ v, (⟨(), φ (j v)⟩ : D₀.Parts) ∈ D₀.exterior ∧ φB (H () (φ (j v))) = φB w := fun w hw => by
      obtain ⟨⟨⟨⟩, z⟩, hz, e'⟩ := hH.surjOn (mem_univ (⟨(), w⟩ : Σ _ : Unit, P.carrier))
      have e'' : H () z = w := congrArg Sigma.snd e'
      have hzj : φ.symm z ∈ j '' ball 0 1 := by
        by_contra hzj
        exact hw _ hzj (fun h => hzj (hUj h))
          ((hHψ _ hzj).symm.trans (by rw [φ.apply_symm_apply]; exact e''))
      obtain ⟨v, hv, hvz⟩ := hzj
      have hzv : φ (j v) = z := by rw [hvz, φ.apply_symm_apply]
      exact ⟨v, hzv.symm ▸ hz, by rw [hzv, e'']⟩
    rcases gN.cover y with ⟨q, hq, rfl⟩ | ⟨l, t, rfl⟩
    · by_cases hqj : q ∈ j '' ball 0 1
      · obtain ⟨v, hv, e'⟩ := hin (ψU q) fun q' hq' hq'U e' => hq' (gU.exterior_injective hq'U
          (fun hm => hq ((hJmem q).2 (.inr hm))) e' ▸ hqj)
        exact .inr ⟨v, hv, e'.trans (hφBψ q hq)⟩
      · refine .inl ⟨ψ q, fun ⟨v, hv, e'⟩ => hqj ⟨v, hv, g.exterior_injective (hjF v)
          (fun h => hq ((hJmem q).2 (.inl h))) e'⟩, hφAψ q hq⟩
    · change Fin (F.numComponents + U.numComponents) at l
      induction l using Fin.addCases with
      | left l =>
        exact .inl ⟨_, fun ⟨v, _, e'⟩ => g.core_notMem l t ⟨j v, hjF v, e'⟩, hφAσ l (t, 0)⟩
      | right l =>
        obtain ⟨v, hv, e'⟩ := hin (σU l (t, 0)) fun q _ hqU e' =>
          gU.core_notMem l t ⟨q, hqU, e'⟩
        exact .inr ⟨v, hv, e'.trans (hφBσ l _)⟩
  obtain ⟨f, hfA, hfD⟩ := exists_isGluedBy_of_ball hH hφj hφjo hb hbo (d := fun β => b ∘ p β)
    (fun _ => rfl) hp hpfix (hd := hd) (ht := ht) (hf := hf) (hdj := hdj) hUAo hφAi hφAs hA
    hUBo hφBi hφBs hB hrim hcross hsurj
  set B := b '' closedBall 0 1
  have hB' : IsClosed B := ((isCompact_closedBall _ _).image hbc).isClosed
  refine ⟨fun β => b ∘ p β, hd, ht, hf, hdj, N, f, J, fun β i t hm => ?_, hfD, ?_⟩
  · obtain ⟨v, -, hv⟩ := hm
    have hband := congrArg Bundle.TotalSpace.proj (hT i t)
    have hK : K.curve (e i) t ∈ K.toLink.image := mem_iUnion.2 ⟨_, t, rfl⟩
    have hKF' : toSphereThree (K.curve (e i) t) ∉ F.toLink.sphereImage := fun ⟨y, hy, e'⟩ =>
      disjoint_left.1 hKF hK (Canon.toSphereThree_injective e' ▸ hy)
    obtain ⟨x, hx, hxe⟩ := hjρ (p β v)
    have : x = K.curve (e i) t := Canon.toSphereThree_injective (hxe.trans
      (g.exterior_injective (hjF _) hKF' (hv.trans hband.symm)))
    exact hρFK (ball_subset_closedBall hx) (.inr (this ▸ hK))
  · -- the loops and their value
    have hcurve : ∀ i t, K.curve (e i) t ∈ K.toLink.image :=
      fun i t => mem_iUnion.2 ⟨_, t, rfl⟩
    have hKF' : ∀ i t, K.curve (e i) t ∉ F.toLink.image := fun i t h =>
      disjoint_left.1 hKF (hcurve i t) h
    have hJimg : J.toLink.image = F.toLink.image ∪ U.toLink.image := by
      rw [← image_toFramedLink J, image_join, image_toFramedLink F, image_toFramedLink U]
    have hKJ : ∀ i t, K.curve (e i) t ∉ J.toLink.image := fun i t h => by
      rw [hJimg] at h
      rcases h with h | h
      · exact hKF' i t h
      · obtain ⟨l, s, hls⟩ := mem_iUnion.1 h
        exact hρFK (hUr l s).2 (.inr (hls ▸ hcurve i t))
    have hloop : ∀ i t, ψ (toSphereThree (K.curve (e i) t)) ∉ B := fun i t ⟨v, _, hv⟩ => by
      obtain ⟨x, hx, hxe⟩ := hjρ v
      have hq : toSphereThree (K.curve (e i) t) ∉ F.toLink.sphereImage := fun ⟨y, hy, e'⟩ =>
        hKF' i t (Canon.toSphereThree_injective e' ▸ hy)
      have : x = K.curve (e i) t :=
        Canon.toSphereThree_injective (hxe.trans (g.exterior_injective (hjF _) hq hv))
      exact hρFK (ball_subset_closedBall hx) (.inr (this ▸ hcurve i t))
    have key : ∀ i t, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (T i t).proj ∧
        tangentMap (𝓡 3) (𝓡 3) f (T i t) =
          tangentMap (𝓡 3) (𝓡 3) (ψN ∘ toSphereThree) (K.toFramedLink.band (e i) t) := by
      intro i t
      rw [← hT i t]
      refine tangentMap_tangentMap_of_eventually_comp
        (b := K.toFramedLink.band (e i) t)
        (g.isLocalDiffeomorphAt_comp_toSphereThree (hKF' i t))
        (gN.isLocalDiffeomorphAt_comp_toSphereThree (hKJ i t)) ?_
      have hJc : IsClosed J.toLink.image := J.toLink.isCompact_image.isClosed
      have hc' : ContinuousAt (ψ ∘ toSphereThree) (K.curve (e i) t) :=
        (g.isLocalDiffeomorphAt_comp_toSphereThree (hKF' i t)).contMDiffAt.continuousAt
      filter_upwards [hJc.isOpen_compl.mem_nhds (hKJ i t),
        hc'.preimage_mem_nhds (hB'.isOpen_compl.mem_nhds (hloop i t))] with x hxJ hxB
      show f (ψ (toSphereThree x)) = ψN (toSphereThree x)
      exact (hfA _ hxB).trans (hφAψ _ fun ⟨y, hy, e'⟩ =>
        hxJ (Canon.toSphereThree_injective e' ▸ hy))
    refine ⟨fun i t => (key i t).1, ⟨?_, Fin.append τ τU, ψN, σN, hτJ, gN, fun i t =>
      (key i t).2.symm⟩, ?_, fun W => ?_⟩
    · rw [image_toFramedLink K, image_toFramedLink J, hJimg]
      refine disjoint_union_right.2 ⟨hKF, disjoint_left.2 fun x hx h => ?_⟩
      obtain ⟨l, s, hls⟩ := mem_iUnion.1 h
      exact hρFK (hUr l s).2 (.inr (hls ▸ hx))
    · refine (sigma_join_unknot hFU hU1 hUf hdd himm hinj hUrim fun w hw hm => ?_).2.2
      rw [image_toFramedLink F] at hm
      exact hρFK (closedBall_subset_closedBall (min_le_right _ _) (hddball w hw)) (.inl hm)
    · have hK : K.IsApart F := fun a b' s t e' => disjoint_left.1 hKF
        (mem_iUnion.2 ⟨a, s, rfl⟩) (mem_iUnion.2 ⟨b', t, e'.symm⟩)
      have hJK : K.IsApart J := fun a l s t e' => by
        obtain ⟨i, rfl⟩ := e.surjective a
        exact hKJ i s (mem_iUnion.2 ⟨l, t, e'.symm⟩)
      refine pairValue_join_unknot hK hFU hJK hU1 hUf hdd himm hinj hUrim
        (fun w hw hm => hρFK (show dd w ∈ closedBall c ρ from ?_) ?_) W
      · exact closedBall_subset_closedBall (min_le_right _ _) (hddball w hw)
      · rw [image_toFramedLink K, image_toFramedLink F] at hm
        exact hm.symm

end HandleCalculus

end

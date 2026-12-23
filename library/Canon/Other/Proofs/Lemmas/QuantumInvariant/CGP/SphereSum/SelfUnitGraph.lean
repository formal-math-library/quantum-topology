import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.DoubledGraph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSumCollar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.StrandOff
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.BallPicture

/-!
# The sphere with the two balls of a self-sum

In the collar the pictures of the two balls of a self-sum are the change of chart of each other.
So they make up one graph in the sphere, one picture about each pole.

## Main results

* `Canon.ColouredTriple.IsSelfSum.turn_picture`
* `Canon.ColouredTriple.IsSelfSum.exists_unitGraph`
-/

noncomputable section

open CategoryTheory Set Function Metric Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.ColouredTriple

open Skein UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
  {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

/-- In the collar the picture in the second ball of a self-sum is that in the first with the chart
changed. -/
theorem IsSelfSum.turn_picture (h : X.IsSelfSum Y φ₁ φ₂ e t x)
    (hP₁ : (RibbonPicture.ofGraph Y.graph).restrict (φ₁ '' collarShell) = P₁.map φ₁)
    (hP₂ : (RibbonPicture.ofGraph Y.graph).restrict (φ₂ '' collarShell) = P₂.map φ₂)
    (hs₁ : P₁.points ⊆ collarShell) (hs₂ : P₂.points ⊆ collarShell)
    (hd₁ : ∀ d ∈ P₁.ribbons, d.direction.proj = d.framed.proj)
    (hd₂ : ∀ d ∈ P₂.ribbons, d.direction.proj = d.framed.proj) :
    P₂ = P₁.map sphereTurn := by
  have hopen : IsOpen collarShell :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsd : ∀ v ∈ collarShell, MDifferentiableAt (𝓡 3) (𝓡 3) sphereTurn v := fun v hv =>
    mdifferentiableAt_sphereTurn fun h0 => by
      have := hv.1
      rw [h0, norm_zero] at this
      linarith
  have hout : ∀ v ∈ collarShell,
      φ₂ v ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := fun v hv hm =>
    hm.elim (fun hm => disjoint_left.1 h.disjoint
      (image_mono (closedBall_subset_closedBall (by norm_num)) hm)
      ⟨v, mem_closedBall_zero_iff.2 hv.2.le, rfl⟩) (h.chart₂.notMem_of_mem_collarShell hv)
  have hout₁ : ∀ v ∈ collarShell,
      φ₁ v ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := fun v hv hm =>
    hm.elim (h.chart₁.notMem_of_mem_collarShell hv) fun hm => disjoint_left.1 h.disjoint
      ⟨v, mem_closedBall_zero_iff.2 hv.2.le, rfl⟩
      (image_mono (closedBall_subset_closedBall (by norm_num)) hm)
  have hmd : ∀ v ∈ collarShell, MDifferentiableAt (𝓡 3) (𝓡 3) (e ∘ φ₂) v := fun v hv =>
    ((h.exterior.isLocalDiffeomorphAt _ (hout v hv)).mdifferentiableAt (by simp)).comp v
      ((h.chart₂.isLocalDiffeomorph v).mdifferentiableAt (by simp))
  have hX : ∀ {φ : E3 → Y.manifold.carrier}
      {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))},
      Y.IsBallChart φ → φ '' collarShell ⊆ φ₁ '' collarShell ∪ φ₂ '' collarShell →
      (∀ v ∈ collarShell, φ v ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) →
      (RibbonPicture.ofGraph Y.graph).restrict (φ '' collarShell) = P.map φ →
      P.points ⊆ collarShell → (∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj) →
      P.map (e ∘ φ) = (RibbonPicture.ofGraph X.graph).restrict ((e ∘ φ) '' collarShell) :=
    fun {φ P} hφ hA ho hP hs hd => by
      rw [image_comp, h.restrict_collars hA, hP]
      exact (RibbonPicture.map_map_of_eventuallyEq hd
        (fun z _ => Eventually.of_forall fun _ => rfl)
        (fun z _ => (hφ.isLocalDiffeomorph z).mdifferentiableAt (by simp))
        fun z hz => (h.exterior.isLocalDiffeomorphAt _ (ho z (hs hz))).mdifferentiableAt
          (by simp)).symm
  have himage : (e ∘ φ₂) '' collarShell = (e ∘ φ₁) '' collarShell := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, sphereTurn_mem_collarShell hv, (h.turn _ (sphereTurn_mem_collarShell hv)).trans
        (congrArg (e ∘ φ₂) (sphereTurn_sphereTurn v))⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, sphereTurn_mem_collarShell hv, (h.turn v hv).symm⟩
  have hturn : (P₁.map sphereTurn).map (e ∘ φ₂) = P₁.map (e ∘ φ₁) :=
    RibbonPicture.map_map_of_eventuallyEq hd₁
      (fun z hz => eventually_of_mem (hopen.mem_nhds (hs₁ hz)) fun v hv => (h.turn v hv).symm)
      (fun z hz => hsd z (hs₁ hz)) fun z hz => hmd _ (sphereTurn_mem_collarShell (hs₁ hz))
  have hinj : InjOn (e ∘ φ₂) collarShell := fun v hv w hw he => by
    rcases h.eq_iff _ (hout v hv) _ (hout w hw) he with e' | ⟨u, hu, ⟨e', -⟩ | ⟨e', -⟩⟩
    · exact h.chart₂.injective e'
    · exact (disjoint_left.1 h.disjoint ⟨u, mem_closedBall_zero_iff.2 hu.2.le, rfl⟩
        ⟨v, mem_closedBall_zero_iff.2 hv.2.le, e'⟩).elim
    · exact (disjoint_left.1 h.disjoint ⟨u, mem_closedBall_zero_iff.2 hu.2.le, rfl⟩
        ⟨w, mem_closedBall_zero_iff.2 hw.2.le, e'⟩).elim
  refine RibbonPicture.eq_of_map_eq (f := e ∘ φ₂) (V := collarShell) hinj (fun v hv => ?_) hs₂ ?_
    hd₂ ?_ ((hX h.chart₂ subset_union_right hout hP₂ hs₂ hd₂).trans ((congrArg _ himage).trans
      ((hX h.chart₁ subset_union_left hout₁ hP₁ hs₁ hd₁).symm.trans hturn.symm)))
  · rw [mfderiv_comp v ((h.exterior.isLocalDiffeomorphAt _ (hout v hv)).mdifferentiableAt (by simp))
      ((h.chart₂.isLocalDiffeomorph v).mdifferentiableAt (by simp))]
    exact (bijective_differential (h.exterior.isLocalDiffeomorphAt _ (hout v hv))
      (by simp)).injective.comp
        (bijective_differential (h.chart₂.isLocalDiffeomorph v) (by simp)).injective
  · rw [RibbonPicture.points_map]
    exact image_subset_iff.2 fun v hv => sphereTurn_mem_collarShell (hs₁ hv)
  · rintro _ ⟨d, hd, rfl⟩
    exact congrArg sphereTurn (hd₁ d hd)

/-- The pictures of the balls of a self-sum make up a graph in the sphere, one about each pole. -/
theorem IsSelfSum.exists_unitGraph (h : X.IsSelfSum Y φ₁ φ₂ e t x)
    (hc : ConnectedSpace Y.manifold.carrier) (hY : Y.IsCompatible)
    (hd₁ : ∀ q ∈ P₁.ribbons, q.direction.proj = q.framed.proj)
    (hd₂ : ∀ q ∈ P₂.ribbons, q.direction.proj = q.framed.proj)
    (hc₁ : ∀ c ∈ P₁.coupons, ∀ p, ‖c.1 p‖ < 1) (hc₂ : ∀ c ∈ P₂.coupons, ∀ p, ‖c.1 p‖ < 1)
    (hexit₁ : ∃ q ∈ P₁.ribbons, Projective q.colour ∧ ‖q.framed.proj‖ = 4 ∧
      ⟪q.framed.proj, (q.direction.2 : E3)⟫ ≠ 0)
    (hexit₂ : ∃ q ∈ P₂.ribbons, Projective q.colour ∧ ‖q.framed.proj‖ = 4 ∧
      ⟪q.framed.proj, (q.direction.2 : E3)⟫ ≠ 0)
    (hA : (RibbonPicture.ofGraph Y.graph).restrict (φ₁ '' closedBall 0 4) = P₁.map φ₁)
    (hB : (RibbonPicture.ofGraph Y.graph).restrict (φ₂ '' closedBall 0 4) = P₂.map φ₂) :
    ∃ T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) SphereThree, T.numEnds = 0 ∧
      (RibbonPicture.ofGraph T).restrict (toSphereThree '' ball 0 4) =
        (P₁.restrict (ball 0 4)).map toSphereThree ∧
      (RibbonPicture.ofGraph T).restrict (turnChart '' ball 0 4) =
        (P₂.restrict (ball 0 4)).map turnChart := by
  have hcb : ball (0 : E3) 4 ⊆ closedBall 0 4 := ball_subset_closedBall
  have hcs : collarShell ⊆ ball (0 : E3) 4 := fun v hv => mem_ball_zero_iff.2 hv.2
  have hdr : ∀ {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
      {U : Set E3}, (∀ q ∈ P.ribbons, q.direction.proj = q.framed.proj) →
      ∀ q ∈ (P.restrict U).ribbons, q.direction.proj = q.framed.proj := fun h q hq => h q hq.1
  have hspace : ∀ {φ : E3 → Y.manifold.carrier}
      {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))},
      Y.IsBallChart φ → (RibbonPicture.ofGraph Y.graph).restrict (φ '' closedBall 0 4) = P.map φ →
      (∀ q ∈ P.ribbons, q.direction.proj = q.framed.proj) →
      (∀ c ∈ P.coupons, ∀ p, ‖c.1 p‖ < 1) →
      (∃ q ∈ P.ribbons, Projective q.colour ∧ ‖q.framed.proj‖ = 4 ∧
        ⟪q.framed.proj, (q.direction.2 : E3)⟫ ≠ 0) →
      ∃ G : SpaceRibbonGraph r,
        (RibbonPicture.ofGraph G.1).restrict (ball 0 4) = P.restrict (ball 0 4) ∧
        (RibbonPicture.ofGraph G.1).restrict collarShell = P.restrict collarShell ∧
        (P.restrict collarShell).points ⊆ collarShell := fun {φ P} hφ hP hd hcp hexit => by
    obtain ⟨q, hq, hpr, hn, hcr⟩ := hexit
    have hlt : ∀ c ∈ P.coupons, ∀ p, ‖c.1 p‖ < 4 :=
      fun c hc' p => (hcp c hc' p).trans (by norm_num)
    obtain ⟨k, hk, hs⟩ := hφ.exists_strand_off hP hlt hq (hd q hq) hn hcr
    obtain ⟨G, hG⟩ := hφ.exists_spaceGraph hc hY ⟨k, by rwa [hk], hs⟩
      (RibbonPicture.restrict_image_of_subset hφ.injective hP hcb)
      (points_restrict_subset_of_coupons hlt subset_rfl) (hdr hd)
    refine ⟨G, hG, by
      rw [← RibbonPicture.restrict_restrict _ hcs, hG, RibbonPicture.restrict_restrict _ hcs], ?_⟩
    rintro z (⟨d, hd', rfl⟩ | hz)
    · exact hd'.2
    · obtain ⟨c, ⟨hc', p, hp⟩, -⟩ := mem_iUnion₂.1 hz
      linarith [hcp c hc' p, hp.1]
  obtain ⟨G₁, hG₁, hG₁c, hs₁⟩ := hspace h.chart₁ hA hd₁ hc₁ hexit₁
  obtain ⟨G₂, hG₂, hG₂c, hs₂⟩ := hspace h.chart₂ hB hd₂ hc₂ hexit₂
  have hA' := RibbonPicture.restrict_image_of_subset h.chart₁.injective hA (hcs.trans hcb)
  have hrow : IsRadialRow ((RibbonPicture.ofGraph G₁.1).restrict collarShell) t x := by
    obtain ⟨R, hR, hRA⟩ := h.row
    rw [hG₁c]
    rwa [← RibbonPicture.eq_of_map_eq (f := φ₁) (V := univ) h.chart₁.injective.injOn
      (fun v _ => (bijective_differential (h.chart₁.isLocalDiffeomorph v) (by simp)).injective)
      (subset_univ _) (subset_univ _) (fun q hq => ?_) (hdr hd₁) (hRA.symm.trans hA')]
    obtain ⟨hq', -⟩ := (congrArg RibbonPicture.ribbons hRA).superset
      (show _ ∈ (R.map φ₁).ribbons from ⟨q, hq, rfl⟩)
    exact h.chart₁.injective (RibbonPicture.direction_proj Y.graph _ hq')
  have hag : (((RibbonPicture.ofGraph G₁.1).restrict collarShell).map toSphereThree :
        RibbonPicture _ _ (𝓡 3) SphereThree) =
      ((RibbonPicture.ofGraph G₂.1).restrict collarShell).map turnChart := by
    have hopen : IsOpen collarShell := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    rw [hG₁c, hG₂c, h.turn_picture hA'
      (RibbonPicture.restrict_image_of_subset h.chart₂.injective hB (hcs.trans hcb))
      hs₁ hs₂ (hdr hd₁) (hdr hd₂)]
    refine (RibbonPicture.map_map_of_eventuallyEq (hdr hd₁) (fun z hz => ?_) (fun z hz => ?_)
      fun z _ => (isLocalDiffeomorph_turnChart _).mdifferentiableAt (by simp)).symm
    · exact eventually_of_mem (hopen.mem_nhds (hs₁ hz)) fun v hv =>
        (toSphereThree_eq_turnChart hv.1.le).1.symm
    · exact mdifferentiableAt_sphereTurn fun h0 => by
        have := (hs₁ hz).1
        rw [h0, norm_zero] at this
        linarith
  obtain ⟨⟨T, hT⟩, hin, hout⟩ := exists_doubledGraph G₁ G₂ hrow hag
  exact ⟨T, hT, hG₁ ▸ hin, hG₂ ▸ hout⟩

end Canon.ColouredTriple

end

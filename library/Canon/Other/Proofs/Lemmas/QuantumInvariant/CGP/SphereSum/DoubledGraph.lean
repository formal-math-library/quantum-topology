import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle.Meridian
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumGluing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumGraph
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Glue

/-!
# Two capped balls as a graph in the sphere

Two graphs in space that show, in the collar of the sphere of a sum, one row seen from the two
sides give a graph in the three-sphere that shows the first in the standard ball of radius four and
the second in the ball about the pole.

## Main results

* `Canon.exists_doubledGraph`
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

open Skein

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- Space outside the closed ball of radius two together with the pole, in the sphere. -/
private def farHalf : Set SphereThree := (toSphereThree '' closedBall (0 : E3) 2)ᶜ

private lemma isClosedEmbedding_image {f : E3 → SphereThree}
    (hf : Continuous f) (R : ℝ) : IsClosed (f '' closedBall 0 R) :=
  ((isCompact_closedBall _ R).image hf).isClosed

private lemma isOpen_farHalf : IsOpen farHalf :=
  (isClosedEmbedding_image continuous_toSphereThree 2).isOpen_compl

/-- A point over the collar is one of the ball of radius four and one of the ball about the
pole. -/
lemma toSphereThree_mem_image_turnChart {w : E3} (hw : w ∈ collarShell) :
    toSphereThree w = turnChart (sphereTurn w) ∧ sphereTurn w ∈ collarShell :=
  ⟨(toSphereThree_eq_turnChart hw.1.le).1, sphereTurn_mem_collarShell hw⟩

/-- In the far half a point lies in the standard ball only over the collar. -/
private lemma mem_collar_of_mem_farHalf {w : E3} (hw : w ∈ ball (0 : E3) 4)
    (h : toSphereThree w ∈ farHalf) : w ∈ collarShell := by
  refine ⟨?_, mem_ball_zero_iff.1 hw⟩
  by_contra hle
  exact h ⟨w, mem_closedBall_zero_iff.2 (by linarith [not_lt.1 hle]), rfl⟩

/-- Off the far half a point of the ball about the pole lies over the collar. -/
private lemma mem_collar_of_notMem_farHalf {v : E3} (hv : v ∈ ball (0 : E3) 4)
    (h : turnChart v ∉ farHalf) : v ∈ collarShell := by
  obtain ⟨w, hw, hwv⟩ := not_not.1 h
  refine ⟨?_, mem_ball_zero_iff.1 hv⟩
  by_contra hle
  refine turnChart_ne_of_norm_lt (w := w) ?_ (mem_closedBall_zero_iff.2 (not_lt.1 hle)) hwv.symm
  linarith [mem_closedBall_zero_iff.1 hw]

/-- **The doubled graph.** Two graphs in space that show one row in the collar, seen from the two
sides, are shown by one graph in the sphere, in the ball of radius four and in the ball about the
pole. -/
theorem exists_doubledGraph (G₁ G₂ : SpaceRibbonGraph r)
    {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
    (hrow : IsRadialRow ((RibbonPicture.ofGraph G₁.1).restrict collarShell) t x)
    (hag : (((RibbonPicture.ofGraph G₁.1).restrict collarShell).map toSphereThree :
        RibbonPicture _ _ (𝓡 3) SphereThree) =
      ((RibbonPicture.ofGraph G₂.1).restrict collarShell).map turnChart) :
    ∃ T : ClosedEmbeddedRibbonGraph (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) (𝓡 3) SphereThree,
      (RibbonPicture.ofGraph T.1).restrict (toSphereThree '' ball 0 4) =
          ((RibbonPicture.ofGraph G₁.1).restrict (ball 0 4)).map toSphereThree ∧
        (RibbonPicture.ofGraph T.1).restrict (turnChart '' ball 0 4) =
          ((RibbonPicture.ofGraph G₂.1).restrict (ball 0 4)).map turnChart := by
  have himm₁ : ∀ x : E3, Injective (mfderiv (𝓡 3) (𝓡 3) toSphereThree x) := fun x =>
    (bijective_differential (CircleSurgery.isLocalDiffeomorphAt_toSphereThree x) (by
      simp)).injective
  have himm₂ : ∀ x : E3, Injective (mfderiv (𝓡 3) (𝓡 3) turnChart x) := fun x =>
    (bijective_differential (isLocalDiffeomorph_turnChart x) (by simp)).injective
  set T₁ := G₁.1.map (contMDiff_toSphereThree) toSphereThree_injective himm₁ with hT₁
  set T₂ := G₂.1.map isLocalDiffeomorph_turnChart.contMDiff turnChart_injective himm₂ with hT₂
  have hp₁ : RibbonPicture.ofGraph T₁ = (RibbonPicture.ofGraph G₁.1).map toSphereThree :=
    G₁.1.ofGraph_map _ _ _
  have hp₂ : RibbonPicture.ofGraph T₂ = (RibbonPicture.ofGraph G₂.1).map turnChart :=
    G₂.1.ofGraph_map _ _ _
  set C : Set SphereThree := toSphereThree '' collarShell with hC
  have hC' : C = turnChart '' collarShell := Subset.antisymm
    (fun _ ⟨w, hw, e⟩ => ⟨_, (toSphereThree_mem_image_turnChart hw).2,
      ((toSphereThree_mem_image_turnChart hw).1.symm.trans e)⟩)
    fun _ ⟨v, hv, e⟩ => ⟨_, sphereTurn_mem_collarShell hv, by
      rw [← e, (toSphereThree_mem_image_turnChart (sphereTurn_mem_collarShell hv)).1,
        sphereTurn_sphereTurn]⟩
  -- the two graphs show the same over the collar
  have hcol : (RibbonPicture.ofGraph T₁).restrict C = (RibbonPicture.ofGraph T₂).restrict C := by
    have e₁ : (RibbonPicture.ofGraph T₁).restrict C =
        ((RibbonPicture.ofGraph G₁.1).restrict collarShell).map toSphereThree := by
      rw [hp₁, RibbonPicture.restrict_map, hC, toSphereThree_injective.preimage_image]
    have e₂ : (RibbonPicture.ofGraph T₂).restrict C =
        ((RibbonPicture.ofGraph G₂.1).restrict collarShell).map turnChart := by
      rw [hp₂, RibbonPicture.restrict_map, hC', turnChart_injective.preimage_image]
    rw [e₁, e₂, hag]
  have hrib : ∀ d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) SphereThree, d.framed.proj ∈ C →
      (d ∈ (RibbonPicture.ofGraph T₁).ribbons ↔ d ∈ (RibbonPicture.ofGraph T₂).ribbons) :=
    fun d hd => ⟨fun h => ((congrArg RibbonPicture.ribbons hcol).subset ⟨h, hd⟩).1,
      fun h => ((congrArg RibbonPicture.ribbons hcol).superset ⟨h, hd⟩).1⟩
  -- the coupons miss the collar
  have hcp₁ : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T₁.coupon c p ∉ C := fun c p hp hm => by
    have hq : (_, _) ∈ (((RibbonPicture.ofGraph T₁).restrict C)).coupons :=
      ⟨⟨c, rfl⟩, ⟨p, hp⟩, hm⟩
    rw [hp₁, RibbonPicture.restrict_map, hC, toSphereThree_injective.preimage_image] at hq
    obtain ⟨q, hq, -⟩ := hq
    exact (hrow.coupons ▸ hq : q ∈ (∅ : Set _))
  have hcp₂ : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T₂.coupon c p ∉ C := fun c p hp hm => by
    have hq : (_, _) ∈ (((RibbonPicture.ofGraph T₂).restrict C)).coupons :=
      ⟨⟨c, rfl⟩, ⟨p, hp⟩, hm⟩
    rw [← hcol, hp₁, RibbonPicture.restrict_map, hC, toSphereThree_injective.preimage_image] at hq
    obtain ⟨q, hq, -⟩ := hq
    exact (hrow.coupons ▸ hq : q ∈ (∅ : Set _))
  -- the finitely many places on the middle sphere
  set mid : Fin t.length → E3 := fun j =>
    (2 / ‖(!₂[x j, -1, 0] : E3)‖) • (!₂[x j, -1, 0] : E3) with hmid
  classical
  set F : Finset SphereThree := Finset.univ.image fun j => toSphereThree (mid j) with hF
  have hne : ∀ j, (!₂[x j, -1, 0] : E3) ≠ 0 := fun j e => by
    simpa using congrArg (fun z : E3 => z 1) e
  have hFsub : ∀ p ∈ F, ∃ w, ‖w‖ = 2 ∧ toSphereThree w = p := fun p hp => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    refine ⟨_, ?_, rfl⟩
    rw [hmid, norm_smul, norm_div, norm_norm, Real.norm_ofNat,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hne j))]
  have hshell : ∀ w : E3, ‖w‖ = 2 → w ∈ collarShell := fun w hw => by
    constructor <;> rw [hw] <;> norm_num
  have hFU : Disjoint (F : Set SphereThree) farHalf := disjoint_left.2 fun p hp h => by
    obtain ⟨w, hw, rfl⟩ := hFsub p hp
    exact h ⟨w, mem_closedBall_zero_iff.2 hw.le, rfl⟩
  -- a ribbon point at the middle sphere is one of the places
  have hplace : ∀ p ∈ (RibbonPicture.ofGraph T₁).ribbonSet, ∀ w, ‖w‖ = 2 → toSphereThree w = p →
      p ∈ F := by
    rintro _ ⟨d, hd, rfl⟩ w hw hwd
    rw [hp₁] at hd
    obtain ⟨d₀, hd₀, rfl⟩ := hd
    obtain rfl : w = d₀.framed.proj := toSphereThree_injective hwd
    obtain ⟨-, j, s, c, hs, he, -⟩ := hrow.straight d₀ ⟨hd₀, hshell _ hw⟩
    refine Finset.mem_image.2 ⟨j, Finset.mem_univ j, congrArg toSphereThree ?_⟩
    rw [he, norm_smul, Real.norm_of_nonneg hs.le] at hw
    show (2 / ‖(!₂[x j, -1, 0] : E3)‖) • (!₂[x j, -1, 0] : E3) = d₀.framed.proj
    rw [he, ← hw, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 (hne j))]
  have hclos : closure farHalf ⊆ farHalf ∪ toSphereThree '' sphere (0 : E3) 2 := by
    have hsub : farHalf ⊆ (toSphereThree '' ball (0 : E3) 2)ᶜ := fun p hp ⟨w, hw, e⟩ =>
      hp ⟨w, ball_subset_closedBall hw, e⟩
    have hop : IsOpen (toSphereThree '' ball (0 : E3) 2) :=
      (show IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ toSphereThree from fun w =>
        CircleSurgery.isLocalDiffeomorphAt_toSphereThree w).isOpenMap _ isOpen_ball
    intro p hp
    by_cases hpU : p ∈ farHalf
    · exact .inl hpU
    obtain ⟨w, hw, rfl⟩ := not_not.1 hpU
    refine .inr ⟨w, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hw).antisymm ?_), rfl⟩
    by_contra h
    exact closure_minimal hsub hop.isClosed_compl hp
      ⟨w, mem_ball_zero_iff.2 (not_le.1 h), rfl⟩
  have htc : ∀ T' : EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) SphereThree,
      (∀ d, d.framed.proj ∈ C → (d ∈ (RibbonPicture.ofGraph T₁).ribbons ↔
        d ∈ (RibbonPicture.ofGraph T').ribbons)) →
      closure ((RibbonPicture.ofGraph T').ribbonSet ∩ farHalf) ∩
        (RibbonPicture.ofGraph T').ribbonSet ⊆ farHalf ∪ F := by
    rintro T' hT' p ⟨hp, d, hd, rfl⟩
    rcases hclos (closure_mono inter_subset_right hp) with h | ⟨w, hw, hwp⟩
    · exact .inl h
    have hw2 := mem_sphere_zero_iff_norm.1 hw
    exact .inr (hplace _ ⟨d, (hT' d ⟨w, hshell w hw2, hwp⟩).2 hd, rfl⟩ w hw2 hwp)
  -- a coupon lies on one side
  have hside : ∀ g : ℝ × ℝ → SphereThree, Continuous g → (∀ p ∈ Icc (0 : ℝ × ℝ) 1, g p ∉ C) →
      (∀ p ∈ Icc (0 : ℝ × ℝ) 1, g p ∈ farHalf) ∨
        ∀ p ∈ Icc (0 : ℝ × ℝ) 1, g p ∉ farHalf ∪ F := by
    intro g hg hgC
    set A := toSphereThree '' ball (0 : E3) 2
    have hcov : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, g p ∈ A ∪ farHalf := fun p hp => by
      by_contra h
      obtain ⟨w, hw, hwp⟩ : g p ∈ toSphereThree '' closedBall (0 : E3) 2 :=
        not_not.1 fun h' => h (.inr h')
      refine hgC p hp ⟨w, hshell w ((mem_closedBall_zero_iff.1 hw).antisymm ?_), hwp⟩
      by_contra h2
      exact h (.inl ⟨w, mem_ball_zero_iff.2 (not_le.1 h2), hwp⟩)
    have hAB : Disjoint A farHalf := disjoint_left.2 fun p ⟨w, hw, e⟩ h =>
      h ⟨w, ball_subset_closedBall hw, e⟩
    have hsq : IsPreconnected (Icc (0 : ℝ × ℝ) 1) := by
      rw [← Prod.mk_zero_zero, ← Prod.mk_one_one, Icc_prod_eq]
      exact isPreconnected_Icc.prod isPreconnected_Icc
    rcases (hsq.image g hg.continuousOn).subset_or_subset
      ((show IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ toSphereThree from fun w =>
        CircleSurgery.isLocalDiffeomorphAt_toSphereThree w).isOpenMap _ isOpen_ball)
      isOpen_farHalf hAB (by rintro _ ⟨p, hp, rfl⟩; exact hcov p hp) with h | h
    · refine .inr fun p hp hm => hm.elim (disjoint_left.1 hAB (h ⟨p, hp, rfl⟩)) fun hF' => ?_
      obtain ⟨w, hw, hwp⟩ := hFsub _ hF'
      exact hgC p hp ⟨w, hshell w hw, hwp⟩
    · exact .inl fun p hp => h ⟨p, hp, rfl⟩
  obtain ⟨T, hT⟩ := RibbonPicture.exists_glue ⟨T₁, G₁.2⟩ T₂ isOpen_farHalf F hFU
    (htc T₁ fun _ _ => Iff.rfl) (htc T₂ hrib)
    (fun c => hside _ (T₁.smooth_coupon c).continuous (hcp₁ c))
    (fun c => hside _ (T₂.smooth_coupon c).continuous (hcp₂ c))
    (fun i b k => absurd k.isLt (by simp [hT₂, EmbeddedRibbonGraph.map, G₂.2]))
    (fun p hp => ⟨C, (show IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ toSphereThree from fun w =>
        CircleSurgery.isLocalDiffeomorphAt_toSphereThree w).isOpenMap _
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)),
      by obtain ⟨w, hw, rfl⟩ := hFsub p hp; exact ⟨w, hshell w hw, rfl⟩, hrib⟩)
  refine ⟨T, ?_, ?_⟩
  · rw [hT]
    show _ = ((RibbonPicture.ofGraph G₁.1).restrict (ball 0 4)).map toSphereThree
    rw [← show (RibbonPicture.ofGraph T₁).restrict (toSphereThree '' ball 0 4) =
        ((RibbonPicture.ofGraph G₁.1).restrict (ball 0 4)).map toSphereThree by
      rw [hp₁, RibbonPicture.restrict_map, toSphereThree_injective.preimage_image]]
    refine Prod.ext (Set.ext fun d => ⟨?_, fun hd => ?_⟩) (Set.ext fun c => ⟨?_, fun hc => ?_⟩)
    · rintro ⟨hd | hd, hU⟩
      · exact ⟨hd.1, hU⟩
      · obtain ⟨w, hw, hwd⟩ := hU
        have hwC := mem_collar_of_mem_farHalf hw (hwd ▸ hd.2)
        exact ⟨(hrib d ⟨w, hwC, hwd⟩).2 hd.1, w, hw, hwd⟩
    · obtain ⟨w, hw, hwd⟩ := hd.2
      by_cases hf : d.framed.proj ∈ farHalf
      · have hwC := mem_collar_of_mem_farHalf hw (hwd ▸ hf)
        exact ⟨.inr ⟨(hrib d ⟨w, hwC, hwd⟩).1 hd.1, hf⟩, hd.2⟩
      · exact ⟨.inl ⟨hd.1, hf⟩, hd.2⟩
    · rintro ⟨hc | ⟨⟨k, rfl⟩, q, hq⟩, hU⟩
      · exact ⟨hc.1, hU⟩
      · obtain ⟨p, w, hw, hwp⟩ := hU
        have hall : T₂.coupon k p ∈ farHalf :=
          (hside _ (T₂.smooth_coupon k).continuous (hcp₂ k)).elim (fun h => h p p.2)
            fun h => absurd (Or.inl hq) (h q q.2)
        exact absurd ⟨w, mem_collar_of_mem_farHalf hw (hwp ▸ hall), hwp⟩ (hcp₂ k p p.2)
    · obtain ⟨⟨⟨k, rfl⟩, hU⟩, hU'⟩ := (⟨hc, hc.2⟩ : _ ∧ _)
      refine ⟨.inl ⟨⟨k, rfl⟩, ?_⟩, hU'⟩
      obtain ⟨p, w, hw, hwp⟩ := hU
      exact ⟨p, fun hf => hcp₁ k p p.2 ⟨w, mem_collar_of_mem_farHalf hw (hwp ▸ hf), hwp⟩⟩
  · rw [hT, ← show (RibbonPicture.ofGraph T₂).restrict (turnChart '' ball 0 4) =
        ((RibbonPicture.ofGraph G₂.1).restrict (ball 0 4)).map turnChart by
      rw [hp₂, RibbonPicture.restrict_map, turnChart_injective.preimage_image]]
    have hcol' : ∀ {p : SphereThree} {v}, v ∈ collarShell → turnChart v = p → p ∈ C :=
      fun hv e => hC' ▸ ⟨_, hv, e⟩
    refine Prod.ext (Set.ext fun d => ⟨?_, fun hd => ?_⟩) (Set.ext fun c => ⟨?_, fun hc => ?_⟩)
    · rintro ⟨hd | hd, hU⟩
      · obtain ⟨v, hv, hvd⟩ := hU
        have hvC := mem_collar_of_notMem_farHalf hv (hvd ▸ hd.2)
        exact ⟨(hrib d (hcol' hvC hvd)).1 hd.1, v, hv, hvd⟩
      · exact ⟨hd.1, hU⟩
    · obtain ⟨v, hv, hvd⟩ := hd.2
      by_cases hf : d.framed.proj ∈ farHalf
      · exact ⟨.inr ⟨hd.1, hf⟩, hd.2⟩
      · have hvC := mem_collar_of_notMem_farHalf hv (hvd ▸ hf)
        exact ⟨.inl ⟨(hrib d (hcol' hvC hvd)).2 hd.1, hf⟩, hd.2⟩
    · rintro ⟨⟨⟨k, rfl⟩, q, hq⟩ | hc, hU⟩
      · obtain ⟨p, v, hv, hvp⟩ := hU
        have hall : T₁.coupon k p ∉ farHalf :=
          (hside _ (T₁.smooth_coupon k).continuous (hcp₁ k)).elim
            (fun h => absurd (h q q.2) hq) fun h hm => h p p.2 (.inl hm)
        exact absurd (hcol' (mem_collar_of_notMem_farHalf hv (hvp ▸ hall)) hvp) (hcp₁ k p p.2)
      · exact ⟨hc.1, hU⟩
    · obtain ⟨⟨⟨k, rfl⟩, hU⟩, hU'⟩ := (⟨hc, hc.2⟩ : _ ∧ _)
      refine ⟨.inr ⟨⟨k, rfl⟩, ?_⟩, hU'⟩
      obtain ⟨p, v, hv, hvp⟩ := hU
      exact ⟨p, not_not.1 fun hf =>
        hcp₂ k p p.2 (hcol' (mem_collar_of_notMem_farHalf hv (hvp ▸ hf)) hvp)⟩

end Canon

end

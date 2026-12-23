import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.BallPicture

/-!
# The graph of a self-sum in the collar

At a point of a graph the pieces of its picture differ by positive factors of the velocity alone.
So in the image of the collar of either ball a self-sum shows what the piece shows in that
collar: the copy in the collar of the other ball adds nothing.

## Main results

* `Canon.Skein.RibbonPicture.exists_smul_of_proj_eq`
* `Canon.ColouredTriple.IsSelfSum.restrict_collars`
* `Canon.ColouredTriple.IsSelfSum.restrict_collar`
* `Canon.ColouredTriple.IsSelfSum.exists_restrict_collar`
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace Skein.RibbonPicture

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The velocity of a closed strand has period one. -/
private lemma velocity_loop_add_int (T : EmbeddedRibbonGraph κ Coupon I M) (i : Fin T.numLoops)
    (t : ℝ) (m : ℤ) : T.velocity (.inl i) (t + m) = T.velocity (.inl i) t := by
  set γ : ℝ → M := T.curve (.inl i) with hγ
  have hp : γ = γ ∘ fun u => u + (m : ℝ) := funext fun u => by
    have := ((T.isFramedLinkBand.periodic i).int_mul m u).symm
    rw [mul_one] at this
    exact congrArg Bundle.TotalSpace.proj this
  have hd : HasFDerivAt (fun u : ℝ => u + (m : ℝ)) (ContinuousLinearMap.id ℝ ℝ) t :=
    (hasFDerivAt_id t).add_const _
  have hs : ContMDiff 𝓘(ℝ) I ∞ γ :=
    (Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp
      (T.isFramedLinkBand.smooth i)
  have hc := mfderiv_comp t (hs.mdifferentiableAt (by simp) (x := t + m))
    hd.differentiableAt.mdifferentiableAt
  rw [← hp, mfderiv_eq_fderiv, hd.fderiv] at hc
  show mfderivWithin 𝓘(ℝ) I γ univ (t + m) 1 = mfderivWithin 𝓘(ℝ) I γ univ t 1
  rw [mfderivWithin_univ]
  exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) hc).symm

/-- At one point the pieces of the picture of a graph differ by a positive factor of the
velocity. -/
theorem exists_smul_of_proj_eq (T : EmbeddedRibbonGraph κ Coupon I M) {d d' : RibbonPoint κ I M}
    (hd : d ∈ (ofGraph T).ribbons) (hd' : d' ∈ (ofGraph T).ribbons)
    (he : d.framed.proj = d'.framed.proj) :
    ∃ c : ℝ, 0 < c ∧ d = (d'.framed, ⟨d'.direction.proj, c • (d'.direction.2 : E)⟩, d'.colour) := by
  obtain ⟨a, t, ht, ρ, hρ, rfl⟩ := hd
  obtain ⟨a', t', ht', ρ', hρ', rfl⟩ := hd'
  refine ⟨ρ / ρ', div_pos hρ hρ', ?_⟩
  suffices h : a = a' ∧ T.band a t = T.band a' t' ∧ T.velocity a t = T.velocity a' t' by
    obtain ⟨rfl, hb, hv⟩ := h
    refine Prod.ext hb (Prod.ext (Bundle.TotalSpace.ext he (heq_of_eq ?_)) rfl)
    show ρ • T.velocity a t = (ρ / ρ') • (ρ' • T.velocity a t')
    rw [smul_smul, div_mul_cancel₀ ρ hρ'.ne', hv]
  rcases a with i | i <;> rcases a' with j | j
  · obtain ⟨rfl, m, rfl⟩ := T.isFramedLinkBand.injective i j t t' he
    have hb := ((T.isFramedLinkBand.periodic i).int_mul m t).symm
    rw [mul_one] at hb
    exact ⟨rfl, hb, (velocity_loop_add_int T i t m).symm⟩
  · exact absurd he (T.loop_ne_edge i j t t' ht')
  · exact absurd he.symm (T.loop_ne_edge j i t' t ht)
  · cases T.injOn_edge (x₁ := (i, t)) ht (x₂ := (j, t')) ht' he
    exact ⟨rfl, rfl, rfl⟩

end Skein.RibbonPicture

namespace ColouredTriple

open Skein UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}

/-- In the image of a region of the two collars a self-sum shows the image of what the piece
shows in that region: the copies in the other collar add nothing. -/
theorem IsSelfSum.restrict_collars (h : X.IsSelfSum Y φ₁ φ₂ e t x) {A : Set Y.manifold.carrier}
    (hA : A ⊆ φ₁ '' collarShell ∪ φ₂ '' collarShell) :
    (RibbonPicture.ofGraph X.graph).restrict (e '' A) =
      ((RibbonPicture.ofGraph Y.graph).restrict A).map e := by
  set B := φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1
  set C := φ₁ '' collarShell ∪ φ₂ '' collarShell
  have hout : ∀ a ∈ C, a ∉ B := by
    rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) (⟨w, hw, e'⟩ | ⟨w, hw, e'⟩)
    · exact absurd (mem_closedBall_zero_iff.1 (h.chart₁.injective e' ▸ hw)) hv.1.not_ge
    · exact disjoint_left.1 h.disjoint (image_collarShell_subset φ₁ ⟨v, hv, rfl⟩)
        (e' ▸ ⟨w, closedBall_subset_closedBall (by norm_num) hw, rfl⟩)
    · exact disjoint_left.1 h.disjoint
        (e' ▸ ⟨w, closedBall_subset_closedBall (by norm_num) hw, rfl⟩)
        (image_collarShell_subset φ₂ ⟨v, hv, rfl⟩)
    · exact absurd (mem_closedBall_zero_iff.1 (h.chart₂.injective e' ▸ hw)) hv.1.not_ge
  have hcov : ∀ p ∉ B, ∀ a ∈ C, e p = e a → p ∈ C := fun p hp a ha he => by
    rcases h.eq_iff p hp a (hout a ha) he with rfl | ⟨u, hu, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩
    exacts [ha, .inl ⟨u, hu, rfl⟩, .inr ⟨_, sphereTurn_mem_collarShell hu, rfl⟩]
  have hnone : ∀ k, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, Y.graph.coupon k p ∉ C := by
    rintro k p hp (hm | hm)
    · exact disjoint_left.1 (h.row.disjoint_coupon k) ⟨p, hp, rfl⟩ hm
    · exact disjoint_left.1 (h.disjoint_coupon₂ k) ⟨p, hp, rfl⟩ hm
  refine Prod.ext (Set.ext fun d => ⟨fun hd => ?_, ?_⟩) ?_
  · obtain ⟨a, ha, hz⟩ := hd.2
    -- a piece at a point is one there up to its velocity
    have hmem : e a ∈ X.graph.image := by
      rw [← RibbonPicture.points_ofGraph]
      exact .inl ⟨_, hd.1, hz.symm⟩
    rcases (h.exterior.mem_image_iff (hout a (hA ha))).1 hmem with hm | hm
    swap
    · obtain ⟨k, q, hq, hk⟩ := mem_iUnion.1 hm
      exact (hnone k q hq (hk ▸ hA ha)).elim
    obtain ⟨i, u, hu, hi⟩ := mem_iUnion.1 hm
    set d₁ : RibbonPoint _ (𝓡 3) Y.manifold.carrier :=
      (Y.graph.band i u, ⟨Y.graph.curve i u, (1 : ℝ) • Y.graph.velocity i u⟩,
        Y.graph.strandColour i)
    have hd₁ : d₁ ∈ (RibbonPicture.ofGraph Y.graph).ribbons := ⟨i, u, hu, 1, one_pos, rfl⟩
    have hX₁ := (congrArg RibbonPicture.ribbons h.exterior.picture).subset
      ⟨d₁, ⟨hd₁, show Y.graph.curve i u ∉ B from hi.symm ▸ hout a (hA ha)⟩, rfl⟩
    obtain ⟨c, hc, hcd⟩ := RibbonPicture.exists_smul_of_proj_eq X.graph hd.1 hX₁.1
      (hz.symm.trans (congrArg e hi.symm))
    refine ⟨(d₁.framed, ⟨Y.graph.curve i u, c • Y.graph.velocity i u⟩, d₁.colour),
      ⟨⟨i, u, hu, c, hc, rfl⟩, show Y.graph.curve i u ∈ A from hi.symm ▸ ha⟩, ?_⟩
    rw [hcd]
    refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl)
    show mfderiv (𝓡 3) (𝓡 3) e _ (c • Y.graph.velocity i u) =
      c • mfderiv (𝓡 3) (𝓡 3) e _ ((1 : ℝ) • Y.graph.velocity i u)
    exact (ContinuousLinearMap.map_smul _ c _).trans
      (congrArg (c • ·) (congrArg _ (one_smul ℝ (Y.graph.velocity i u)).symm))
  · rintro ⟨d₀, hd₀, rfl⟩
    exact ⟨((congrArg RibbonPicture.ribbons h.exterior.picture).subset
      ⟨d₀, ⟨hd₀.1, hout _ (hA hd₀.2)⟩, rfl⟩).1, mem_image_of_mem e hd₀.2⟩
  · refine Subset.antisymm ?_ ?_
    · rintro ⟨c, l⟩ ⟨hc, p, a, ha, hz⟩
      obtain ⟨c₀, ⟨⟨k, rfl⟩, q, hq⟩, hce⟩ :=
        (congrArg RibbonPicture.coupons h.exterior.picture).superset
          (show (c, l) ∈ ((RibbonPicture.ofGraph X.graph).restrict (e '' Bᶜ)).coupons from
            ⟨hc, p, a, hout a (hA ha), hz⟩)
      have hB : Y.graph.coupon k p ∉ B := fun hm => hq <| hm.imp
        (h.chart₁.coupon_mem h.row.disjoint_coupon p.2 q.2)
        (h.chart₂.coupon_mem h.disjoint_coupon₂ p.2 q.2)
      exact (hnone k p p.2 (hcov _ hB a (hA ha)
        ((congrFun (congrArg Prod.fst hce) p).trans hz.symm))).elim
    · rintro _ ⟨c₀, ⟨⟨k, rfl⟩, p, hp⟩, rfl⟩
      exact (hnone k p p.2 (hA hp)).elim

/-- In the image of a part of the collar of the first ball a self-sum shows the image of what the
piece shows in that part. -/
theorem IsSelfSum.restrict_collar (h : X.IsSelfSum Y φ₁ φ₂ e t x) {S : Set E3}
    (hS : S ⊆ collarShell) :
    (RibbonPicture.ofGraph X.graph).restrict (e '' (φ₁ '' S)) =
      ((RibbonPicture.ofGraph Y.graph).restrict (φ₁ '' S)).map e :=
  h.restrict_collars ((image_mono hS).trans subset_union_left)

/-- In the image of a part of the collar a self-sum shows the part of its radial row. -/
theorem IsSelfSum.exists_restrict_collar (h : X.IsSelfSum Y φ₁ φ₂ e t x) :
    ∃ P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)),
      IsRadialRow P t x ∧ (∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj) ∧
      ∀ S ⊆ collarShell,
        (RibbonPicture.ofGraph X.graph).restrict ((e ∘ φ₁) '' S) =
          (P.restrict S).map (e ∘ φ₁) := by
  obtain ⟨P, hP, hPe⟩ := h.row
  have hdir : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj := fun d hd => by
    have hm := (congrArg RibbonPicture.ribbons hPe).superset ⟨d, hd, rfl⟩
    exact h.chart₁.injective (RibbonPicture.direction_proj Y.graph _ hm.1 :)
  refine ⟨P, hP, hdir, fun S hS => ?_⟩
  rw [image_comp, h.restrict_collar hS,
    RibbonPicture.restrict_image_of_subset h.chart₁.injective hPe hS]
  refine RibbonPicture.map_map_of_eventuallyEq (fun d hd => hdir d hd.1)
    (fun z _ => Eventually.of_forall fun _ => rfl)
    (fun z _ => (h.chart₁.isLocalDiffeomorph z).mdifferentiableAt (by simp)) fun z hz => ?_
  have hz' : z ∈ P.points := RibbonPicture.points_restrict_subset _ _ hz
  rcases hz' with ⟨d, hd, rfl⟩ | hz'
  · exact (h.exterior.isLocalDiffeomorphAt _
      (h.collar₁ (hP.straight d hd).1)).mdifferentiableAt (by simp)
  · simp [hP.coupons] at hz'

end ColouredTriple

end Canon

end

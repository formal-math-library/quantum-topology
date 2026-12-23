import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ReverseCobordism
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.CouponGraph

/-!
# The coupon in the ball read backwards

The mirror in height carries the coupon with legs below to the coupon with legs above, the square
turned over and the legs running the other way. So in the chart of space after the mirror the
coupon in the ball, read backwards, is the coupon with legs below.

## Main results

* `Canon.CouponBall.restrict_reverseWith_graph`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon.CouponBall

open Skein (radialCoupon legDirection couponLegFraming couponPicture RibbonPicture RibbonPoint
  radialCoupon_eq leftSign)
open ModifiedStrand (mirror mirror_apply_o)
open EmbeddedRibbonGraph (turnOver mapsTo_one_sub)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

universe u v

/-- A decorated point with the opposite direction. -/
private def negDirection {κ : Type u} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (d : RibbonPoint κ I M) : RibbonPoint κ I M :=
  (d.framed, ⟨d.direction.proj, -d.direction.2⟩, d.colour)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {t : List (TangleEnd κ)} (g : Coupon [] t) (f : Coupon t [])

/-- The mirror turns the square over. -/
lemma mirror_radialCoupon (q : ℝ × ℝ) : mirror (radialCoupon q) = radialCoupon (turnOver q) := by
  rw [radialCoupon_eq, radialCoupon_eq, turnOver,
    show 4 / 5 * (1 - q.2) - 2 / 5 = -(4 / 5 * q.2 - 2 / 5) by ring]
  ext i
  fin_cases i <;> simp [mirror_apply_o, ballBox, ballBoxWidth, -neg_sub]

lemma mirror_mirror (v : EuclideanSpace ℝ (Fin 3)) : mirror (mirror v) = v := by
  ext i
  fin_cases i <;> simp [mirror_apply_o]

/-- The mirror exchanges the rays of the lower and upper places. -/
lemma mirror_legDirection (i : Fin t.length) :
    mirror (legDirection (CouponLabel.portPoint (⟨t, [], f⟩ : CouponLabel κ Coupon) (.inl i))) =
      legDirection (CouponLabel.portPoint (⟨[], t, g⟩ : CouponLabel κ Coupon) (.inr i)) := by
  rw [legDirection_portPoint]
  ext k
  fin_cases k <;> simp [mirror_apply_o, legDirection, CouponLabel.portPoint, Skein.radialPlace]

/-- The mirror keeps the framings of the legs. -/
lemma mirror_couponLegFraming (up : Bool) (w : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    mirror (couponLegFraming up w s) = couponLegFraming up (mirror w) s := by
  rw [couponLegFraming, couponLegFraming, map_smul, norm_smul, norm_smul, norm_mirror]
  congr 1
  ext k
  fin_cases k <;> simp [mirror_apply_o]

/-- The chart of the tangent bundle moved by the mirror. -/
private lemma tangentMap_mirror (c : ℝ) {z z' w w' : E3} (hz : mirror z = z')
    (hw : mirror w = w') : tangentMap (𝓡 3) (𝓡 3) mirror ⟨c • z, w⟩ = ⟨c • z', w'⟩ := by
  subst hz hw
  refine Bundle.TotalSpace.ext (map_smul mirror c z) (heq_of_eq ?_)
  show mfderiv (𝓡 3) (𝓡 3) mirror (c • z) w = _
  rw [mfderiv_eq_fderiv, mirror.fderiv]
  rfl

/-- The mirror carries the legs below onto the legs above with the opposite directions. -/
private lemma image_mirror_ribbons :
    ((couponPicture (⟨t, [], f⟩ : CouponLabel κ Coupon)).map mirror :
        Skein.SpacePicture κ Coupon).ribbons =
      negDirection '' (couponPicture (⟨[], t, g⟩ : CouponLabel κ Coupon)).ribbons := by
  have hkey : ∀ (j : Fin t.length) (s c : ℝ),
      (tangentMap (𝓡 3) (𝓡 3) mirror
          ⟨s • legDirection (CouponLabel.portPoint (⟨t, [], f⟩ : CouponLabel κ Coupon) (.inl j)),
            couponLegFraming (t.get j).2
              (legDirection
                (CouponLabel.portPoint (⟨t, [], f⟩ : CouponLabel κ Coupon) (.inl j))) s⟩,
        tangentMap (𝓡 3) (𝓡 3) mirror
          ⟨s • legDirection (CouponLabel.portPoint (⟨t, [], f⟩ : CouponLabel κ Coupon) (.inl j)),
            c • legDirection
              (CouponLabel.portPoint (⟨t, [], f⟩ : CouponLabel κ Coupon) (.inl j))⟩, (t.get j).1) =
      negDirection (κ := κ) (M := E3)
        (⟨s • legDirection (CouponLabel.portPoint (⟨[], t, g⟩ : CouponLabel κ Coupon) (.inr j)),
            couponLegFraming (t.get j).2
              (legDirection
                (CouponLabel.portPoint (⟨[], t, g⟩ : CouponLabel κ Coupon) (.inr j))) s⟩,
          ⟨s • legDirection (CouponLabel.portPoint (⟨[], t, g⟩ : CouponLabel κ Coupon) (.inr j)),
            (-c) • legDirection
              (CouponLabel.portPoint (⟨[], t, g⟩ : CouponLabel κ Coupon) (.inr j))⟩,
          (t.get j).1) := fun j s c => by
    have hz := mirror_legDirection g f j
    refine Prod.ext (tangentMap_mirror s hz
      ((mirror_couponLegFraming _ _ s).trans (by rw [hz])))
      (Prod.ext (tangentMap_mirror s hz ?_) rfl)
    show _ = -((-c) • legDirection _)
    rw [map_smul, hz, neg_smul, neg_neg]
  have hn : ∀ (j : Fin t.length) (s : ℝ),
      ‖s • legDirection (CouponLabel.portPoint (⟨t, [], f⟩ : CouponLabel κ Coupon) (.inl j))‖ =
        ‖s • legDirection (CouponLabel.portPoint (⟨[], t, g⟩ : CouponLabel κ Coupon) (.inr j))‖ :=
    fun j s => by rw [← mirror_legDirection g f j, ← map_smul, norm_mirror]
  refine Set.ext fun d => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p, s, c, hs, hs', hc, rfl⟩, rfl⟩
    obtain j | j := p
    swap
    · exact j.elim0
    refine ⟨_, ⟨.inr j, s, -c, hs, (hn j s).symm.trans_le hs', ?_, rfl⟩, (hkey j s c).symm⟩
    simp [CouponLabel.portPoint, CouponLabel.portEnd] at hc ⊢
    linarith
  · rintro ⟨_, ⟨p, s, c, hs, hs', hc, rfl⟩, rfl⟩
    obtain j | j := p
    · exact j.elim0
    refine ⟨_, ⟨.inl j, s, -c, hs, (hn j s).trans_le hs', ?_, rfl⟩, (hkey j s (-c)).trans ?_⟩
    · simp [CouponLabel.portPoint, CouponLabel.portEnd] at hc ⊢
      linarith
    · rw [neg_neg]
      rfl

/-- Backwards a strand has its points with the opposite directions. -/
private lemma ribbons_reverseWith (rev : Fin (graph g).numCoupons → CouponLabel κ Coupon)
    (hb : ∀ c, (rev c).bottom = ((graph g).label c).top)
    (ht : ∀ c, (rev c).top = ((graph g).label c).bottom) :
    (RibbonPicture.ofGraph ((graph g).reverseWith rev hb ht)).ribbons =
      negDirection '' (RibbonPicture.ofGraph (graph g)).ribbons := by
  have hkey : ∀ (i : Fin t.length) {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → ∀ a : ℝ,
      ((((graph g).reverseWith rev hb ht).band (Sum.inr i) u,
        ⟨((graph g).reverseWith rev hb ht).curve (Sum.inr i) u,
          a • ((graph g).reverseWith rev hb ht).velocity (Sum.inr i) u⟩,
        ((graph g).reverseWith rev hb ht).strandColour (Sum.inr i)) :
          RibbonPoint κ (collarModel 2) unitBallDomain.Space) =
      negDirection ((graph g).band (Sum.inr i) (1 - u),
        ⟨(graph g).curve (Sum.inr i) (1 - u), a • (graph g).velocity (Sum.inr i) (1 - u)⟩,
        (graph g).strandColour (Sum.inr i)) := fun i u hu a => by
    refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl)
    show a • ((graph g).reverseWith rev hb ht).velocity (Sum.inr i) u =
      -(a • (graph g).velocity (Sum.inr i) (1 - u))
    rw [← smul_neg]
    exact congrArg (a • ·) ((graph g).mfderivWithin_edge_one_sub i hu)
  refine Set.ext fun d => ⟨?_, ?_⟩
  · rintro ⟨e | i, u, hu, a, ha, rfl⟩
    · exact e.elim0
    exact ⟨_, ⟨Sum.inr i, 1 - u, mapsTo_one_sub hu, a, ha, rfl⟩, (hkey i hu a).symm⟩
  · rintro ⟨_, ⟨e | i, u, hu, a, ha, rfl⟩, rfl⟩
    · exact e.elim0
    refine ⟨Sum.inr i, 1 - u, mapsTo_one_sub hu, a, ha, ?_⟩
    rw [hkey i (mapsTo_one_sub hu) a, sub_sub_cancel]

/-- The tangent map keeps opposite directions opposite. -/
private lemma map_negDirection (φ : E3 → unitBallDomain.Space) (d : RibbonPoint κ (𝓡 3) E3) :
    (tangentMap (𝓡 3) (collarModel 2) φ (negDirection d).framed,
        tangentMap (𝓡 3) (collarModel 2) φ (negDirection d).direction, (negDirection d).colour) =
      negDirection (κ := κ) (tangentMap (𝓡 3) (collarModel 2) φ d.framed,
        tangentMap (𝓡 3) (collarModel 2) φ d.direction, d.colour) :=
  Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl
    (heq_of_eq (map_neg (mfderiv (𝓡 3) (collarModel 2) φ d.direction.proj) d.direction.2))) rfl)

/-- In the chart after the mirror the coupon read backwards is the coupon with legs below. -/
theorem restrict_reverseWith_graph
    (hb : ∀ c : Fin (graph g).numCoupons,
      ((fun _ => ⟨t, [], f⟩) c : CouponLabel κ Coupon).bottom = ((graph g).label c).top)
    (ht : ∀ c : Fin (graph g).numCoupons,
      ((fun _ => ⟨t, [], f⟩) c : CouponLabel κ Coupon).top = ((graph g).label c).bottom) :
    (RibbonPicture.ofGraph ((graph g).reverseWith (fun _ => ⟨t, [], f⟩) hb ht)).restrict
        (ballChart '' closedBall 0 4) =
      ((couponPicture ⟨t, [], f⟩).map (ballChart ∘ mirror) :
        RibbonPicture κ Coupon (collarModel 2) unitBallDomain.Space) := by
  rw [← RibbonPicture.map_map (I := 𝓡 3) _ mirror.differentiable.mdifferentiable
    (isPositiveEmbedding_ballChart.2.1.mdifferentiable (by simp))]
  refine Prod.ext ?_ (Set.ext fun x => ⟨?_, ?_⟩)
  · show {d ∈ (RibbonPicture.ofGraph ((graph g).reverseWith _ hb ht)).ribbons |
        d.framed.proj ∈ ballChart '' closedBall 0 4} =
      (fun d : RibbonPoint κ (𝓡 3) E3 => (tangentMap (𝓡 3) (collarModel 2) ballChart d.framed,
        tangentMap (𝓡 3) (collarModel 2) ballChart d.direction, d.colour)) '' _
    rw [image_mirror_ribbons g f, ribbons_reverseWith g _ hb ht, image_image,
      funext (map_negDirection ballChart)]
    refine (Eq.trans ?_ (congrArg (negDirection '' ·) (congrArg Prod.fst (restrict_graph g)))).trans
      (image_image negDirection _ _)
    refine Set.ext fun d => ⟨?_, ?_⟩
    · rintro ⟨⟨d, hd, rfl⟩, hU⟩
      exact ⟨d, ⟨hd, hU⟩, rfl⟩
    · rintro ⟨d, ⟨hd, hU⟩, rfl⟩
      exact ⟨⟨d, hd, rfl⟩, hU⟩
  · rintro ⟨⟨c, rfl⟩, -⟩
    refine ⟨_, ⟨_, mem_singleton _, rfl⟩, Prod.ext (funext fun q => ?_) rfl⟩
    show ballChart (mirror (radialCoupon _)) = _
    rw [mirror_radialCoupon]
    rfl
  · rintro ⟨_, ⟨_, rfl, rfl⟩, rfl⟩
    refine ⟨⟨(0 : Fin 1), Prod.ext (funext fun q => ?_) rfl⟩, ?_⟩
    · show _ = ballChart (mirror (radialCoupon _))
      rw [mirror_radialCoupon]
      rfl
    · refine ⟨⟨(1 / 2, 1 / 2), by constructor <;> constructor <;> norm_num⟩, 0, by simp, ?_⟩
      show _ = ballChart (mirror (radialCoupon (1 / 2, 1 / 2)))
      rw [Skein.radialCoupon_half, map_zero]

end Canon.CouponBall

end

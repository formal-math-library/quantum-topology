import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ShelledFamily

/-!
# The pieces of the arcs continued by legs

An arc continued by legs consists of a leg, the arc and a leg; on the legs the velocity and the
framing are the images of explicit vectors of the square, on the arc they are those of the arc up
to a positive factor.

## Main statements

* `Canon.Skein.RibbonLevel.CouponGraph.Shelling.fullArc_pieces`: the pieces.
* `Canon.Skein.RibbonLevel.CouponGraph.Shelling.exists_fullArc_eq_legPoint`,
  `Canon.Skein.RibbonLevel.CouponGraph.Shelling.exists_fullArc_eq_edge`: they are run through
  completely.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {A : Type w} [TopologicalSpace A] {K : Strands κ Coupon}

namespace CouponGraph

/-- The point of a square on the way to a place. -/
def legArg (p : Σ c, (K.label c).Port) (σ : ℝ) : ℝ × ℝ :=
  ((centredPlace (K.label p.1) p.2).1 * (σ * (2 - σ)), σ * (centredPlace (K.label p.1) p.2).2)

/-- The direction in which the way to a place is run through there. -/
def legRateVec (p : Σ c, (K.label c).Port) (σ : ℝ) : ℝ × ℝ :=
  ((centredPlace (K.label p.1) p.2).1 * (2 - 2 * σ), (centredPlace (K.label p.1) p.2).2)

/-- The sense of a strand at a place: `1` if it leaves the coupon there, `-1` if not. -/
def legSense (p : Σ c, (K.label c).Port) : ℝ := if (K.label p.1).arrives p.2 then -1 else 1

lemma legSense_eq (p : Σ c, (K.label c).Port) :
    legSense p * (centredPlace (K.label p.1) p.2).2 =
      -(frameSign ((K.label p.1).portEnd p.2)) / 2 := by
  obtain ⟨c, j | j⟩ := p <;>
    simp only [legSense, centredPlace, frameSign, CouponLabel.arrives, CouponLabel.portEnd,
      Sum.elim_inl, Sum.elim_inr, Sum.isRight_inl, Sum.isRight_inr] <;>
    split_ifs <;> simp_all <;> norm_num

namespace Shelling

variable {G : CouponGraph A K} (S : G.Shelling)

lemma mapDeriv_smul (c : Fin K.numCoupons) (a : A) (q v : ℝ × ℝ) (r : ℝ) :
    (G.shell c).mapDeriv (S.delta c) (S.eps c) a q (r • v) =
      r • (G.shell c).mapDeriv (S.delta c) (S.eps c) a q v := by
  simp only [ShellData.mapDeriv, frameMap, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_smul]
  module

/-- The two kinds of points of a continued arc, with velocities. -/
def IsPiece (a : A) (p : Σ c, (K.label c).Port) (x : Point × Point) (v : Point)
    (k : ℝ) : Prop :=
  ∃ σ ∈ Icc (0 : ℝ) 1, ∃ e r : ℝ, 0 < e * frameSign ((K.label p.1).portEnd p.2) ∧ 0 < r * k ∧
    x = (S.legPoint p a σ,
      (G.shell p.1).mapDeriv (S.delta p.1) (S.eps p.1) a (legArg p σ) (e, 0)) ∧
    v = r • (G.shell p.1).mapDeriv (S.delta p.1) (S.eps p.1) a (legArg p σ) (legRateVec p σ)

lemma withLeg_pieces (f : TimedArc A) (s : Stop K.label K.numBottom K.numTop)
    (h : StartsAt G.centre G.shell G.bottom G.top f s) (a : A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ p, s = .inl p ∧
        S.IsPiece a p ((S.withLeg f s h).curve a t) ((S.withLeg f s h).velocity a t) 1) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, (∀ p, s = .inl p → u ≠ 0) ∧
        (S.withLeg f s h).curve a t = f.curve a u ∧
        (S.withLeg f s h).velocity a t = restRate s • f.velocity a u := by
  cases s with
  | inr x =>
    exact Or.inr ⟨t, ht, fun p hp => (Sum.inr_ne_inl hp).elim, rfl, by simp [withLeg, restRate]⟩
  | inl p =>
    let D := S.legData h
    rcases le_or_gt t (1 / 2) with hle | hgt
    · refine Or.inl ⟨p, rfl, ?_⟩
      have hτ : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      refine ⟨legTime (D.speed a) (2 * t), legTime_mem (D.speed_pos a) hτ, D.width a (2 * t),
        2 * legRate (D.speed a) (2 * t), ?_,
        by simpa using legRate_pos (D.speed_pos a) hτ, ?_, ?_⟩
      · have h0 : 0 < D.sign * D.sign / (D.shell.frame a 0).1 0 :=
          div_pos (mul_self_pos.2 D.sign_ne_zero) (D.isFlat_start a)
        have h1 : D.width a (2 * t) * D.sign =
            (1 - 2 * t) * (D.sign * D.sign / (D.shell.frame a 0).1 0)
            + 2 * t * (D.framing a * D.sign) := by rw [LegData.width]; ring
        show 0 < D.width a (2 * t) * D.sign
        rw [h1]
        rcases hτ.1.eq_or_lt with e | e
        · rw [← e]; linarith
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hτ.2) h0.le)
            (mul_pos e (D.framing_sign a))
      · show TimedArc.joinCurve D.arc f a t = _
        rw [TimedArc.joinCurve_of_le a hle]
        rfl
      · show TimedArc.joinVelocity D.arc f a t = _
        rw [TimedArc.joinVelocity_of_le a hle, mul_smul, ← S.mapDeriv_smul]
        rfl
    · right
      refine ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, fun _ _ => by linarith,
        TimedArc.joinCurve_of_ge (S.legData_arc_curve_one h) a hgt.le, ?_⟩
      exact TimedArc.joinVelocity_of_ge (S.legData_arc_velocity_one h) a hgt.le

lemma isPiece_congr {a : A} {p : Σ c, (K.label c).Port} {x : Point × Point}
    {v : Point} {k k' m : ℝ} (h : S.IsPiece a p x v k) (hm : 0 < m * k * k') :
    S.IsPiece a p x (m • v) k' := by
  obtain ⟨σ, hσ, e, r, he, hr, hx, hv⟩ := h
  refine ⟨σ, hσ, e, m * r, he, ?_, hx, by rw [hv, smul_smul]⟩
  nlinarith [mul_pos hm hr, mul_self_nonneg k]

/-- The pieces of an arc continued at both ends. -/
theorem fullArc_pieces (i : Fin K.numEdges) (a : A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ p, (Sum.inl p = (K.tail i).1 ∨ Sum.inl p = (K.head i).1) ∧
        S.IsPiece a p ((S.fullArc i).curve a t) ((S.fullArc i).velocity a t)
          (legSense p)) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, (∀ p, Sum.inl p = (K.tail i).1 → u ≠ 0) ∧
        (∀ p, Sum.inl p = (K.head i).1 → u ≠ 1) ∧
        (S.fullArc i).curve a t = (G.edge i).curve a u ∧
        ∃ k : ℝ, 0 < k ∧ (S.fullArc i).velocity a t = k • (G.edge i).velocity a u := by
  have hc : (S.fullArc i).curve a t = (S.backArc i).curve a (1 - t) := rfl
  have hv : (S.fullArc i).velocity a t = (-1 : ℝ) • (S.backArc i).velocity a (1 - t) := by
    rw [neg_one_smul]; rfl
  have hrh := restRate_pos (K.head i).1
  rcases S.withLeg_pieces _ _ (S.startsAt_tailArc i) a (TimedArc.mapsTo_one_sub ht) with
    ⟨p, hp, h⟩ | ⟨u, hu, hu0, hcu, hvu⟩
  · refine Or.inl ⟨p, Or.inr hp.symm, ?_⟩
    have harr : (K.label p.1).arrives p.2 = true := by
      have := (K.head i).2
      rw [hp] at this
      exact this
    rw [hc, hv]
    refine S.isPiece_congr h ?_
    simp [legSense, harr]
  · rcases S.withLeg_pieces _ _ (G.start_tail i) a (TimedArc.mapsTo_one_sub hu) with
      ⟨p, hp, h⟩ | ⟨v, hv', hv0, hcv, hvv⟩
    · refine Or.inl ⟨p, Or.inl hp.symm, ?_⟩
      have harr : (K.label p.1).arrives p.2 = false := by
        have := (K.tail i).2
        rw [hp] at this
        exact this
      rw [hc, hv, show (S.backArc i).curve a (1 - t) = _ from hcu,
        show (S.backArc i).velocity a (1 - t) = _ from hvu]
      simp only [TimedArc.reverse_curve, TimedArc.reverse_velocity, smul_smul, smul_neg,
        ← neg_smul, neg_mul, one_mul, neg_neg]
      refine S.isPiece_congr h ?_
      simp [legSense, harr, hrh]
    · refine Or.inr ⟨v, hv', fun p hp => hv0 p hp.symm, fun p hp h1 => hu0 p hp.symm ?_,
        hc.trans (hcu.trans hcv), restRate (K.head i).1 * restRate (K.tail i).1,
        mul_pos hrh (restRate_pos _), ?_⟩
      · by_contra hne
        obtain ⟨T, -, hcases⟩ := S.withLeg_cases (G.edge i) (K.tail i).1 (G.start_tail i) a
        have key : ∀ w ∈ Icc (0 : ℝ) 1,
            ((S.withLeg (G.edge i) (K.tail i).1 (G.start_tail i)).curve a w).1 =
              ((G.edge i).curve a 1).1 → w = restParam (K.tail i).1 1 := by
          intro w hw he
          rcases hcases w hw with ⟨q, -, σ, hσ, hq, -⟩ | ⟨z, hz, hzc, hwz⟩
          · exact absurd (hq.symm.trans he)
              (S.legPoint_ne_edge q a hσ i (right_mem_Icc.2 zero_le_one))
          · have := G.injOn a (x₁ := (Sum.inr i, z)) hz (x₂ := (Sum.inr i, 1))
              (right_mem_Icc.2 zero_le_one) ((congrArg Prod.fst hzc).symm.trans he)
            rw [hwz, (Prod.mk.inj this).2]
        have e1 := key (1 - u) (TimedArc.mapsTo_one_sub hu) (by rw [hcv, h1])
        rw [restParam_one] at e1
        exact hne (by linarith)
      · rw [hv, show (S.backArc i).velocity a (1 - t) = _ from hvu]
        simp only [TimedArc.reverse_velocity, smul_smul, smul_neg, ← neg_smul, neg_mul, one_mul,
          neg_neg]
        rw [show (S.tailArc i).velocity a (1 - u) = _ from hvv, smul_smul]

lemma restParam_mem (s : Stop K.label K.numBottom K.numTop) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    restParam s u ∈ Icc (0 : ℝ) 1 := by
  cases s with
  | inl p =>
    exact ⟨by simp only [restParam]; linarith [hu.1], by simp only [restParam]; linarith [hu.2]⟩
  | inr x => exact hu

lemma withLeg_restParam (f : TimedArc A) (s : Stop K.label K.numBottom K.numTop)
    (h : StartsAt G.centre G.shell G.bottom G.top f s) (a : A) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (S.withLeg f s h).curve a (restParam s u) = f.curve a u := by
  cases s with
  | inr x => rfl
  | inl p =>
    show TimedArc.joinCurve _ f a _ = _
    rw [TimedArc.joinCurve_of_ge (S.legData_arc_curve_one h) a
      (by simp only [restParam]; linarith [hu.1])]
    simp only [restParam]
    congr 1
    ring

lemma exists_withLeg_eq_legPoint (f : TimedArc A) (p : Σ c, (K.label c).Port)
    (h : StartsAt G.centre G.shell G.bottom G.top f (.inl p)) (a : A) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, ((S.withLeg f (.inl p) h).curve a t).1 = S.legPoint p a σ := by
  let D := S.legData h
  have hk := D.speed_pos a
  have hc : ContinuousOn (legTime (D.speed a)) (Icc 0 1) := fun τ hτ =>
    (hasDerivAt_legTime hk hτ).continuousAt.continuousWithinAt
  obtain ⟨τ, hτ, he⟩ := intermediate_value_Icc zero_le_one hc
    (by rw [legTime_zero, legTime_one]; exact hσ)
  refine ⟨τ / 2, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ?_⟩
  show (TimedArc.joinCurve D.arc f a (τ / 2)).1 = _
  rw [TimedArc.joinCurve_of_le a (by linarith [hτ.2]), show 2 * (τ / 2) = τ by ring, ← he]
  rfl

/-- Every point of an arc is on the continued arc. -/
theorem exists_fullArc_eq_edge (i : Fin K.numEdges) (a : A) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, (S.fullArc i).curve a t = (G.edge i).curve a u := by
  have h1 := TimedArc.mapsTo_one_sub (restParam_mem (K.tail i).1 hu)
  refine ⟨1 - restParam (K.head i).1 (1 - restParam (K.tail i).1 u),
    TimedArc.mapsTo_one_sub (restParam_mem _ h1), ?_⟩
  show (S.backArc i).curve a (1 - (1 - _)) = _
  rw [sub_sub_cancel, backArc, S.withLeg_restParam _ _ _ a h1]
  show (S.tailArc i).curve a (1 - (1 - _)) = _
  rw [sub_sub_cancel, tailArc, S.withLeg_restParam _ _ _ a hu]

/-- Every point of a leg is on a continued arc. -/
theorem exists_fullArc_eq_legPoint (p : Σ c, (K.label c).Port) (a : A) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ∃ i, (Sum.inl p = (K.tail i).1 ∨ Sum.inl p = (K.head i).1) ∧
      ∃ t ∈ Icc (0 : ℝ) 1, ((S.fullArc i).curve a t).1 = S.legPoint p a σ := by
  have key : ∀ (f : TimedArc A) (s : Stop K.label K.numBottom K.numTop)
      (h : StartsAt G.centre G.shell G.bottom G.top f s), s = .inl p →
      ∃ t ∈ Icc (0 : ℝ) 1, ((S.withLeg f s h).curve a t).1 = S.legPoint p a σ := by
    rintro f s h rfl
    exact S.exists_withLeg_eq_legPoint f p h a hσ
  by_cases hx : stopArrives K.bottom K.top (.inl p) = true
  · obtain ⟨i, hi⟩ := K.head.surjective ⟨_, hx⟩
    obtain ⟨t, ht, he⟩ := key _ _ (S.startsAt_tailArc i) (congrArg Subtype.val hi)
    refine ⟨i, Or.inr (congrArg Subtype.val hi).symm, 1 - t, TimedArc.mapsTo_one_sub ht, ?_⟩
    show ((S.backArc i).curve a (1 - (1 - t))).1 = _
    rwa [sub_sub_cancel]
  · obtain ⟨i, hi⟩ := K.tail.surjective ⟨_, by simpa using hx⟩
    obtain ⟨t, ht, he⟩ := key _ _ (G.start_tail i) (congrArg Subtype.val hi)
    have h1 := TimedArc.mapsTo_one_sub ht
    refine ⟨i, Or.inl (congrArg Subtype.val hi).symm, 1 - restParam (K.head i).1 (1 - t),
      TimedArc.mapsTo_one_sub (restParam_mem _ h1), ?_⟩
    show ((S.backArc i).curve a (1 - (1 - _))).1 = _
    rw [sub_sub_cancel, backArc, S.withLeg_restParam _ _ _ a h1]
    show ((S.tailArc i).curve a (1 - (1 - t))).1 = _
    rwa [sub_sub_cancel]

end Shelling

end CouponGraph

end Canon.Skein.RibbonLevel

end

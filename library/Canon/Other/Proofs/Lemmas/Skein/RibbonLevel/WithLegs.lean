import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.CouponGraph

/-!
# Arcs continued by legs to the centres of coupons

An arc that starts at a place of a square is preceded by the leg from the centre to this place,
through the shells of frames; it then starts at the centre, framed as a flat coupon.

## Main definitions

* `Canon.Skein.RibbonLevel.CouponGraph.Shelling.withLeg`: the continued arcs.

## Main statements

* `Canon.Skein.RibbonLevel.CouponGraph.Shelling.withLeg_cases`: their points.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {A : Type w} [TopologicalSpace A] {K : Strands κ Coupon}

lemma ne_zero_of_injective {L : ℝ × ℝ →L[ℝ] Point} (hL : Function.Injective L) {v : ℝ × ℝ}
    (hv : v ≠ 0) : L v ≠ 0 := fun h => hv (hL (h.trans (map_zero L).symm))

lemma apply_zero_mk (L : ℝ × ℝ →L[ℝ] Point) (k y : ℝ) : L (0, k * y) = k • L (0, y) := by
  rw [← map_smul]; simp

lemma apply_mk_zero (L : ℝ × ℝ →L[ℝ] Point) (e : ℝ) : L (e, 0) = e • L (1, 0) := by
  rw [← map_smul]; simp

namespace CouponGraph

variable (G : CouponGraph A K)

lemma centredPlace_snd_ne_zero (p : Σ c, (K.label c).Port) :
    ((0 : ℝ), (centredPlace (K.label p.1) p.2).2) ≠ 0 := fun h => by
  have := congrArg Prod.snd h
  simp only [centredPlace, Prod.snd_zero] at this
  split_ifs at this <;> norm_num at this

/-- The speed at which an arc leaves a place of a square. -/
def startSpeed (f : TimedArc A) (p : Σ c, (K.label c).Port) (a : A) : ℝ :=
  ‖f.velocity a 0‖ / ‖(G.shell p.1).squareDeriv a (centredPlace (K.label p.1) p.2)
    (0, (centredPlace (K.label p.1) p.2).2)‖

/-- The framing of an arc along the side where it starts. -/
def startFraming (f : TimedArc A) (p : Σ c, (K.label c).Port) (a : A) : ℝ :=
  frameSign ((K.label p.1).portEnd p.2) * (‖(f.curve a 0).2‖ /
    ‖(G.shell p.1).squareDeriv a (centredPlace (K.label p.1) p.2) (1, 0)‖)

variable {G} {f : TimedArc A} {p : Σ c, (K.label c).Port}

lemma startData (h : StartsAt G.centre G.shell G.bottom G.top f (.inl p)) (a : A) :
    0 < G.startSpeed f p a ∧ 0 < G.startFraming f p a * frameSign ((K.label p.1).portEnd p.2) ∧
      f.curve a 0 = (G.squarePoint p.1 a (centredPlace (K.label p.1) p.2),
        (G.shell p.1).squareDeriv a (centredPlace (K.label p.1) p.2) (G.startFraming f p a, 0)) ∧
      f.velocity a 0 = (G.shell p.1).squareDeriv a (centredPlace (K.label p.1) p.2)
        (0, G.startSpeed f p a * (centredPlace (K.label p.1) p.2).2) := by
  obtain ⟨k, e, hk, he, hc, hv⟩ := h a
  have hinj := (G.shell p.1).injective_squareDeriv a _ (centredPlace_mem (K.label p.1) p.2)
  have hn₁ : ‖(G.shell p.1).squareDeriv a (centredPlace (K.label p.1) p.2) (1, 0)‖ ≠ 0 :=
    norm_ne_zero_iff.2 (ne_zero_of_injective hinj (by simp))
  have hn₂ := norm_ne_zero_iff.2 (ne_zero_of_injective hinj (centredPlace_snd_ne_zero p))
  have hk' : G.startSpeed f p a = k := by
    rw [startSpeed, hv, apply_zero_mk, norm_smul, Real.norm_of_nonneg hk.le,
      mul_div_cancel_right₀ _ hn₂]
  have he' : G.startFraming f p a = e := by
    have h2 : (f.curve a 0).2 =
        e • (G.shell p.1).squareDeriv a (centredPlace (K.label p.1) p.2) (1, 0) := by
      rw [hc]; exact apply_mk_zero _ e
    rw [startFraming, h2, norm_smul, Real.norm_eq_abs, mul_div_cancel_right₀ _ hn₁]
    unfold frameSign at he ⊢
    split_ifs at he ⊢
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  rw [hk', he']
  exact ⟨hk, he, hc, hv⟩

lemma continuous_startSpeed (_h : StartsAt G.centre G.shell G.bottom G.top f (.inl p)) :
    Continuous (G.startSpeed f p) := by
  have hf : Continuous fun a => f.velocity a 0 :=
    f.continuous_velocity.comp_continuous (continuous_id.prodMk continuous_const)
      fun a => ⟨mem_univ _, by simp⟩
  have hD := (G.shell p.1).continuous_squareDeriv
  refine hf.norm.div (by fun_prop) fun a => norm_ne_zero_iff.2 (ne_zero_of_injective
    ((G.shell p.1).injective_squareDeriv a _ (centredPlace_mem _ _)) (centredPlace_snd_ne_zero p))

lemma continuous_startFraming (_h : StartsAt G.centre G.shell G.bottom G.top f (.inl p)) :
    Continuous (G.startFraming f p) := by
  have hf : Continuous fun a => f.curve a 0 :=
    f.continuous_curve.comp_continuous (continuous_id.prodMk continuous_const)
      fun a => ⟨mem_univ _, by simp⟩
  have hD := (G.shell p.1).continuous_squareDeriv
  refine continuous_const.mul (hf.snd.norm.div (by fun_prop) fun a => norm_ne_zero_iff.2
    (ne_zero_of_injective ((G.shell p.1).injective_squareDeriv a _ (centredPlace_mem _ _))
      (by simp)))

namespace Shelling

variable (S : G.Shelling)

/-- The leg to a place where arcs start. -/
def legData (h : StartsAt G.centre G.shell G.bottom G.top f (.inl p)) : LegData A where
  shell := G.shell p.1
  eps := S.eps p.1
  delta := S.delta p.1
  centre := G.centre p.1
  place := (centredPlace (K.label p.1) p.2).1
  upper := p.2.isRight
  speed := G.startSpeed f p
  framing := G.startFraming f p
  sign := frameSign ((K.label p.1).portEnd p.2)
  delta_pos := (S.isFine p.1).delta_pos
  eps_pos := (S.isFine p.1).eps_pos
  eps_lt := (S.isFine p.1).eps_lt
  place_lt := abs_centredPlace_lt _ _
  continuous_centre := G.continuous_centre p.1
  continuous_speed := continuous_startSpeed h
  speed_pos a := (startData h a).1
  continuous_framing := continuous_startFraming h
  sign_ne_zero := fun h0 => by
    have := frameSign_sq ((K.label p.1).portEnd p.2)
    simp [h0] at this
  framing_sign a := (startData h a).2.1
  isFlat_start a := by
    obtain ⟨x, y, hx, -, he⟩ := G.isFlat p.1 a
    simpa [he] using hx

lemma legData_arc_curve_one (h : StartsAt G.centre G.shell G.bottom G.top f (.inl p)) (a : A) :
    (S.legData h).arc.curve a 1 = f.curve a 0 := by
  rw [LegData.arc_curve_one, (startData h a).2.2.1]
  rfl

lemma legData_arc_velocity_one (h : StartsAt G.centre G.shell G.bottom G.top f (.inl p)) (a : A) :
    (S.legData h).arc.velocity a 1 = f.velocity a 0 := by
  rw [LegData.arc_velocity_one, (startData h a).2.2.2]
  rfl

/-- A point of the leg to a place, at a height parameter. -/
def legPoint (p : Σ c, (K.label c).Port) (a : A) (σ : ℝ) : Point :=
  G.centre p.1 a + (G.shell p.1).map (S.delta p.1) (S.eps p.1) a
    ((centredPlace (K.label p.1) p.2).1 * (σ * (2 - σ)), σ * (centredPlace (K.label p.1) p.2).2)

lemma legPoint_zero (p : Σ c, (K.label c).Port) (a : A) :
    S.legPoint p a 0 = G.centre p.1 a := by
  simp [legPoint, ← Prod.zero_eq_mk, ShellData.map_zero]

/-- The arcs continued by the legs to their stop, if this is on a coupon. -/
def withLeg (f : TimedArc A) : (s : Stop K.label K.numBottom K.numTop) →
    StartsAt G.centre G.shell G.bottom G.top f s → TimedArc A
  | .inl _, h => (S.legData h).arc.join f (S.legData_arc_curve_one h) (S.legData_arc_velocity_one h)
  | .inr _, _ => f

/-- The parameter of a point of an arc in the continued arc. -/
def restParam : Stop K.label K.numBottom K.numTop → ℝ → ℝ
  | .inl _, u => (u + 1) / 2
  | .inr _, u => u

/-- The factor by which a continued arc is faster. -/
def restRate : Stop K.label K.numBottom K.numTop → ℝ
  | .inl _ => 2
  | .inr _ => 1

lemma restRate_pos (s : Stop K.label K.numBottom K.numTop) : 0 < restRate s := by
  cases s <;> simp [restRate]

lemma withLeg_one (f : TimedArc A) (s : Stop K.label K.numBottom K.numTop)
    (h : StartsAt G.centre G.shell G.bottom G.top f s) (a : A) :
    (S.withLeg f s h).curve a 1 = f.curve a 1 ∧
      (S.withLeg f s h).velocity a 1 = restRate s • f.velocity a 1 := by
  cases s with
  | inr x => simp [withLeg, restRate]
  | inl p => norm_num [withLeg, restRate, TimedArc.join, TimedArc.joinCurve, TimedArc.joinVelocity]

/-- The points of continued arcs: those of the leg, short of the place, and those of the arc,
each at one parameter. -/
lemma withLeg_cases (f : TimedArc A) (s : Stop K.label K.numBottom K.numTop)
    (h : StartsAt G.centre G.shell G.bottom G.top f s) (a : A) :
    ∃ T : ℝ → ℝ, T 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (∃ p, s = .inl p ∧ ∃ σ ∈ Ico (0 : ℝ) 1,
        ((S.withLeg f s h).curve a t).1 = S.legPoint p a σ ∧ t = T σ) ∨
      ∃ u ∈ Icc (0 : ℝ) 1,
        (S.withLeg f s h).curve a t = f.curve a u ∧ t = restParam s u := by
  cases s with
  | inr x => exact ⟨id, rfl, fun t ht => Or.inr ⟨t, ht, rfl, rfl⟩⟩
  | inl p =>
    let D := S.legData h
    have hk := D.speed_pos a
    refine ⟨fun σ => Function.invFunOn (legTime (D.speed a)) (Icc 0 1) σ / 2, ?_, fun t ht => ?_⟩
    · have h0 : legTime (D.speed a) 0 = 0 := legTime_zero
      have := Function.invFunOn_pos (f := legTime (D.speed a)) (b := 0)
        ⟨0, left_mem_Icc.2 zero_le_one, h0⟩
      simp [legTime_injOn hk this.1 (left_mem_Icc.2 zero_le_one) (this.2.trans h0.symm)]
    rcases lt_or_ge t (1 / 2) with hlt | hge
    · left
      have hτ : 2 * t ∈ Ico (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      have hτ' := Ico_subset_Icc_self hτ
      refine ⟨p, rfl, legTime (D.speed a) (2 * t), ⟨(legTime_mem hk hτ').1, ?_⟩, ?_, ?_⟩
      · refine (legTime_mem hk hτ').2.lt_of_ne fun he => hτ.2.ne ?_
        exact legTime_injOn hk hτ' (right_mem_Icc.2 zero_le_one) (he.trans legTime_one.symm)
      · show (TimedArc.joinCurve D.arc f a t).1 = _
        rw [TimedArc.joinCurve_of_le a hlt.le]
        rfl
      · show t = Function.invFunOn (legTime (D.speed a)) (Icc 0 1) (legTime (D.speed a) (2 * t)) / 2
        rw [(legTime_injOn hk).leftInvOn_invFunOn hτ']
        ring
    · right
      exact ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩,
        TimedArc.joinCurve_of_ge (S.legData_arc_curve_one h) a hge, by simp [restParam]⟩

/-- Continued arcs keep their framings nowhere tangent. -/
lemma withLeg_independent (f : TimedArc A) (s : Stop K.label K.numBottom K.numTop)
    (h : StartsAt G.centre G.shell G.bottom G.top f s) (a : A)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![f.velocity a t, (f.curve a t).2])
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![(S.withLeg f s h).velocity a t, ((S.withLeg f s h).curve a t).2] := by
  have hsm : ∀ {v x : Point}, LinearIndependent ℝ ![v, x] →
      LinearIndependent ℝ ![(2 : ℝ) • v, x] := fun {v x} hv =>
    LinearIndependent.pair_iff.2 fun r w hrw => by
      rw [smul_smul] at hrw
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hv _ _ hrw
      exact ⟨by linarith, h2⟩
  cases s with
  | inr x => exact hf t ht
  | inl p =>
    rcases le_or_gt t (1 / 2) with hle | hgt
    · show LinearIndependent ℝ ![TimedArc.joinVelocity _ f a t, (TimedArc.joinCurve _ f a t).2]
      rw [TimedArc.joinVelocity_of_le a hle, TimedArc.joinCurve_of_le a hle]
      exact hsm ((S.legData h).arc_independent (S.isFine p.1) a
        ⟨by linarith [ht.1], by linarith⟩)
    · show LinearIndependent ℝ ![TimedArc.joinVelocity _ f a t, (TimedArc.joinCurve _ f a t).2]
      rw [TimedArc.joinVelocity_of_ge (S.legData_arc_velocity_one h) a hgt.le,
        TimedArc.joinCurve_of_ge (S.legData_arc_curve_one h) a hgt.le]
      exact hsm (hf _ ⟨by linarith, by linarith [ht.2]⟩)

/-- An arc continued at its beginning still starts at its other end where it did. -/
lemma startsAt_reverse_withLeg (f : TimedArc A) (s s' : Stop K.label K.numBottom K.numTop)
    (h : StartsAt G.centre G.shell G.bottom G.top f s)
    (h' : StartsAt G.centre G.shell G.bottom G.top f.reverse s') :
    StartsAt G.centre G.shell G.bottom G.top (S.withLeg f s h).reverse s' := by
  have hpos := restRate_pos s
  have hc : ∀ a, (S.withLeg f s h).reverse.curve a 0 = f.reverse.curve a 0 := fun a => by
    simpa using (S.withLeg_one f s h a).1
  have hv : ∀ a, (S.withLeg f s h).reverse.velocity a 0 = restRate s • f.reverse.velocity a 0 :=
    fun a => by simpa using (S.withLeg_one f s h a).2
  cases s' with
  | inr x =>
    intro a
    refine ⟨(hc a).trans (h' a).1, ?_⟩
    rw [hv, PiLp.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_pos hpos (h' a).2
  | inl p =>
    intro a
    obtain ⟨k, e, hk, he, hc', hv'⟩ := h' a
    refine ⟨restRate s * k, e, mul_pos hpos hk, he, (hc a).trans hc', ?_⟩
    rw [hv, hv', mul_assoc, apply_zero_mk _ (restRate s)]

/-- A continued arc starts at the centre of its coupon, framed as a flat coupon. -/
lemma withLeg_zero_coupon (f : TimedArc A) (p : Σ c, (K.label c).Port)
    (h : StartsAt G.centre G.shell G.bottom G.top f (.inl p)) (a : A) :
    (S.withLeg f (.inl p) h).curve a 0 =
        (G.centre p.1 a, !₂[frameSign ((K.label p.1).portEnd p.2), 0, 0]) ∧
      ∃ r : ℝ, 0 < r ∧ (S.withLeg f (.inl p) h).velocity a 0 =
        r • !₂[2 * (centredPlace (K.label p.1) p.2).1 * ((G.shell p.1).frame a 0).1 0,
          (centredPlace (K.label p.1) p.2).2 * ((G.shell p.1).frame a 0).2 1, 0] := by
  obtain ⟨x, y, hx, hy, he⟩ := G.isFlat p.1 a
  constructor
  · show TimedArc.joinCurve _ f a 0 = _
    rw [TimedArc.joinCurve_of_le a (by norm_num), mul_zero, LegData.arc_curve_zero]
    refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp [legData, he, frameMap, hx.ne']
  · refine ⟨2 * (G.startSpeed f p a)⁻¹, mul_pos two_pos (inv_pos.2 (startData h a).1), ?_⟩
    show TimedArc.joinVelocity _ f a 0 = _
    rw [TimedArc.joinVelocity_of_le a (by norm_num), mul_zero, LegData.arc_velocity_zero]
    ext i; fin_cases i <;>
      simp [legData, he, frameMap, LegData.side, centredPlace] <;> split_ifs <;> simp <;> ring

end Shelling

end CouponGraph

end Canon.Skein.RibbonLevel

end

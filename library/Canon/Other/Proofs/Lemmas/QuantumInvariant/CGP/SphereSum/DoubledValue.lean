import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.SphereFormula
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.CouponShift
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.CouponSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.PairTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumPosition
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StackedCoupons

/-!
# The value of two coupons with radial legs

The sphere that shows about its two poles the coupons with radial legs of `f` and `g` is, after
the shift of the second coupon, the image of a drawing of `g` followed by `f` in space. So its
value is the modified trace of `f ≫ g`.

## Main results

* `Canon.ColouredTriple.exists_value_eq_typicalTrace_couponPicture`,
  `Canon.ColouredTriple.eq_typicalTrace_couponPicture`
* `Canon.ColouredTriple.IsSphereSum.mul_eq_typicalTrace_mul`
* `Canon.ColouredTriple.exists_mul_eq_modifiedDim_mul_pair`
-/

noncomputable section

open CategoryTheory Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

open Skein

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma differentiable_ballBox : Differentiable ℝ ballBox := by
  obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
  exact hΦ ▸ (Φ.smooth_at 1).differentiable (by simp)

private lemma injective_fderiv_ballBox (w : E3) : Injective (fderiv ℝ ballBox w) := by
  obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
  have e := ((Φ.smooth_inv_at 1).differentiable (by simp) _).hasFDerivAt.comp w
    ((Φ.smooth_at 1).differentiable (by simp) w).hasFDerivAt |>.unique
      ((funext (Φ.left_inv 1) : Φ.invFun 1 ∘ Φ.toFun 1 = id) ▸ hasFDerivAt_id w)
  rw [← hΦ]
  exact LeftInverse.injective fun u => DFunLike.congr_fun e u

private lemma injective_ballBox : Injective ballBox := by
  obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
  exact hΦ ▸ Φ.injective_at 1

/-- The framing of a leg and its direction in the coordinates of the box. -/
private lemma exists_leg_vectors (up : Bool) {x σ s c : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hs : 22 / 25 ≤ s) (hc : 0 < c * σ * -leftSign up) :
    ∃ a b b' : ℝ, 0 < a * leftSign up ∧ 0 < b' * -leftSign up ∧
      fderiv ℝ ballBox !₂[x, σ * (5 * s / 11), 0] !₂[a, b, 0] =
        couponLegFraming up !₂[x, σ, 0] s ∧
      fderiv ℝ ballBox !₂[x, σ * (5 * s / 11), 0] !₂[0, b', 0] = c • !₂[x, σ, 0] := by
  set k := (1 + ‖(!₂[x, σ, 0] : E3)‖) / ‖(!₂[x, σ, 0] : E3)‖
  set B := legBend (‖s • (!₂[x, σ, 0] : E3)‖ ^ 2 / (‖s • (!₂[x, σ, 0] : E3)‖ ^ 2 + 4))
  have hk : 0 < k := div_pos (by positivity) (norm_pos_iff.2 fun e => by
    have := congrArg (fun w : E3 => w 1) e
    rcases hσ with rfl | rfl <;> simp at this)
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs0 : 0 < s := by linarith
  have hls : 0 < leftSign up * leftSign up := mul_self_pos.2 (leftSign_ne_zero up)
  have hB : 0 ≤ x ^ 2 * B := mul_nonneg (sq_nonneg x) (legBend_nonneg _)
  refine ⟨leftSign up * k * (1 + x ^ 2 * B), -(5 / 11 * (leftSign up * s * k) * (σ * x * B)),
    5 / 11 * (c * σ), ?_, by nlinarith, ?_, ?_⟩
  · calc (0 : ℝ) < leftSign up * leftSign up * (k * (1 + x ^ 2 * B)) :=
        mul_pos hls (mul_pos hk (by linarith))
      _ = _ := by ring
  · have e : couponLegFraming up !₂[x, σ, 0] s =
        (leftSign up * s * k) • (!₂[1, -(σ * x * B), 0] : E3) := by
      simp [couponLegFraming, k, B]
    rw [fderiv_ballBox_leg x hσ (by linarith), e]
    clear_value k B
    ext i
    fin_cases i <;> simp
    · linear_combination -(leftSign up * k * s * x ^ 2 * B) * hσ2
    · ring
  · rw [fderiv_ballBox_leg x hσ (by linarith)]
    ext i
    fin_cases i <;> simp <;> field_simp
    linear_combination c * x * hσ2

/-- Two maps that agree along two families in the plane carry their velocities alike. -/
private lemma mfderiv_eq_of_eventuallyEq_comp {F k : E3 → SphereThree} {ι κ : ℝ × ℝ → E3}
    {q : ℝ × ℝ} {L M : ℝ × ℝ →L[ℝ] E3} (he : F ∘ ι =ᶠ[𝓝 q] k ∘ κ) (hι : HasFDerivAt ι L q)
    (hκ : HasFDerivAt κ M q) (hF : MDifferentiableAt (𝓡 3) (𝓡 3) F (ι q))
    (hk : MDifferentiableAt (𝓡 3) (𝓡 3) k (κ q)) (u : ℝ × ℝ) :
    (mfderiv (𝓡 3) (𝓡 3) F (ι q) (L u) : E3) = mfderiv (𝓡 3) (𝓡 3) k (κ q) (M u) :=
  DFunLike.congr_fun (hasMFDerivAt_unique
    ((hF.hasMFDerivAt.comp q hι.hasMFDerivAt).congr_of_eventuallyEq he.symm)
    (hk.hasMFDerivAt.comp q hκ.hasMFDerivAt)) u

private lemma legDirection_inl {V : Type*}
    {Coupon : List (TangleEnd V) → List (TangleEnd V) → Type*}
    {t : List (TangleEnd V)} (f : Coupon t []) (j : Fin t.length) :
    legDirection (CouponLabel.portPoint (⟨t, [], f⟩ : CouponLabel V Coupon) (.inl j)) =
      !₂[radialPlace t.length j, -1, 0] := by
  simp [legDirection, CouponLabel.portPoint, radialPlace]

private lemma legDirection_inr {V : Type*}
    {Coupon : List (TangleEnd V) → List (TangleEnd V) → Type*}
    {t : List (TangleEnd V)} (g : Coupon [] t) (j : Fin t.length) :
    legDirection (CouponLabel.portPoint (⟨[], t, g⟩ : CouponLabel V Coupon) (.inr j)) =
      !₂[radialPlace t.length j, 1, 0] := by
  simp [legDirection, CouponLabel.portPoint, radialPlace]
  norm_num

private lemma mdifferentiableAt_toSphereThree (w : E3) :
    MDifferentiableAt (𝓡 3) (𝓡 3) toSphereThree w :=
  contMDiff_toSphereThree.mdifferentiableAt (by simp)

private lemma mdifferentiableAt_turnChart (w : E3) :
    MDifferentiableAt (𝓡 3) (𝓡 3) turnChart w :=
  (isLocalDiffeomorph_turnChart w).mdifferentiableAt (by simp)

private lemma mfderiv_comp_ballBox {k : E3 → SphereThree} (z u : E3)
    (hk : MDifferentiableAt (𝓡 3) (𝓡 3) k (ballBox z)) :
    (mfderiv (𝓡 3) (𝓡 3) (k ∘ ballBox) z u : E3) =
      mfderiv (𝓡 3) (𝓡 3) k (ballBox z) (fderiv ℝ ballBox z u) := by
  rw [mfderiv_comp z hk (differentiable_ballBox z).mdifferentiableAt, ← mfderiv_eq_fderiv]
  rfl

/-- The box, seen in the sphere after the shift `D`. -/
private def shiftedBox (D : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree) : E3 → SphereThree :=
  D ∘ toSphereThree ∘ ballBox

private lemma injective_shiftedBox (D : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree) :
    Injective (shiftedBox D) :=
  D.injective.comp (toSphereThree_injective.comp injective_ballBox)

private lemma mdifferentiableAt_shiftedBox (D : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree) (z : E3) :
    MDifferentiableAt (𝓡 3) (𝓡 3) (shiftedBox D) z :=
  (D.mdifferentiable (by simp) _).comp z
    ((mdifferentiableAt_toSphereThree _).comp z (differentiable_ballBox z).mdifferentiableAt)

private lemma injective_mfderiv_shiftedBox (D : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree) (z : E3) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (shiftedBox D) z) := by
  rw [shiftedBox, mfderiv_comp z (D.mdifferentiable (by simp) _)
    ((mdifferentiableAt_toSphereThree _).comp z (differentiable_ballBox z).mdifferentiableAt)]
  exact (bijective_differential (D.isLocalDiffeomorph _) (by simp)).1.comp fun u w e =>
    injective_fderiv_ballBox z (mfderiv_toSphereThree_injective _
      ((mfderiv_comp_ballBox z u (mdifferentiableAt_toSphereThree _)).symm.trans
        (e.trans (mfderiv_comp_ballBox z w (mdifferentiableAt_toSphereThree _)))))

private lemma norm_smul_leg (x : ℝ) {σ s : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ‖s • (!₂[x, σ, 0] : E3)‖ ^ 2 = s ^ 2 * (1 + x ^ 2) := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  rcases hσ with rfl | rfl <;> simp <;> left <;> ring

private lemma ballBox_eq_smul_leg (x : ℝ) {σ s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : 22 / 25 ≤ s) :
    ballBox !₂[x, σ * (5 * s / 11), 0] = s • !₂[x, σ, 0] := by
  rw [ballBox_leg x hσ (by linarith)]
  congr 1
  ring

/-- The sphere is covered by the image of a small ball and the ball about the pole. -/
private lemma exists_norm_lt_or_turnChart (y : SphereThree) :
    (∃ v : E3, ‖v‖ < 21 / 20 ∧ toSphereThree v = y) ∨
      ∃ v ∈ ball (0 : E3) 4, turnChart v = y := by
  rcases eq_or_ne y SphereThree.northPole with rfl | hy
  · exact .inr ⟨0, by simp, turnChart_zero⟩
  rcases lt_or_ge ‖ofSphereThree y‖ (21 / 20) with h | h
  · exact .inl ⟨_, h, toSphereThree_ofSphereThree hy⟩
  · refine .inr ⟨sphereTurn (ofSphereThree y), ?_,
      (toSphereThree_eq_turnChart (by linarith)).1.symm.trans (toSphereThree_ofSphereThree hy)⟩
    rw [mem_ball_zero_iff, norm_sphereTurn, div_lt_iff₀ (by linarith)]
    linarith

section Shift

variable {D : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree} {η : ℝ × ℝ → ℝ}
  (hfix : ∀ v : E3, ‖v‖ < 21 / 20 → D (toSphereThree v) = toSphereThree v)
  (hflat : ∀ x y, |x| ≤ 1 / 20 → y ∈ Icc (-(2 / 5) : ℝ) (2 / 5) → η (x, y) = y / 4 - 7 / 10)
  (hη : ∀ x y, |x| ≤ 1 / 20 → y ∈ Ico (-(2 / 5) : ℝ) (19 / 10) →
    DifferentiableAt ℝ η (x, y) ∧ 0 < fderiv ℝ η (x, y) (0, 1) ∧
    η (x, y) ∈ Icc (-(4 / 5) : ℝ) (-(3 / 8)) ∧
    ∀ᶠ q in 𝓝 (x, y), D (toSphereThree (ballBox !₂[q.1, η q, 0])) =
      turnChart (ballBox !₂[q.1, q.2, 0]))

include hfix hflat hη in
/-- The heights of the legs about the pole after the shift. -/
private lemma legUpper {x s : ℝ} (hx : |x| ≤ 1 / 20) (hs : 22 / 25 ≤ s)
    (hn : ‖s • (!₂[x, 1, 0] : E3)‖ ≤ 4) :
    η (x, 5 * s / 11) ∈ Icc (-(3 / 5) : ℝ) (-(2 / 5)) ∧
      shiftedBox D !₂[x, η (x, 5 * s / 11), 0] = turnChart (s • !₂[x, 1, 0]) := by
  have hs4 : s ≤ 4 := by
    nlinarith [norm_smul_leg x (s := s) (Or.inl rfl), sq_nonneg (x), norm_nonneg
      (s • (!₂[x, 1, 0] : E3))]
  have hmem : ∀ τ ∈ Icc (2 / 5 : ℝ) (5 * s / 11), τ ∈ Ico (-(2 / 5) : ℝ) (19 / 10) := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hτ : 5 * s / 11 ∈ Icc (2 / 5 : ℝ) (5 * s / 11) := ⟨by linarith, le_rfl⟩
  have hcont : ContinuousOn (fun τ => η (x, τ)) (Icc (2 / 5) (5 * s / 11)) := fun τ h =>
    ((hη _ τ hx (hmem τ h)).1.continuousAt.comp (f := fun τ => (x, τ))
      (by fun_prop)).continuousWithinAt
  have hm : StrictMonoOn (fun τ => η (x, τ)) (Icc (2 / 5) (5 * s / 11)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun τ hi => ?_
    obtain ⟨hd, hp, -⟩ := hη _ τ hx (hmem τ (interior_subset hi))
    rw [show deriv (fun τ => η (x, τ)) τ = fderiv ℝ η (x, τ) (0, 1) from
      (hd.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_const τ (x)).prodMk
        (hasDerivAt_id τ))).deriv]
    exact hp
  obtain ⟨-, -, hb, hev⟩ := hη _ _ hx (hmem _ hτ)
  have hF : shiftedBox D !₂[x, η (x, 5 * s / 11), 0] = turnChart (s • !₂[x, 1, 0]) := by
    rw [← ballBox_eq_smul_leg x (Or.inl rfl) hs, one_mul]
    exact hev.self_of_nhds
  refine ⟨⟨?_, ?_⟩, hF⟩
  · have := hm.monotoneOn ⟨le_rfl, hτ.1⟩ hτ hτ.1
    rw [hflat _ _ hx ⟨by norm_num, le_rfl⟩] at this
    linarith
  · by_contra hgt
    set y := η (x, 5 * s / 11)
    have hb0 : ballBox (!₂[x, y, 0] : E3) = (11 / 5 * -y) • !₂[x, -1, 0] := by
      rw [← ballBox_leg (x) (σ := -1) (Or.inr rfl) (τ := -y) (by linarith [hb.2])]
      simp
    have hlt : ‖ballBox (!₂[x, y, 0] : E3)‖ < 1 := by
      rw [hb0]
      nlinarith [norm_smul_leg x (s := 11 / 5 * -y) (Or.inr rfl),
        norm_nonneg ((11 / 5 * -y) • (!₂[x, -1, 0] : E3)), abs_le.1 hx, sq_abs (x),
        mul_self_le_mul_self (show 0 ≤ 11 / 5 * -y by linarith [hb.2])
          (show 11 / 5 * -y ≤ 22 / 25 by linarith [not_le.1 hgt])]
    have hne : s • (!₂[x, 1, 0] : E3) ≠ 0 := fun e => by
      have := norm_smul_leg x (s := s) (Or.inl rfl)
      rw [e, norm_zero] at this
      nlinarith [sq_nonneg (x)]
    rw [turnChart_eq hne, show shiftedBox D !₂[x, y, 0] = _ from hfix _ (by linarith)] at hF
    have := congrArg norm (toSphereThree_injective hF)
    rw [norm_sphereTurn] at this
    rw [this, div_lt_one (norm_pos_iff.2 hne)] at hlt
    linarith

include hfix in
/-- The legs about the origin up to the radius `21/20`. -/
private lemma legLower {x s : ℝ} (hs : 22 / 25 ≤ s) (hn : ‖s • (!₂[x, -1, 0] : E3)‖ < 21 / 20) :
    -(5 * s / 11) ∈ Icc (-(3 / 5) : ℝ) (-(2 / 5)) ∧
      shiftedBox D !₂[x, -(5 * s / 11), 0] = toSphereThree (s • !₂[x, -1, 0]) := by
  have hs' : s < 21 / 20 := by
    nlinarith [norm_smul_leg x (s := s) (Or.inr rfl), sq_nonneg x, norm_nonneg
      (s • (!₂[x, -1, 0] : E3))]
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have e := ballBox_eq_smul_leg x (σ := -1) (Or.inr rfl) hs
  rw [neg_one_mul] at e
  show D (toSphereThree (ballBox _)) = _
  rw [e, hfix _ hn]

section Drawing

universe u v

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {t : List (TangleEnd V)} {f : CouponColour V t []} {g : CouponColour V [] t}
  {S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) E3}
  {T : EmbeddedRibbonGraph V (CouponColour V) (𝓡 3) SphereThree}
  (hS : (RibbonPicture.ofGraph S.1).map (shiftedBox D) = RibbonPicture.ofGraph T)
  (hin : (RibbonPicture.ofGraph T).restrict (toSphereThree '' ball 0 4) =
    ((couponPicture ⟨t, [], f⟩).restrict (ball 0 4)).map toSphereThree)
  (hout : (RibbonPicture.ofGraph T).restrict (turnChart '' ball 0 4) =
    ((couponPicture ⟨[], t, g⟩).restrict (ball 0 4)).map turnChart)

include hfix hflat hη hS hin hout

/-- Every ribbon of a graph that is carried onto the two coupons lies on one of the segments,
framed to the left and with the end of the segment. -/
private lemma exists_segment {d : RibbonPoint V (𝓡 3) E3}
    (hd : d ∈ (RibbonPicture.ofGraph S.1).ribbons) :
    ∃ (j : Fin t.length) (y : ℝ), y ∈ Icc (-(3 / 5) : ℝ) (-(2 / 5)) ∧
      d.framed.proj = !₂[radialPlace t.length j, y, 0] ∧ IsFramedLeft d ∧
      RibbonTangle.IsEnd d (t.get j) := by
  set F := shiftedBox D
  set X := radialPlace t.length
  have hX : ∀ j, |X j| ≤ 1 / 20 := fun j => (abs_radialPlace_lt _ j).le
  have hdp : d.direction.proj = d.framed.proj := RibbonPicture.direction_proj S.1 d hd
  have hdT : (tangentMap (𝓡 3) (𝓡 3) F d.framed, tangentMap (𝓡 3) (𝓡 3) F d.direction,
      d.colour) ∈ (RibbonPicture.ofGraph T).ribbons :=
    (congrArg RibbonPicture.ribbons hS).subset ⟨d, hd, rfl⟩
  have fin : ∀ (j : Fin t.length) (y a b d1 : ℝ), y ∈ Icc (-(3 / 5) : ℝ) (-(2 / 5)) →
      0 < a * leftSign (t.get j).2 → 0 < d1 * -leftSign (t.get j).2 →
      d.framed.proj = !₂[X j, y, 0] → (d.framed.2 : E3) = !₂[a, b, 0] →
      (d.direction.2 : E3) = !₂[0, d1, 0] → d.colour = (t.get j).1 →
      ∃ (j : Fin t.length) (y : ℝ), y ∈ Icc (-(3 / 5) : ℝ) (-(2 / 5)) ∧
        d.framed.proj = !₂[X j, y, 0] ∧ IsFramedLeft d ∧ RibbonTangle.IsEnd d (t.get j) :=
    fun j y a b d1 hy ha hd1 hp hv hw hcol => by
      refine ⟨j, y, hy, hp, ⟨?_, ?_⟩, hcol, ?_⟩
      · simp [coord, hv]
      · cases hk : (t.get j).2 <;> rw [hk] at ha hd1 <;>
          simp [leftSign, coord, hv, hw] at ha hd1 ⊢ <;> nlinarith
      · cases hk : (t.get j).2 <;> rw [hk] at hd1 <;>
          simp [leftSign, coord, hw] at hd1 ⊢ <;> linarith
  rcases exists_norm_lt_or_turnChart (F d.framed.proj) with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
  · obtain ⟨d', ⟨hd', -⟩, he⟩ := (congrArg RibbonPicture.ribbons hin).subset
      ⟨hdT, v, mem_ball_zero_iff.2 (by linarith), e⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    obtain ⟨p, s, c, hs, hn, hc, rfl⟩ := hd'
    obtain j | j := p
    swap
    · exact j.elim0
    rw [legDirection_inl] at h1 h2 hn
    simp only [CouponLabel.portPoint, CouponLabel.portEnd, Sum.elim_inl] at hc h3
    have hp := congrArg Bundle.TotalSpace.proj h1
    simp only [tangentMap_proj] at hp
    have hn' : ‖s • (!₂[X j, -1, 0] : E3)‖ < 21 / 20 := by
      rwa [toSphereThree_injective (hp.trans e.symm : toSphereThree _ = toSphereThree v)]
    obtain ⟨hy, hF⟩ := legLower hfix (x := X j) hs hn'
    have hz : d.framed.proj = !₂[X j, -(5 * s / 11), 0] :=
      injective_shiftedBox D (hp.symm.trans hF.symm)
    obtain ⟨a, b, b', ha, hb', hfa, hfc⟩ := exists_leg_vectors (t.get j).2 (x := X j) (σ := -1)
      (c := c) (Or.inr rfl) hs (by simpa using hc)
    rw [neg_one_mul] at hfa hfc
    have hbz : ballBox (!₂[X j, -(5 * s / 11), 0] : E3) = s • !₂[X j, -1, 0] := by
      have := ballBox_eq_smul_leg (X j) (σ := -1) (Or.inr rfl) hs
      rwa [neg_one_mul] at this
    have hgerm : F =ᶠ[𝓝 (!₂[X j, -(5 * s / 11), 0] : E3)] toSphereThree ∘ ballBox := by
      filter_upwards [((differentiable_ballBox _).continuousAt.norm.eventually_lt_const
        (show ‖ballBox (!₂[X j, -(5 * s / 11), 0] : E3)‖ < 21 / 20 by rw [hbz]; exact hn'))]
        with w hw using hfix _ hw
    have key : ∀ {q : TangentBundle (𝓡 3) E3} {u w : E3}, q.proj = !₂[X j, -(5 * s / 11), 0] →
        fderiv ℝ ballBox !₂[X j, -(5 * s / 11), 0] w = u →
        tangentMap (𝓡 3) (𝓡 3) toSphereThree ⟨s • !₂[X j, -1, 0], u⟩ =
          tangentMap (𝓡 3) (𝓡 3) F q → (q.2 : E3) = w := by
      rintro ⟨z, q⟩ u w rfl hu hq
      have h := congrArg (fun r : TangentBundle (𝓡 3) SphereThree => (r.2 : E3)) hq
      simp only [tangentMap_snd] at h
      refine injective_mfderiv_shiftedBox D _ (h.symm.trans ?_)
      rw [hgerm.mfderiv_eq, ← hbz, ← hu]
      exact (mfderiv_comp_ballBox _ w (mdifferentiableAt_toSphereThree _)).symm
    refine fin j _ a b b' hy ha hb' hz (key hz hfa h1) (key (hdp.trans hz) hfc h2) h3.symm
  · obtain ⟨d', ⟨hd', hball⟩, he⟩ := (congrArg RibbonPicture.ribbons hout).subset ⟨hdT, v, hv, e⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    obtain ⟨p, s, c, hs, hn, hc, rfl⟩ := hd'
    obtain j | j := p
    · exact j.elim0
    rw [legDirection_inr] at h1 h2 hn
    simp only [CouponLabel.portPoint, CouponLabel.portEnd, Sum.elim_inr] at hc h3
    have hp := congrArg Bundle.TotalSpace.proj h1
    simp only [tangentMap_proj] at hp
    obtain ⟨hy, hF⟩ := legUpper hfix hflat hη (hX j) hs hn
    set τ := 5 * s / 11 with hτdef
    have hz : d.framed.proj = !₂[X j, η (X j, τ), 0] :=
      injective_shiftedBox D (hp.symm.trans hF.symm)
    have hs4 : s ≤ 4 := by
      nlinarith [norm_smul_leg (X j) (s := s) (Or.inl rfl), sq_nonneg (X j), norm_nonneg
        (s • (!₂[X j, 1, 0] : E3))]
    obtain ⟨hd1, hd2, -, hev⟩ := hη (X j) τ (hX j)
      ⟨by rw [hτdef]; linarith, by rw [hτdef]; linarith⟩
    obtain ⟨a, b, b', ha, hb', hfa, hfc⟩ := exists_leg_vectors (t.get j).2 (x := X j) (σ := 1)
      (c := c) (Or.inl rfl) hs (by norm_num at hc ⊢; exact hc)
    rw [one_mul] at hfa hfc
    have hbz : ballBox (!₂[X j, τ, 0] : E3) = s • !₂[X j, 1, 0] := by
      have := ballBox_eq_smul_leg (X j) (σ := 1) (Or.inl rfl) hs
      rwa [one_mul] at this
    set e0 : ℝ →L[ℝ] E3 :=
      ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1)
    set e1 : ℝ →L[ℝ] E3 :=
      ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 1 1)
    set ι : ℝ × ℝ → E3 := fun q => !₂[q.1, η q, 0]
    set κ : ℝ × ℝ → E3 := fun q => !₂[q.1, q.2, 0]
    have heq : ∀ a b : ℝ, (!₂[a, b, 0] : E3) = e0 a + e1 b := fun a b => by
      ext i
      fin_cases i <;> simp [e0, e1]
    have hι : HasFDerivAt ι (e0.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        e1.comp (fderiv ℝ η (X j, τ))) (X j, τ) := by
      rw [show ι = fun q => e0 q.1 + e1 (η q) from funext fun q => heq _ _]
      exact (e0.hasFDerivAt.comp (X j, τ) hasFDerivAt_fst).add
        (e1.hasFDerivAt.comp (X j, τ) hd1.hasFDerivAt)
    have hκ : HasFDerivAt κ (e0.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        e1.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) (X j, τ) := by
      rw [show κ = fun q => e0 q.1 + e1 q.2 from funext fun q => heq _ _]
      exact (e0.hasFDerivAt.comp (X j, τ) hasFDerivAt_fst).add
        (e1.hasFDerivAt.comp (X j, τ) hasFDerivAt_snd)
    have key : ∀ {q : TangentBundle (𝓡 3) E3} {u : E3} {a b : ℝ},
        q.proj = !₂[X j, η (X j, τ), 0] → fderiv ℝ ballBox !₂[X j, τ, 0] !₂[a, b, 0] = u →
        tangentMap (𝓡 3) (𝓡 3) turnChart ⟨s • !₂[X j, 1, 0], u⟩ =
          tangentMap (𝓡 3) (𝓡 3) F q →
        (q.2 : E3) = !₂[a, fderiv ℝ η (X j, τ) (a, b), 0] := by
      rintro ⟨z, q⟩ u a b rfl hu hq
      have h := congrArg (fun r : TangentBundle (𝓡 3) SphereThree => (r.2 : E3)) hq
      simp only [tangentMap_snd] at h
      refine injective_mfderiv_shiftedBox D _ (h.symm.trans ?_)
      have h' := mfderiv_eq_of_eventuallyEq_comp (F := F) (k := turnChart ∘ ballBox) hev hι hκ
        (mdifferentiableAt_shiftedBox D _) ((mdifferentiableAt_turnChart _).comp _
          (differentiable_ballBox _).mdifferentiableAt) (a, b)
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ← heq] at h'
      refine (Eq.trans h' ?_).symm
      rw [← hbz, ← hu]
      exact mfderiv_comp_ballBox _ _ (mdifferentiableAt_turnChart _)
    have hlin : fderiv ℝ η (X j, τ) (0, b') = b' * fderiv ℝ η (X j, τ) (0, 1) := by
      rw [← smul_eq_mul, ← map_smul]
      simp
    refine fin j _ a _ _ hy ha ?_ hz (key hz hfa h1)
      (hlin ▸ key (hdp.trans hz) hfc h2) h3.symm
    rw [mul_comm b', mul_assoc]
    exact mul_pos hd2 hb'

/-- The ribbons of a graph that is carried onto the two coupons cover the segments. -/
private lemma ribbonSet_eq : (RibbonPicture.ofGraph S.1).ribbonSet =
    ⋃ j : Fin t.length, (fun y => !₂[radialPlace t.length j, y, 0]) ''
      Icc (-(3 / 5) : ℝ) (-(2 / 5)) := by
  set F := shiftedBox D
  set X := radialPlace t.length
  have hX : ∀ j, |X j| ≤ 1 / 20 := fun j => (abs_radialPlace_lt _ j).le
  refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨j, y, hy, e, -⟩ := exists_segment hfix hflat hη hS hin hout hd
    exact mem_iUnion.2 ⟨j, y, hy, e.symm⟩
  obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hz
  have fin : ∀ dT ∈ (RibbonPicture.ofGraph T).ribbons, dT.framed.proj = F !₂[X j, y, 0] →
      (!₂[X j, y, 0] : E3) ∈ (RibbonPicture.ofGraph S.1).ribbonSet := fun dT hT e => by
    obtain ⟨d, hd, rfl⟩ := (congrArg RibbonPicture.ribbons hS.symm).subset hT
    exact ⟨d, hd, injective_shiftedBox D e⟩
  rcases le_or_gt (-(23 / 50)) y with hy' | hy'
  · set s := 11 / 5 * -y
    have hs : 22 / 25 ≤ s := by simp only [s]; linarith [hy.2]
    have hn : ‖s • (!₂[X j, -1, 0] : E3)‖ < 21 / 20 := by
      nlinarith [norm_smul_leg (X j) (s := s) (Or.inr rfl), norm_nonneg (s • (!₂[X j, -1, 0] : E3)),
        abs_le.1 (hX j), sq_abs (X j), mul_self_le_mul_self (show (0 : ℝ) ≤ s by linarith)
          (show s ≤ 253 / 250 by simp only [s]; linarith)]
    obtain ⟨c, hc, hc'⟩ : ∃ c : ℝ, c * -1 * -leftSign (t.get j).2 = 1 ∧ True :=
      ⟨1 / (leftSign (t.get j).2), by field_simp [leftSign_ne_zero], trivial⟩
    refine fin _ ((congrArg RibbonPicture.ribbons hin.symm).subset
      ⟨_, ⟨⟨.inl j, s, c, hs, ?_, ?_, rfl⟩, ?_⟩, rfl⟩).1 ?_
    · rw [legDirection_inl]; linarith
    · simp only [CouponLabel.portPoint, CouponLabel.portEnd, Sum.elim_inl]
      norm_num at hc ⊢
      linarith
    · show _ ∈ ball (0 : E3) 4
      rw [legDirection_inl, mem_ball_zero_iff]; linarith
    · show toSphereThree (s • legDirection _) = _
      rw [legDirection_inl, ← (legLower hfix (x := X j) hs hn).2]
      simp only [s]
      congr 3
      ring_nf
  · obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = 398 / 100 := ⟨_, rfl⟩
    have hn₀ : ‖s₀ • (!₂[X j, 1, 0] : E3)‖ < 4 := by
      have h := norm_smul_leg (X j) (s := s₀) (Or.inl rfl)
      rw [hs₀] at h ⊢
      nlinarith [norm_nonneg ((398 / 100 : ℝ) • (!₂[X j, 1, 0] : E3)), abs_le.1 (hX j)]
    obtain ⟨hb₀, hF₀⟩ := legUpper hfix hflat hη (hX j) (s := s₀) (by norm_num [hs₀]) hn₀.le
    have hlo : -(23 / 50) ≤ η (X j, 5 * s₀ / 11) := by
      set y₀ := η (X j, 5 * s₀ / 11)
      set v : E3 := s₀ • !₂[X j, 1, 0]
      have hv : 398 / 100 ≤ ‖v‖ := by
        nlinarith [norm_smul_leg (X j) (s := s₀) (Or.inl rfl), sq_nonneg (X j), norm_nonneg v]
      have hne : v ≠ 0 := norm_ne_zero_iff.1 (by linarith)
      have hbound : ‖sphereTurn v‖ ≤ 400 / 398 := by
        rw [norm_sphereTurn, div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      rw [turnChart_eq hne, ← hfix _ (by linarith)] at hF₀
      have he : ballBox (!₂[X j, y₀, 0] : E3) = sphereTurn v :=
        toSphereThree_injective (D.injective hF₀)
      have := ballBox_leg (X j) (σ := -1) (Or.inr rfl) (τ := -y₀) (by linarith [hb₀.2])
      rw [neg_one_mul, neg_neg] at this
      rw [← he, this] at hbound
      nlinarith [norm_smul_leg (X j) (s := 11 / 5 * -y₀) (Or.inr rfl), sq_nonneg (X j),
        mul_self_le_mul_self (norm_nonneg _) hbound,
        mul_nonneg (mul_self_nonneg (11 / 5 * -y₀)) (sq_nonneg (X j))]
    have hcont : ContinuousOn (fun τ => η (X j, τ)) (Icc (2 / 5) (5 * s₀ / 11)) := fun τ h =>
      ((hη _ τ (hX j) ⟨by linarith [h.1],
        by linarith [h.2]⟩).1.continuousAt.comp (f := fun τ => (X j, τ))
          (by fun_prop)).continuousWithinAt
    obtain ⟨τ, hτ, hτy⟩ := intermediate_value_Icc (by norm_num [hs₀]) hcont
      (show y ∈ Icc (η (X j, 2 / 5)) (η (X j, 5 * s₀ / 11)) by
        rw [hflat _ _ (hX j) ⟨by norm_num, le_rfl⟩]
        exact ⟨by linarith [hy.1], by linarith⟩)
    set s := 11 / 5 * τ
    have hs : 22 / 25 ≤ s := by simp only [s]; linarith [hτ.1]
    have hn : ‖s • (!₂[X j, 1, 0] : E3)‖ < 4 := lt_of_le_of_lt (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg
        (by norm_num [hs₀])]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simp only [s]
      linarith [hτ.2]) hn₀
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c * -leftSign (t.get j).2 = 1 :=
      ⟨-(1 / leftSign (t.get j).2), by field_simp [leftSign_ne_zero]⟩
    refine fin _ ((congrArg RibbonPicture.ribbons hout.symm).subset
      ⟨_, ⟨⟨.inr j, s, c, hs, ?_, ?_, rfl⟩, ?_⟩, rfl⟩).1 ?_
    · rw [legDirection_inr]; exact hn.le
    · simp only [CouponLabel.portPoint, CouponLabel.portEnd, Sum.elim_inr]
      norm_num at hc ⊢
      linarith
    · show _ ∈ ball (0 : E3) 4
      rw [legDirection_inr, mem_ball_zero_iff]; exact hn
    · show turnChart (s • legDirection _) = _
      rw [legDirection_inr, ← (legUpper hfix hflat hη (hX j) hs hn.le).2,
        show 5 * s / 11 = τ by simp only [s]; ring]
      rw [← hτy]

/-- The coupons of a graph that is carried onto the two coupons are two upright rectangles. -/
private lemma coupons_eq : (RibbonPicture.ofGraph S.1).coupons =
    {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[-(1 / 20), -(4 / 5), 0] (1 / 10) (1 / 5) p,
      (⟨[], t, g⟩ : CouponLabel V (CouponColour V))),
    (fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[-(1 / 20), -(2 / 5), 0] (1 / 10) (4 / 5) p,
      ⟨t, [], f⟩)} := by
  set F := shiftedBox D
  have hflatp : ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      F (flatCoupon !₂[-(1 / 20), -(4 / 5), 0] (1 / 10) (1 / 5) q) =
        turnChart (radialCoupon q) := fun q hq => by
    have h0 : (0 : ℝ) ≤ q.1 ∧ (0 : ℝ) ≤ q.2 := hq.1
    have h1 : q.1 ≤ (1 : ℝ) ∧ q.2 ≤ (1 : ℝ) := hq.2
    set x := 1 / 10 * q.1 - 1 / 20 with hxdef
    set y := 4 / 5 * q.2 - 2 / 5 with hydef
    have hx : |x| ≤ 1 / 20 := abs_le.2 ⟨by linarith [h0.1], by linarith [h1.1]⟩
    have hy : y ∈ Icc (-(2 / 5) : ℝ) (2 / 5) := ⟨by linarith [h0.2], by linarith [h1.2]⟩
    have e : flatCoupon !₂[-(1 / 20), -(4 / 5), 0] (1 / 10) (1 / 5) q =
        !₂[x, η (x, y), 0] := by
      rw [hflat x y hx hy]
      ext i
      fin_cases i <;> simp [flatCoupon, x, y] <;> ring
    rw [e, radialCoupon_eq]
    exact (hη x y hx ⟨hy.1, by linarith [hy.2]⟩).2.2.2.self_of_nhds
  have hflatf : ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      F (flatCoupon !₂[-(1 / 20), -(2 / 5), 0] (1 / 10) (4 / 5) q) =
        toSphereThree (radialCoupon q) := fun q hq =>
    hfix _ ((norm_radialCoupon_lt hq).trans (by norm_num) : ‖radialCoupon q‖ < 21 / 20)
  have h00 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hball : radialCoupon (0 : ℝ × ℝ) ∈ ball (0 : E3) 4 :=
    mem_ball_zero_iff.2 ((norm_radialCoupon_lt h00).trans (by norm_num))
  refine Set.ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩
  · have hcT : (F ∘ c.1, c.2) ∈ (RibbonPicture.ofGraph T).coupons :=
      (congrArg RibbonPicture.coupons hS).subset ⟨c, hc, rfl⟩
    rcases exists_norm_lt_or_turnChart (F (c.1 ⟨0, h00⟩)) with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
    · obtain ⟨k, ⟨hk, -⟩, he⟩ := (congrArg RibbonPicture.coupons hin).subset
        ⟨hcT, ⟨0, h00⟩, v, mem_ball_zero_iff.2 (by linarith), e⟩
      obtain rfl := mem_singleton_iff.1 hk
      obtain ⟨he1, he2⟩ := Prod.mk.inj he
      exact .inr (Prod.ext (funext fun p => injective_shiftedBox D ((congrFun he1 p).symm.trans
        (hflatf p p.2).symm)) he2.symm)
    · obtain ⟨k, ⟨hk, -⟩, he⟩ := (congrArg RibbonPicture.coupons hout).subset
        ⟨hcT, ⟨0, h00⟩, v, hv, e⟩
      obtain rfl := mem_singleton_iff.1 hk
      obtain ⟨he1, he2⟩ := Prod.mk.inj he
      exact .inl (Prod.ext (funext fun p => injective_shiftedBox D ((congrFun he1 p).symm.trans
        (hflatp p p.2).symm)) he2.symm)
  · have back : ∀ (c₀ : Icc (0 : ℝ × ℝ) 1 → E3) (l : CouponLabel V (CouponColour V)),
        ((fun p => F (c₀ p)), l) ∈ (RibbonPicture.ofGraph T).coupons →
          (c₀, l) ∈ (RibbonPicture.ofGraph S.1).coupons := fun c₀ l hm => by
      obtain ⟨d, hd, he⟩ := (congrArg RibbonPicture.coupons hS).symm.subset hm
      obtain ⟨he1, he2⟩ := Prod.mk.inj he
      have hdc : d = (c₀, l) :=
        Prod.ext (funext fun p => injective_shiftedBox D (congrFun he1 p)) he2
      exact hdc ▸ hd
    rcases hc with rfl | rfl
    · refine back _ _ ?_
      rw [funext fun p : Icc (0 : ℝ × ℝ) 1 => hflatp p p.2]
      exact ((congrArg RibbonPicture.coupons hout).symm.subset
        (show (_, _) ∈ _ '' _ from mem_image_of_mem _
          ⟨mem_singleton _, ⟨0, h00⟩, hball⟩)).1
    · refine back _ _ ?_
      rw [funext fun p : Icc (0 : ℝ × ℝ) 1 => hflatf p p.2]
      exact ((congrArg RibbonPicture.coupons hin).symm.subset
        (show (_, _) ∈ _ '' _ from mem_image_of_mem _
          ⟨mem_singleton _, ⟨0, h00⟩, hball⟩)).1

/-- A graph in space that the box and the shift carry onto the two coupons with radial legs about
the two poles is a drawing of `g` followed by `f`. -/
private lemma isDrawing_of_map_eq :
    IsDrawing (RibbonPicture.ofGraph S.1) ((couponDiagram g).comp (couponDiagram f)) := by
  have hplace : ∀ j : Fin t.length,
      -(1 / 20) + 1 / 10 * (((j : ℕ) + 1 : ℝ) / (t.length + 1)) = radialPlace t.length j :=
    fun j => by
      simp only [radialPlace]
      ring
  refine isDrawing_stacked_coupons (c := -(1 / 20)) (r := 1 / 10) (a := -(4 / 5)) (h := 1 / 5)
    (a' := -(2 / 5)) (h' := 4 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (coupons_eq hfix hflat hη hS hin hout) ?_ fun d hd => ?_
  · simp only [hplace, show (-(4 / 5) : ℝ) + 1 / 5 = -(3 / 5) by norm_num]
    exact ribbonSet_eq hfix hflat hη hS hin hout
  · obtain ⟨j, y, -, e, hl, hend⟩ := exists_segment hfix hflat hη hS hin hout hd
    refine ⟨hl, fun j' he => ?_⟩
    obtain rfl : j = j' := (strictMono_radialPlace t.length).injective (by
      rw [hplace j', e] at he
      simpa using he)
    exact hend

end Drawing

end Shift

namespace ColouredTriple

open UnrolledWeightModule ModifiedTraceConstruction RenormalizedInvariant

variable {r : ℕ} [r.AtLeastTwo] {t : List (TangleEnd (UnrolledWeightModule r))}
  {f : CouponColour (UnrolledWeightModule r) t []} {g : CouponColour (UnrolledWeightModule r) [] t}

/-- The turned pole is off a graph with the two coupons. -/
private lemma northPole_notMem {D : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree} {η : ℝ × ℝ → ℝ}
    (hfix : ∀ v : E3, ‖v‖ < 21 / 20 → D (toSphereThree v) = toSphereThree v)
    (hη : ∀ x y, |x| ≤ 1 / 20 → y ∈ Ico (-(2 / 5) : ℝ) (19 / 10) →
      DifferentiableAt ℝ η (x, y) ∧ 0 < fderiv ℝ η (x, y) (0, 1) ∧
      η (x, y) ∈ Icc (-(4 / 5) : ℝ) (-(3 / 8)) ∧
      ∀ᶠ q in 𝓝 (x, y), D (toSphereThree (ballBox !₂[q.1, η q, 0])) =
        turnChart (ballBox !₂[q.1, q.2, 0]))
    {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) SphereThree}
    (hout : (RibbonPicture.ofGraph T).restrict (turnChart '' ball 0 4) =
      ((couponPicture ⟨[], t, g⟩).restrict (ball 0 4)).map turnChart) :
    (D ∘ id) SphereThree.northPole ∉ T.image := fun hm => by
  change D SphereThree.northPole ∈ T.image at hm
  rcases exists_norm_lt_or_turnChart (D SphereThree.northPole) with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
  · exact toSphereThree_ne_northPole v (D.injective ((hfix v hv).trans e))
  have hmem : turnChart v ∈
      ((RibbonPicture.ofGraph T).restrict (turnChart '' ball 0 4)).points := by
    rw [← RibbonPicture.points_ofGraph T, ← e] at hm
    rcases hm with ⟨d, hd, e'⟩ | hm
    · exact .inl ⟨d, ⟨hd, v, hv, e'.symm⟩, e'⟩
    · obtain ⟨c, hc, p, hp⟩ := mem_iUnion₂.1 hm
      exact .inr (mem_iUnion₂.2 ⟨c, ⟨hc, p, v, hv, hp.symm⟩, p, hp⟩)
  rw [hout, RibbonPicture.points_map, turnChart_injective.mem_set_image] at hmem
  replace hmem : v ∈ (couponPicture
      (⟨[], t, g⟩ : CouponLabel _ (CouponColour (UnrolledWeightModule r)))).points := by
    rcases hmem with ⟨d, hd, e'⟩ | hmem
    · exact .inl ⟨d, hd.1, e'⟩
    · obtain ⟨c, hc, hp⟩ := mem_iUnion₂.1 hmem
      exact .inr (mem_iUnion₂.2 ⟨c, hc.1, hp⟩)
  suffices h : ∃ q : ℝ × ℝ, |q.1| ≤ 1 / 20 ∧ q.2 ∈ Ico (-(2 / 5) : ℝ) (19 / 10) ∧
      ballBox !₂[q.1, q.2, 0] = v by
    obtain ⟨q, h1, h2, rfl⟩ := h
    exact toSphereThree_ne_northPole _
      (D.injective (((hη q.1 q.2 h1 h2).2.2.2.self_of_nhds).trans e))
  rcases (mem_points_couponPicture _).1 hmem with ⟨q, hq, rfl⟩ | ⟨p, s, hs, hn, rfl⟩
  · have h0 : (0 : ℝ) ≤ q.1 ∧ (0 : ℝ) ≤ q.2 := hq.1
    have h1 : q.1 ≤ (1 : ℝ) ∧ q.2 ≤ (1 : ℝ) := hq.2
    exact ⟨(1 / 10 * q.1 - 1 / 20, 4 / 5 * q.2 - 2 / 5),
      abs_le.2 ⟨by linarith [h0.1], by linarith [h1.1]⟩,
      ⟨by linarith [h0.2], by linarith [h1.2]⟩, (radialCoupon_eq q).symm⟩
  · obtain j | j := p
    · exact j.elim0
    rw [legDirection_inr] at hn ⊢
    have hb := ballBox_eq_smul_leg (radialPlace t.length j) (σ := 1) (Or.inl rfl) hs
    rw [one_mul] at hb
    refine ⟨(radialPlace t.length j, 5 * s / 11), (abs_radialPlace_lt _ j).le,
      ⟨by linarith, ?_⟩, hb⟩
    show 5 * s / 11 < 19 / 10
    nlinarith [norm_smul_leg (radialPlace t.length j) (s := s) (Or.inl rfl),
      sq_nonneg (radialPlace t.length j),
      norm_nonneg (s • (!₂[radialPlace t.length j, 1, 0] : E3))]

/-- A graph in space that the shift carries onto the two coupons has the trace as its value. -/
private lemma value_of_map_eq (ht : ∃ e ∈ t, Projective e.1)
    (hS : rightIdealGeneratedBy (idealGenerator r) (endsObject id t))
    {D : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree} {η : ℝ × ℝ → ℝ}
    (hfix : ∀ v : E3, ‖v‖ < 21 / 20 → D (toSphereThree v) = toSphereThree v)
    (hflat : ∀ x y, |x| ≤ 1 / 20 → y ∈ Icc (-(2 / 5) : ℝ) (2 / 5) → η (x, y) = y / 4 - 7 / 10)
    (hη : ∀ x y, |x| ≤ 1 / 20 → y ∈ Ico (-(2 / 5) : ℝ) (19 / 10) →
      DifferentiableAt ℝ η (x, y) ∧ 0 < fderiv ℝ η (x, y) (0, 1) ∧
      η (x, y) ∈ Icc (-(4 / 5) : ℝ) (-(3 / 8)) ∧
      ∀ᶠ q in 𝓝 (x, y), D (toSphereThree (ballBox !₂[q.1, η q, 0])) =
        turnChart (ballBox !₂[q.1, q.2, 0]))
    {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) SphereThree}
    (hin : (RibbonPicture.ofGraph T).restrict (toSphereThree '' ball 0 4) =
      ((couponPicture ⟨t, [], f⟩).restrict (ball 0 4)).map toSphereThree)
    (hout : (RibbonPicture.ofGraph T).restrict (turnChart '' ball 0 4) =
      ((couponPicture ⟨[], t, g⟩).restrict (ball 0 4)).map turnChart)
    {G : SpaceRibbonGraph r}
    (hP : (RibbonPicture.ofGraph G.1).map ((D ∘ id) ∘ toSphereThree) = RibbonPicture.ofGraph T) :
    G.value = typicalTrace r _ hS (f ≫ g) := by
  obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
  let L : SpatialFramedLink :=
    { numComponents := 0
      curve := fun i => i.elim0
      smooth := fun i => i.elim0
      periodic := fun i => i.elim0
      deriv_ne_zero := fun i => i.elim0
      eq_imp := fun i => i.elim0
      framing := fun i => i.elim0
      isFraming := fun i => i.elim0 }
  obtain ⟨G', hG', -, hG'v⟩ := G.exists_moved_valueWithLoops Φ.symm
  have hmap : (RibbonPicture.ofGraph G'.1).map (shiftedBox D) =
      RibbonPicture.ofGraph T := by
    have hbd := differentiable_ballBox
    rw [hG', shiftedBox, RibbonPicture.map_map]
    · refine Eq.trans (congrArg (RibbonPicture.map · _) ?_) hP
      funext z
      simp only [Function.comp_apply, id_eq]
      rw [← congrFun hΦ, show Φ.toFun 1 (Φ.symm.toFun 1 z) = z from Φ.right_inv 1 z]
    · exact fun z => ((Φ.smooth_inv_at 1).differentiable (by simp) z).mdifferentiableAt
    · exact fun z => (D.mdifferentiable (by simp) _).comp z
        ((contMDiff_toSphereThree.mdifferentiableAt (by simp)).comp z
          (hbd z).mdifferentiableAt)
  have hdraw := isDrawing_of_map_eq hfix hflat hη (S := G') hmap hin hout
  refine ((SpaceRibbonGraph.valueWithLoops_of_numComponents_eq_zero G L.toFramedLink rfl
    fun i => i.elim0).symm.trans (hG'v L fun i => i.elim0).symm).trans ?_
  refine (SpaceRibbonGraph.valueWithLoops_of_numComponents_eq_zero G' _ rfl _).trans ?_
  obtain ⟨e, he, hproj⟩ := ht
  set d := (couponDiagram g).comp (couponDiagram f)
  have hsl : d.slices = (couponDiagram g).slices ++ (couponDiagram f).slices := rfl
  have hedge : HasEdgeColouredIn d fun P => Projective P := by
    refine ⟨⟨[], .coupon g, []⟩, ?_, e, ?_, hproj⟩
    · rw [hsl]; exact List.mem_append_left _ (List.mem_singleton_self _)
    · simpa [SlicedTangle.Slice.tgt, SlicedTangle.Generator.tgt] using Or.inr he
  obtain ⟨x, hx⟩ := exists_isProjectiveRenormalizedValue _ hedge
  have hxv : G'.HasValue x := ⟨G', _, .refl _, hdraw, hx⟩
  rw [hxv.value_eq]
  refine isLevelValue_unique
    isModifiedTrace_typicalTrace
    (isLevelValue_of_isProjectiveRenormalizedValue hx)
    ⟨t, _, _, (couponDiagram g).isPath, (couponDiagram f).isPath, hS, hsl,
      ⟨e, he, haveI := hproj; generated_of_projective e.1⟩, ?_⟩
  congr 1
  rw [show SlicedTangle.evalPath id couponColour _ (couponDiagram f).isPath = f from
      eval_couponDiagram f,
    show SlicedTangle.evalPath id couponColour _ (couponDiagram g).isPath = g from
      eval_couponDiagram g]

/-- The sphere with the two coupons is, by an orientation-preserving diffeomorphism, the image of
a graph in space whose value is the modified trace of `f ≫ g`. -/
theorem exists_value_eq_typicalTrace_couponPicture (ht : ∃ e ∈ t, Projective e.1)
    (hS : rightIdealGeneratedBy (idealGenerator r) (endsObject id t))
    {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) SphereThree} (hT : T.numEnds = 0)
    (hin : (RibbonPicture.ofGraph T).restrict (toSphereThree '' ball 0 4) =
      ((couponPicture ⟨t, [], f⟩).restrict (ball 0 4)).map toSphereThree)
    (hout : (RibbonPicture.ofGraph T).restrict (turnChart '' ball 0 4) =
      ((couponPicture ⟨[], t, g⟩).restrict (ball 0 4)).map turnChart) :
    ∃ (D : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree) (G : SpaceRibbonGraph r),
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D ∧
      (RibbonPicture.ofGraph G.1).map (D ∘ toSphereThree) = RibbonPicture.ofGraph T ∧
      G.value = typicalTrace r _ hS (f ≫ g) := by
  obtain ⟨D, η, hD, hfix, hflat, hη⟩ := exists_couponShift
  let L : SpatialFramedLink :=
    { numComponents := 0
      curve := fun i => i.elim0
      smooth := fun i => i.elim0
      periodic := fun i => i.elim0
      deriv_ne_zero := fun i => i.elim0
      eq_imp := fun i => i.elim0
      framing := fun i => i.elim0
      isFraming := fun i => i.elim0 }
  let τ : Fin L.numComponents → ℝ × ℂ → E3 := fun i => i.elim0
  set X : ColouredTriple r := ⟨GreatCircle.sphereManifold, T, hT, 0⟩
  have hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ (D ∘ id)
      fun i => D ∘ ((fun i => i.elim0) : Fin L.numComponents → ℝ × ℂ → SphereThree) i :=
    (Link.isSurgeryGluing_id_of_numComponents_eq_zero (L := L.toLink) rfl τ
      fun i => i.elim0).postcomp_diffeomorph D hD
  obtain ⟨G, g', -, hP⟩ := exists_isReadBy_picture_of_notMem (X := X) hg (fun i => i.elim0)
    (northPole_notMem hfix hη hout)
  exact ⟨D, G, hD, hP, value_of_map_eq ht hS hfix hflat hη hin hout hP⟩

/-- **The value of two coupons.** The value of the sphere that shows the coupons `f` and `g` with
radial legs about its two poles is the modified trace of `f ≫ g`. -/
theorem eq_typicalTrace_couponPicture (ht : ∃ e ∈ t, Projective e.1)
    (hS : rightIdealGeneratedBy (idealGenerator r) (endsObject id t))
    {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) SphereThree} (hT : T.numEnds = 0)
    (hin : (RibbonPicture.ofGraph T).restrict (toSphereThree '' ball 0 4) =
      ((couponPicture ⟨t, [], f⟩).restrict (ball 0 4)).map toSphereThree)
    (hout : (RibbonPicture.ofGraph T).restrict (turnChart '' ball 0 4) =
      ((couponPicture ⟨[], t, g⟩).restrict (ball 0 4)).map turnChart)
    {θ : singularHomology 1 ↥T.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {u : ℂ}
    (hu : IsCGPInvariant ⟨GreatCircle.sphereManifold, T, hT, θ⟩ u) :
    u = typicalTrace r _ hS (f ≫ g) := by
  obtain ⟨D, η, hD, hfix, hflat, hη⟩ := exists_couponShift
  let L : SpatialFramedLink :=
    { numComponents := 0
      curve := fun i => i.elim0
      smooth := fun i => i.elim0
      periodic := fun i => i.elim0
      deriv_ne_zero := fun i => i.elim0
      eq_imp := fun i => i.elim0
      framing := fun i => i.elim0
      isFraming := fun i => i.elim0 }
  let τ : Fin L.numComponents → ℝ × ℂ → E3 := fun i => i.elim0
  have hτ : L.toLink.HasTubeFramings τ L.framingNumber :=
    ⟨Link.isOpenTubeFamily_of_numComponents_eq_zero rfl τ, fun i => i.elim0⟩
  set X : ColouredTriple r := ⟨GreatCircle.sphereManifold, T, hT, θ⟩
  have hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ (D ∘ id)
      fun i => D ∘ ((fun i => i.elim0) : Fin L.numComponents → ℝ × ℂ → SphereThree) i :=
    (Link.isSurgeryGluing_id_of_numComponents_eq_zero (L := L.toLink) rfl τ
      fun i => i.elim0).postcomp_diffeomorph D hD
  obtain ⟨G, g', hR, hP⟩ := exists_isReadBy_picture_of_notMem (X := X) hg (fun i => i.elim0)
    (northPole_notMem hfix hη hout)
  have hval := value_of_map_eq ht hS hfix hflat hη hin hout hP
  obtain ⟨e, he, hproj⟩ := ht
  obtain ⟨eT, heT⟩ : ∃ eT, Projective (T.strandColour eT) := by
    obtain ⟨j, rfl⟩ := List.get_of_mem he
    obtain ⟨d, ⟨hd, hdb⟩, hcol⟩ : ∃ d ∈ ((couponPicture (⟨t, [], f⟩ :
        CouponLabel _ (CouponColour (UnrolledWeightModule r)))).restrict (ball 0 4)).ribbons,
        d.colour = (t.get j).1 := by
      obtain ⟨d, hd, hn, hcol, -⟩ := exists_mem_couponPicture
        (⟨t, [], f⟩ : CouponLabel _ (CouponColour (UnrolledWeightModule r))) (.inl j) (R := 1)
        ⟨le_rfl, by norm_num⟩
      exact ⟨d, ⟨hd, mem_ball_zero_iff.2 (by linarith)⟩, hcol⟩
    obtain ⟨⟨eT, s, -, ρ, -, hdT⟩, -⟩ :=
      (congrArg RibbonPicture.ribbons hin).symm.subset ⟨d, ⟨hd, hdb⟩, rfl⟩
    refine ⟨eT, ?_⟩
    have hc : d.colour = T.strandColour eT :=
      congrArg (fun q : RibbonPoint _ (𝓡 3) SphereThree => q.colour) hdT
    rw [← hc, hcol]
    exact hproj
  have hGP : G.HasProjectiveStrand := by
    obtain ⟨eL, eE, -, hL, hE, -⟩ := hR.carried
    cases eT with
    | inl e => exact ⟨.inl (eL.symm e), by
        simpa [EmbeddedRibbonGraph.strandColour, ← hL] using heT⟩
    | inr e => exact ⟨.inr (eE.symm e), by
        simpa [EmbeddedRibbonGraph.strandColour, ← hE] using heT⟩
  have hu' := hu.eq_normalizedValue hτ hg hR (fun i => i.elim0) hGP
    (Ω := fun i => i.elim0) fun i => i.elim0
  have hp : L.sigmaPos = 0 := Nat.le_zero.1 ((sigPos_le_finrank _).trans (by simp [L]))
  have hn : L.sigmaNeg = 0 := Nat.le_zero.1 ((sigPos_le_finrank _).trans (by simp [L]))
  rw [hu', SpatialFramedLink.normalizedValue, hp, hn]
  simp only [pow_zero, mul_one, div_one]
  exact (SpaceRibbonGraph.valueWithLoops_of_numComponents_eq_zero G _ rfl _).trans hval

/-- **The product form with the trace.** When the balls of a sum show the coupons `f` and `g` with
radial legs and every morphism from the ends to the unit is a multiple of `f`, the invariants of
the pieces multiply to the trace of `f ≫ g` times that of the sum. -/
theorem IsSphereSum.mul_eq_typicalTrace_mul (ht : ∃ e ∈ t, Projective e.1)
    (hf : ∀ c : endsObject id t ⟶ endsObject id ([] : List (TangleEnd (UnrolledWeightModule r))),
      ∃ z : ℂ, c = z • f)
    (hS : rightIdealGeneratedBy (idealGenerator r) (endsObject id t)) {x : Fin t.length → ℝ}
    {X Y₁ Y₂ : ColouredTriple r} {ψ₁ : E3 → Y₁.manifold.carrier} {ψ₂ : E3 → Y₂.manifold.carrier}
    {e₁ : Y₁.manifold.carrier → X.manifold.carrier} {e₂ : Y₂.manifold.carrier → X.manifold.carrier}
    (h : X.IsSphereSum Y₁ Y₂ ψ₁ ψ₂ e₁ e₂ t x)
    (h₁ : (RibbonPicture.ofGraph Y₁.graph).restrict (ψ₁ '' closedBall 0 4) =
      (couponPicture ⟨t, [], f⟩).map ψ₁)
    (h₂ : (RibbonPicture.ofGraph Y₂.graph).restrict (ψ₂ '' closedBall 0 4) =
      (couponPicture ⟨[], t, g⟩).map ψ₂)
    {v v₁ v₂ : ℂ} (hv : X.IsExtendedCGPInvariant v) (hv₁ : Y₁.IsExtendedCGPInvariant v₁)
    (hv₂ : Y₂.IsExtendedCGPInvariant v₂) :
    v₁ * v₂ = typicalTrace r _ hS (f ≫ g) * v :=
  h.mul_eq_mul_of_forall_value ht hf h₁ h₂
    (fun hT hin hout _ _ hw => eq_typicalTrace_couponPicture ht hS hT hin hout hw) hv hv₁ hv₂

omit f g in
/-- **The constant across a pair.** Across a sphere crossed by a typical `V_a` downward and
upward there are coupons out of the ends and into them such that the modified dimension `d(a)` is
the trace of the two and the multiple of the invariant of every sum. -/
theorem exists_mul_eq_modifiedDim_mul_pair {a : ℂ} (ha : a ∈ typicalParameters r) :
    ∃ (f : CouponColour (UnrolledWeightModule r)
        [(highestWeightModule r a, false), (highestWeightModule r a, true)] [])
      (g : CouponColour (UnrolledWeightModule r) []
        [(highestWeightModule r a, false), (highestWeightModule r a, true)]),
      f ≠ 0 ∧ (∀ hS, typicalTrace r _ hS (f ≫ g) = modifiedDim r a) ∧
      ∀ {x : Fin [(highestWeightModule r a, false), (highestWeightModule r a, true)].length → ℝ}
        {X Y₁ Y₂ : ColouredTriple r} {ψ₁ : E3 → Y₁.manifold.carrier}
        {ψ₂ : E3 → Y₂.manifold.carrier} {e₁ : Y₁.manifold.carrier → X.manifold.carrier}
        {e₂ : Y₂.manifold.carrier → X.manifold.carrier},
        X.IsSphereSum Y₁ Y₂ ψ₁ ψ₂ e₁ e₂
          [(highestWeightModule r a, false), (highestWeightModule r a, true)] x →
        (RibbonPicture.ofGraph Y₁.graph).restrict (ψ₁ '' closedBall 0 4) =
          (couponPicture ⟨_, [], f⟩).map ψ₁ →
        (RibbonPicture.ofGraph Y₂.graph).restrict (ψ₂ '' closedBall 0 4) =
          (couponPicture ⟨[], _, g⟩).map ψ₂ →
        ∀ v v₁ v₂, X.IsExtendedCGPInvariant v → Y₁.IsExtendedCGPInvariant v₁ →
          Y₂.IsExtendedCGPInvariant v₂ → v₁ * v₂ = modifiedDim r a * v := by
  have hproj : Projective (highestWeightModule r a) := projective_of_iso_typical ha (Iso.refl _)
  have hS : rightIdealGeneratedBy (idealGenerator r) (endsObject id
      [(highestWeightModule r a, false), (highestWeightModule r a, true)]) :=
    (isObjectIdeal_rightIdealGeneratedBy _).endsObject_mem
      ⟨_, List.mem_cons_self, haveI := hproj; generated_of_projective _⟩
  have htr := typicalTrace_cap_comp_cup_flip ha hS
  set f : CouponColour (UnrolledWeightModule r)
      [(highestWeightModule r a, false), (highestWeightModule r a, true)] [] :=
    (SlicedTangle.ofGenerator (SlicedTangle.Generator.cap (highestWeightModule r a, false)) :
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        [(highestWeightModule r a, false), (highestWeightModule r a, true)] []).eval id
          (fun _ _ f => f)
  set g : CouponColour (UnrolledWeightModule r) []
      [(highestWeightModule r a, false), (highestWeightModule r a, true)] :=
    (SlicedTangle.ofGenerator (SlicedTangle.Generator.cup (highestWeightModule r a, false)) :
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        [] [(highestWeightModule r a, false), (highestWeightModule r a, true)]).eval id
          (fun _ _ f => f)
  have hf : f ≠ 0 := fun e => modifiedDim_ne_zero ha (htr.symm.trans (by
    exact (congrArg (typicalTrace r _ hS)
      ((congrArg (· ≫ g) e).trans Limits.zero_comp)).trans (map_zero _)))
  refine ⟨f, g, hf, fun _ => htr, fun h h₁ h₂ v v₁ v₂ hv hv₁ hv₂ => ?_⟩
  exact (h.mul_eq_typicalTrace_mul ⟨_, List.mem_cons_self, hproj⟩
    (fun c => exists_eq_smul_of_ne_zero_pair hf c) hS h₁ h₂ hv hv₁ hv₂).trans
      (congrArg (· * v) htr)

end ColouredTriple

end Canon

end
